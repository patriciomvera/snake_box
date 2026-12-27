import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s31288 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3277179) (lf 1138821) (lf 1138821)) (node (lf 3288719405) (lf 7527172381168909221904) (lf 3288719405) (lf 3288719405)) (node (lf 113813078204559) (lf 9298113886230101524552) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554908508340) (lf 9076897040647423164430) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 43433863667727) (lf 954852741669879836) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639449) (lf 7822320290746845429784) (lf 3825639449) (lf 3825639449)) (node (lf 16577650887) (lf 1044942874347372612) (lf 16577650887) (lf 16577650887)) (node (lf 1144052309766652090) (lf 1107975676205760538) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 972878685320454280) (lf 900818892459933748) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325087) (lf 8855337962174994251806) (lf 12819325087) (lf 12819325087)) (node (lf 8523604055) (lf 909801896485994504) (lf 8523604055) (lf 8523604055)) (node (lf 3473689) (lf 909817292064899108) (lf 3473689) (lf 3473689))) (node (node (lf 1035927981531652258) (lf 1144050655733727352) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912455614601) (lf 7527172396562072010796) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117024664621220008) (lf 1098955282677874700) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3195211) (lf 1108019656671526962) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1188989886728896521) (lf 3539327) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879653521) (lf 7526974227183351070744) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 639588115115261964) (lf 5436448785) (lf 5436448785)) (node (lf 136905775308983) (lf 882795691481792532) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 927837190414786698) (lf 963859941058854942) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1531963) (lf 7895918118056491204636) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 639585915622244360) (lf 14564384981) (lf 14564384981)) (node (lf 69827243729007) (lf 135247849472026) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 85837127663781805736230924) (lf 1080963977066709046) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788214909369626001440) (lf 9371729708147047514152) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778329) (lf 9003056017858387312648) (lf 778329) (lf 778329)) (node (lf 3260709) (lf 91266847490086) (lf 3260709) (lf 3260709))) (node (node (lf 128104447402149) (lf 8855121781696298680336) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443753096) (lf 7527082325669036064814) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16980222125) (lf 891790796242763790) (lf 16980222125) (lf 16980222125)) (node (lf 3424599) (lf 1126010965705211978) (lf 3424599) (lf 3424599)))) (node (node (node (lf 900812294652559497) (lf 1080953530431176720) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 64324987412501) (lf 6862945483724127797272) (lf 64324987412501) (lf 64324987412501)) (node (lf 14631485652) (lf 134148203487252) (lf 14631485652) (lf 14631485652)) (node (lf 136905775325369) (lf 111055640870932) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7674638256168252850316) (lf 981877088682983464) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124085) (lf 9297942725255005323292) (lf 4094124085) (lf 4094124085)) (node (lf 14832853195) (lf 1044909887320129544) (lf 14832853195) (lf 14832853195)) (node (lf 1056881) (lf 1108013059601661978) (lf 1056881) (lf 1056881))) (node (node (lf 270365) (lf 954873083104755784) (lf 270365) (lf 270365)) (node (lf 116561924391109) (lf 8855337967672552390696) (lf 116561924391109) (lf 116561924391109)) (node (lf 942187) (lf 882782497342128140) (lf 942187) (lf 942187)) (node (lf 3326251) (lf 9224281855247157641254) (lf 3326251) (lf 3326251))) (node (node (lf 8560118009301034107016) (lf 7379454313390888255504) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 42336231399437) (lf 9371900848231422787630) (lf 42336231399437) (lf 42336231399437)) (node (lf 111225898279995991730552880) (lf 7231871352502177021966) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3342691))) (node (node (node (lf 95118293049483) (lf 963859940656201752) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424633258023) (lf 6862972505321892069400) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254343) (lf 90163309215777) (lf 65426915254343) (lf 65426915254343)) (node (lf 69827243696187) (lf 1044946171204288532) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 12282224793) (lf 1144008874291871788) (lf 12282224793) (lf 12282224793)) (node (lf 12684992669) (lf 8855401011470265925660) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 7231862342004387381256) (lf 8389369885) (lf 8389369885)) (node (lf 3326217) (lf 882795691481907236) (lf 3326217) (lf 3326217))) (node (node (lf 99517413499013) (lf 1135020366734786638) (lf 99517413499013) (lf 99517413499013)) (node (lf 126458200129735) (lf 9298239969427482083368) (lf 126458200129735) (lf 126458200129735)) (node (lf 62129453998121) (lf 9002758782482003574796) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522881) (lf 108859033698354) (lf 3522881) (lf 3522881))) (node (node (lf 846773498580074636) (lf 6715398548333900709904) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832738501) (lf 9371900851529957670964) (lf 14832738501) (lf 14832738501)) (node (lf 64329148440629) (lf 8560172033800502018062) (lf 64329148440629) (lf 64329148440629)) (lf 3178869)))) (node (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (node (lf 3288703017) (lf 9298059812248247402512) (lf 3288703017) (lf 3288703017)) (node (lf 8191291231262545068174) (lf 9298113888429124780108) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528440148023) (lf 91262015455252) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 87420906365067) (lf 1134996726765027356) (lf 87420906365067) (lf 87420906365067)) (node (lf 8120639513) (lf 9371846792941266337816) (lf 8120639513) (lf 8120639513)) (node (lf 16577716439) (lf 111058056986657) (lf 16577716439) (lf 16577716439)) (node (lf 114852675792889672658288700) (lf 891803990382395418) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3959660571) (lf 963869287243235380) (lf 3959660571) (lf 3959660571)) (node (lf 17114325175) (lf 9298239963929923944478) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 1107960283043086344) (lf 8523603999) (lf 8523603999)) (node (lf 3391773) (lf 9003056033251550101540) (lf 3391773) (lf 3391773))) (node (node (lf 22542605918217) (lf 6198790635077291409424) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 7600977387255553949740) (lf 128107132035269) (lf 128107132035269)) (node (lf 909419) (lf 78068681179150) (lf 909419) (lf 909419)) (node (lf 3391821) (lf 9003056050843736145988) (lf 3391821) (lf 3391821)))) (node (node (node (lf 110510650499205) (lf 756694357259911184) (lf 110510650499205) (lf 110510650499205)) (node (lf 3691421747) (lf 8855139800492854706200) (lf 3691421747) (lf 3691421747)) (node (lf 14027448525) (lf 76974471397388) (lf 14027448525) (lf 14027448525)) (node (lf 1144050661371723958) (lf 90167335747604) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 82209907429036952849072140) (lf 1134996726899245086) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341787) (lf 7527028272577902870556) (lf 4228341787) (lf 4228341787)) (node (lf 14564368585) (lf 7305550239107557474312) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186097745982) (lf 107759522054170) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 990895282853224588) (lf 900822190994817082) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548473) (lf 7896017203845363302440) (lf 1548473) (lf 1548473)) (node (lf 761889) (lf 9224479997138087886856) (lf 761889) (lf 761889)) (node (lf 3211559) (lf 8560172046994641551398) (lf 3211559) (lf 3211559))) (node (node (lf 128105521160359) (lf 6641530507245635469328) (lf 128105521160359) (lf 128105521160359)) (node (lf 1486246156383649867) (lf 7379517380278345973806) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 138554170245292) (lf 1098956382188814350) (lf 138554170245292) (lf 138554170245292)) (node (lf 3375457) (lf 1099005860212752488) (lf 3375457) (lf 3375457)))) (node (node (node (lf 111060205011083) (lf 734172511369134104) (lf 111060205011083) (lf 111060205011083)) (node (lf 93091568025198314593337364) (lf 7895963151853741735960) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 8657453082) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812360920) (lf 135247849472020) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 417813) (lf 1144006675268616232) (lf 417813) (lf 417813)) (node (lf 4094074925) (lf 9297978754052024352796) (lf 4094074925) (lf 4094074925)) (node (lf 16846119115) (lf 1125974681820758024) (lf 16846119115) (lf 16846119115)) (node (lf 2105585) (lf 137447141654554) (lf 2105585) (lf 2105585))) (node (node (lf 1319069) (lf 1117002669690388552) (lf 1319069) (lf 1319069)) (node (lf 116561924366468) (lf 7822338313941447966760) (lf 116561924366468) (lf 116561924366468)) (node (lf 1925283) (lf 747674506507796492) (lf 1925283) (lf 1925283)) (node (lf 3424565) (lf 1107976775717994534) (lf 3424565) (lf 3424565))) (node (node (lf 163834346553390) (lf 7895963147455695224848) (lf 163834346553390) (lf 163834346553390)) (node (lf 114912724082885) (lf 7822239241346715402292) (lf 114912724082885) (lf 114912724082885)) (node (lf 16174948529) (lf 747675610851360782) (lf 16174948529) (lf 16174948529)) (lf 3211631))) (node (node (node (lf 112711552868493) (lf 1134996726496591896) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639143) (lf 7822203197156533583896) (lf 12416639143) (lf 12416639143)) (node (lf 1540295950055702615) (lf 1044925280483049505) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 114248139091603013227069498) (lf 1099005860212703252) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 12215107736) (lf 900815593925050414) (lf 12215107736) (lf 12215107736)) (node (lf 4228341815) (lf 6420223629252828135454) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 9002749773083725561864) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 90167335862308) (lf 3244303) (lf 3244303))) (node (node (lf 810740302977712260) (lf 1135023665269669972) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 48933166964805) (lf 7822203208151649861676) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803303) (lf 891789696731332620) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293509) (lf 1044946171204288562) (lf 3293509) (lf 3293509))) (node (node (lf 3154436111) (lf 8855220860888101011472) (lf 3154436111) (lf 3154436111)) (node (lf 1695823) (lf 9371864823832450269238) (lf 1695823) (lf 1695823)) (node (lf 68727329169461) (lf 9224254820455253835790) (lf 68727329169461) (lf 68727329169461)) (lf 3252619)))) (node (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (node (lf 7583703057) (lf 9298113855443775946768) (lf 7583703057) (lf 7583703057)) (node (lf 999912930287337614) (lf 9298239993616737894484) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13798732086666477846582) (lf 111055640674324) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 113810124972175) (lf 783715955963707422) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622839) (lf 9298239960631389061144) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 6051162634893771505672) (lf 8120901719) (lf 8120901719)) (node (lf 139105067245757) (lf 1107976775717404698) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107160603) (lf 1135006073083625524) (lf 6107160603) (lf 6107160603)) (node (lf 9371806279240076607646) (lf 7822194198753371848744) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070879) (lf 9076680864566774104072) (lf 14967070879) (lf 14967070879)) (node (lf 3359007) (lf 1107975676206366756) (lf 3359007) (lf 3359007))) (node (node (lf 31338833158153) (lf 6715299469142098378768) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595131529) (lf 8855355984270085161004) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056427) (lf 1044913185855012878) (lf 2056427) (lf 2056427)) (node (lf 3457359) (lf 9224471022924181962820) (lf 3457359) (lf 3457359)))) (node (node (node (lf 92919001391241) (lf 819744752043212816) (lf 92919001391241) (lf 92919001391241)) (node (lf 7717969971) (lf 6862900447727854010392) (lf 7717969971) (lf 7717969971)) (node (lf 14027432137) (lf 882783600947789838) (lf 14027432137) (lf 14027432137)) (node (lf 66528440393833) (lf 882796790993436692) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 114908697059469) (lf 810740302842593320) (lf 114908697059469) (lf 114908697059469)) (node (lf 67623924949019) (lf 9297915703657241051164) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564270233) (lf 9002650693891923230728) (lf 14564270233) (lf 14564270233)) (node (lf 140204310257855) (lf 909835981346619418) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 86441664369572614550798350) (lf 963872585778118714) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1613893) (lf 7822239234749645635624) (lf 1613893) (lf 1613893)) (node (lf 106390194915959185433296928) (lf 639588116256112652) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408169) (lf 8560181054193896308774) (lf 3408169) (lf 3408169))) (node (node (lf 128104447385737) (lf 6198817656675055681552) (lf 128104447385737) (lf 128104447385737)) (node (lf 1053962173398221003) (lf 8855337970971087274030) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 69826572574799) (lf 738668407570071566) (lf 69826572574799) (lf 69826572574799)) (node (lf 3490145) (lf 1126034055449444462) (lf 3490145) (lf 3490145)))) (node (node (node (lf 42334217707533) (lf 783715955561054232) (lf 42334217707533) (lf 42334217707533)) (node (lf 103366442524836) (lf 6641602569237720039448) (lf 103366442524836) (lf 103366442524836)) (node (lf 102762974726248130400518164) (lf 108860308766746) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445854496202495295672) (lf 1044942872669356052) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5704458261) (lf 837764099630121004) (lf 5704458261) (lf 5704458261)) (node (lf 8389107741) (lf 9298059818845317169180) (lf 8389107741) (lf 8389107741)) (node (lf 6241869901) (lf 891787497707880456) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 747687701452734500) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 1080976071694614604) (lf 1368227) (lf 1368227)) (node (lf 1468220762757857351) (lf 7822347321140702724136) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638257831) (lf 1044912086343434252) (lf 15638257831) (lf 15638257831)) (node (lf 3522871) (lf 909834881834975282) (lf 3522871) (lf 3522871))) (node (node (lf 3020201997) (lf 6641602564839673528336) (lf 3020201997) (lf 3020201997)) (node (lf 13758980293) (lf 7527172400960118521908) (lf 13758980293) (lf 13758980293)) (node (lf 8255348851) (lf 882783596854001678) (lf 8255348851) (lf 8255348851)) (lf 3342703))) (node (node (node (lf 7527046280383705464964) (lf 774708756574732316) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16577388711) (lf 7379508360984463310872) (lf 16577388711) (lf 16577388711)) (node (lf 16577667287) (lf 882796795087323174) (lf 16577667287) (lf 16577667287)) (node (lf 139105067032763) (lf 1126035154961088532) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14362787998) (lf 963865988708352046) (lf 14362787998) (lf 14362787998)) (node (lf 4228309039) (lf 9297915704756752678942) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 7231871349203642138632) (lf 16980353229) (lf 16980353229)) (node (lf 3440913) (lf 8560172045895129923620) (lf 3440913) (lf 3440913))) (node (node (lf 161631296618535) (lf 1117010366271782998) (lf 161631296618535) (lf 161631296618535)) (node (lf 57729259970569) (lf 7379508371979579588652) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 1098955282677383180) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227975) (lf 1126010965704917042) (lf 3227975) (lf 3227975))) (node (node (lf 97318524477583) (lf 7527082309176361648144) (lf 97318524477583) (lf 97318524477583)) (node (lf 43435743043599) (lf 9371900852629469298742) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028053) (lf 909805197436993550) (lf 139104933028053) (lf 139104933028053)) (lf 3424633)))) (node (node (node (node (lf 22541666230281) (lf 3408255) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686383) (lf 6346382606463792283672) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 738665114336788488) (lf 7583965263) (lf 7583965263)) (node (lf 140204444672215) (lf 135247849275412) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 113811198697611) (lf 900809546275553310) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416524441) (lf 6420178592157042720796) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 7305541231908302716936) (lf 5973385241) (lf 5973385241)) (node (lf 16980549821) (lf 111055640870938) (lf 16980549821) (lf 16980549821))) (node (node (lf 33537050976269) (lf 927841589735833654) (lf 33537050976269) (lf 33537050976269)) (node (lf 466977) (lf 7379481348182792060968) (lf 466977) (lf 466977)) (node (lf 17114587343) (lf 9002920909869565952008) (lf 17114587343) (lf 17114587343)) (node (lf 3522847) (lf 882796790993535014) (lf 3522847) (lf 3522847))) (node (node (lf 89464347826477860678565896) (lf 7600743184681767469072) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7969930299079227113608) (lf 8043735273822407524396) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175161517) (lf 738668406630465550) (lf 16175161517) (lf 16175161517)) (node (lf 3473749) (lf 9003056054142271029322) (lf 3473749) (lf 3473749)))) (node (node (node (lf 756688309946753156) (lf 927831143100301328) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 31339638579237) (lf 8043492068447412797464) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027399313) (lf 10804936724) (lf 14027399313) (lf 14027399313)) (node (lf 136905775554793) (lf 1107976775717404692) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 97316510998665) (lf 918826693899681832) (lf 97316510998665) (lf 97316510998665)) (node (lf 137451705696443) (lf 7822194192156302082076) (lf 137451705696443) (lf 137451705696443)) (node (lf 52232909840411) (lf 74770146295816) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153061708849987774) (lf 1107994367903711258) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 122608365592719) (lf 1135009371618508858) (lf 122608365592719) (lf 122608365592719)) (node (lf 178126521466949) (lf 7527172394363048755240) (lf 178126521466949) (lf 178126521466949)) (node (lf 1810649) (lf 76967558938636) (lf 1810649) (lf 1810649)) (node (lf 3162411) (lf 8560199068592405823526) (lf 3162411) (lf 3162411))) (node (node (lf 8560118009301034123428) (lf 6862900443329807499280) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1053962173398212746) (lf 9371864819434403758126) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13503521126143666798638) (lf 9002749776382260445198) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3195235))) (node (node (node (lf 1207006484530167821) (lf 900809545872900120) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 134153036538020) (lf 7822194189957278826520) (lf 134153036538020) (lf 134153036538020)) (node (lf 16443482325) (lf 137447141023770) (lf 16443482325) (lf 16443482325)) (node (lf 68727732068443) (lf 1126007667169984532) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 29139004497941) (lf 963864889196724268) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091067) (lf 7822347314543632957468) (lf 16980091067) (lf 16980091067)) (node (lf 8389369941) (lf 1107960283042889736) (lf 8389369941) (lf 8389369941)) (node (lf 3547567) (lf 8560036937906308562980) (lf 3547567) (lf 3547567))) (node (node (lf 160531650773029) (lf 963883580894396494) (lf 160531650773029) (lf 160531650773029)) (node (lf 118211393167559) (lf 8043735271623384268840) (lf 118211393167559) (lf 118211393167559)) (node (lf 1108013067185733798) (lf 1125976880844062732) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3408193) (lf 1107993268392067122) (lf 3408193) (lf 3408193))) (node (node (lf 11879686285) (lf 7822194185559232315408) (lf 11879686285) (lf 11879686285)) (node (lf 13758980237) (lf 9371846808334429126708) (lf 13758980237) (lf 13758980237)) (node (lf 8255332403) (lf 78072707956750) (lf 8255332403) (lf 8255332403)) (lf 3457393))) (node (node (node (lf 1171471) (lf 837759151358033948) (lf 1171471) (lf 1171471)) (node (lf 3825655849) (lf 7379535382582227583000) (lf 3825655849) (lf 3825655849)) (node (lf 16577667287) (lf 111055640870945) (lf 16577667287) (lf 16577667287)) (node (lf 1144052860663447770) (lf 891802890870751258) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 84628054252200188107194376) (lf 1135002774548742190) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341871) (lf 7600833264370896437278) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 747672312316477448) (lf 1826911) (lf 1826911)) (node (lf 3424531) (lf 7453376408669798318116) (lf 3424531) (lf 3424531))) (node (node (lf 127005875314855) (lf 1135026963804553306) (lf 127005875314855) (lf 127005875314855)) (node (lf 119310502125765) (lf 7379517379178834346028) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117024664621465800) (lf 9076707888363561631756) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3457353) (lf 1126027458379579442) (lf 3457353) (lf 3457353))) (node (node (lf 96768768655502) (lf 7379517363785671557136) (lf 96768768655502) (lf 96768768655502)) (node (lf 100949364644900102929432590) (lf 7822338331533634011208) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138555110105300) (lf 9076842997451894620174) (lf 138555110105300) (lf 138555110105300)) (lf 3539321))))) (node (node (node (node (node (lf 1335429) (lf 3309947) (lf 1335429) (lf 1335429)) (node (lf 3288719401) (lf 7822320286348798918672) (lf 3288719401) (lf 3288719401)) (node (lf 122609439694991) (lf 9371900862525073948744) (lf 122609439694991) (lf 122609439694991)) (node (lf 2023543) (lf 9224470993237368012814) (lf 2023543) (lf 2023543))) (node (node (lf 1215997190170869775) (lf 963859940924637212) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 8120639541) (lf 7896107267041817853976) (lf 8120639541) (lf 8120639541)) (node (lf 1761479) (lf 107759522054177) (lf 1761479) (lf 1761479)) (node (lf 2072701) (lf 1125990074983677978) (lf 2072701) (lf 2072701))) (node (node (lf 2080612379) (lf 918833290969448500) (lf 2080612379) (lf 2080612379)) (node (lf 17114325179) (lf 9298059819944828796958) (lf 17114325179) (lf 17114325179)) (node (lf 6376054815) (lf 1044909887320375304) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 9002920925262728740900) (lf 3490073) (lf 3490073))) (node (node (lf 1384489) (lf 1144052854756982908) (lf 1384489) (lf 1384489)) (node (lf 128107668906183) (lf 7822320301741961707564) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925227) (lf 1107962482066833420) (lf 1925227) (lf 1925227)) (node (lf 3244363) (lf 1126034055449444402) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1188989886728962057) (lf 734170311808974864) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16174686377) (lf 7600761203478323494936) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 76974471151628) (lf 7583965257) (lf 7583965257)) (node (lf 140204310323415) (lf 891802890870751252) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 927837191354318991) (lf 981874339568369694) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094124083) (lf 8855148809891132719132) (lf 4094124083) (lf 4094124083)) (node (lf 14564384969) (lf 6051171642093026263048) (lf 14564384969) (lf 14564384969)) (node (lf 69827243663423) (lf 137447141163034) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 103364831715468) (lf 1116992774085738550) (lf 103364831715468) (lf 103364831715468)) (node (lf 1564861) (lf 7379508369780556333096) (lf 1564861) (lf 1564861)) (node (lf 778321) (lf 9076842994153359736840) (lf 778321) (lf 778321)) (node (lf 3309861) (lf 1098969576328544294) (lf 3309861) (lf 3309861))) (node (node (lf 97318121824393) (lf 9297843639466133225488) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663051) (lf 7600869301964008489006) (lf 1663051) (lf 1663051)) (node (lf 138554573144268) (lf 909805195020681230) (lf 138554573144268) (lf 138554573144268)) (node (lf 3359067) (lf 9076897073632771997770) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9597722763) (lf 1116982327450206224) (lf 9597722763) (lf 9597722763)) (node (lf 33538661720085) (lf 7379454317788934766616) (lf 33538661720085) (lf 33538661720085)) (node (lf 1753300) (lf 134149076582420) (lf 1753300) (lf 1753300)) (node (lf 136905641238745) (lf 127550328553492) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 7674638256168252850312) (lf 1080956280485314600) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124077) (lf 7379508363183486566428) (lf 4094124077) (lf 4094124077)) (node (lf 16846135515) (lf 74774172827656) (lf 16846135515) (lf 16846135515)) (node (lf 2105599) (lf 1126027458379579418) (lf 2105599) (lf 2105599))) (node (node (lf 270361) (lf 963880282359513160) (lf 270361) (lf 270361)) (node (lf 954875284611965060) (lf 9298059825442386935848) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 23757471850) (lf 76973196083212) (lf 23757471850) (lf 23757471850)) (node (lf 3391789) (lf 1044926380397887526) (lf 3391789) (lf 3391789))) (node (node (lf 3959808045) (lf 7527028265980833103888) (lf 3959808045) (lf 3959808045)) (node (lf 44535388872717) (lf 9298239972726016966702) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577380161131920359472) (lf 7305658328797149446158) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3178857))) (node (node (node (lf 112710479093899) (lf 981874339165716504) (lf 112710479093899) (lf 112710479093899)) (node (lf 93696104730989123407855654) (lf 7379481339386699038744) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65427317907527) (lf 882795691481792545) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827243630651) (lf 111058056986644) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 14429708441) (lf 810743601377476654) (lf 14429708441) (lf 14429708441)) (node (lf 16980091053) (lf 9298239962830412316700) (lf 16980091053) (lf 16980091053)) (node (lf 14832853205) (lf 7305649318299359805448) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 891802890870865956) (lf 3293453) (lf 3293453))) (node (node (lf 6641602578041397330052) (lf 1144027565989544014) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 126458200178887) (lf 9372080988917983051816) (lf 126458200178887) (lf 126458200178887)) (node (lf 66527500509225) (lf 9076545758776975998988) (lf 66527500509225) (lf 66527500509225)) (node (lf 3547567) (lf 1098987168514752562) (lf 3547567) (lf 3547567))) (node (node (lf 1433647) (lf 7379481334988652527632) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 7527172402059630149686) (lf 13758931085) (lf 13758931085)) (node (lf 68727597867093) (lf 882783599672721422) (lf 68727597867093) (lf 68727597867093)) (lf 3277173)))) (node (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 3288702993) (lf 9371846788543219826704) (lf 3288702993) (lf 3288702993)) (node (lf 936862535504150670) (lf 9371900864724097204300) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 69826975260727) (lf 3355656212) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 96216999387275) (lf 1144003926019784732) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416639157) (lf 9371864807339775852568) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 1098989367538040865) (lf 1777753) (lf 1777753)) (node (lf 14020102025499227422780) (lf 1044926379994693658) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 6107144219) (lf 981883685752750132) (lf 6107144219) (lf 6107144219)) (node (lf 12819226783) (lf 6641602578033813061672) (lf 12819226783) (lf 12819226783)) (node (lf 14967070935) (lf 1125974681821003784) (lf 14967070935) (lf 14967070935)) (node (lf 3440925) (lf 9076843009546522525732) (lf 3440925) (lf 3440925))) (node (node (lf 57727112241189) (lf 6346364587667236257808) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 7822338316140471222316) (lf 114912455598217) (lf 114912455598217)) (node (lf 8255266891) (lf 882783596853755918) (lf 8255266891) (lf 8255266891)) (node (lf 3457357) (lf 9076843027138708570180) (lf 3457357) (lf 3457357)))) (node (node (node (lf 92919001325701) (lf 774708755769425936) (lf 92919001325701) (lf 92919001325701)) (node (lf 7717953587) (lf 6346391613663047041048) (lf 7717953587) (lf 7717953587)) (node (lf 14027448521) (lf 882782497342234636) (lf 14027448521) (lf 14027448521)) (node (lf 1117028512710705334) (lf 1098968476816801812) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 82209907429036952849072136) (lf 1144003926154002462) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8254906427) (lf 7600815248872875294748) (lf 8254906427) (lf 8254906427)) (node (lf 16711885013) (lf 7453124191697502322696) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711701987074490430) (lf 1098986069003108378) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 990895282853224588) (lf 918836589504331834) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548465) (lf 9371756729744811786280) (lf 1548465) (lf 1548465)) (node (lf 729169) (lf 639588114645499916) (lf 729169) (lf 729169)) (node (lf 3227943) (lf 882796793812254758) (lf 3227943) (lf 3227943))) (node (node (lf 128104447402121) (lf 7822122127965194256400) (lf 128104447402121) (lf 128104447402121)) (node (lf 1486246157188956235) (lf 7527091332868290822190) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 138554572898476) (lf 1107963581577773070) (lf 138554572898476) (lf 138554572898476)) (node (lf 3408225) (lf 1108013059601711208) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1155085) (lf 734173610880778264) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593222676) (lf 8855193843688383250456) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 17247387674) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445854497302812360888) (lf 137447141163028) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 417819) (lf 783720904101576748) (lf 417819) (lf 417819)) (node (lf 4094074909) (lf 7600896313666168111132) (lf 4094074909) (lf 4094074909)) (node (lf 1126021967399051466) (lf 747672307484540936) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3219847) (lf 1108019656671526938) (lf 3219847) (lf 3219847))) (node (node (lf 1319065) (lf 1135017068199903304) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 7896125290236420390952) (lf 1630279) (lf 1630279)) (node (lf 15705358498) (lf 76969169600524) (lf 15705358498) (lf 15705358498)) (node (lf 3506485) (lf 1125991174495911974) (lf 3506485) (lf 3506485))) (node (node (lf 1417261) (lf 8855193839290336739344) (lf 1417261) (lf 1417261)) (node (lf 14027432139) (lf 7896026217641687826484) (lf 14027432139) (lf 14027432139)) (node (lf 132506789224625) (lf 9002758783581515202574) (lf 132506789224625) (lf 132506789224625)) (lf 3244399))) (node (node (node (lf 112711552966797) (lf 1144003925751349272) (lf 112711552966797) (lf 112711552966797)) (node (lf 16577405111) (lf 8855220865286147522584) (lf 16577405111) (lf 16577405111)) (node (lf 1540295949653041222) (lf 91262820859937) (lf 1540295949653041222) (lf 1540295949653041222)) (node (lf 114248139087094465260372026) (lf 1126027458379579412) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 14362591384) (lf 918829992434565166) (lf 14362591384) (lf 14362591384)) (node (lf 4228341807) (lf 7379454321087469649950) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 9076536749378697986056) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 1098968476816916516) (lf 3293455) (lf 3293455))) (node (node (lf 810742502000967812) (lf 1144030864524427348) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729259987013) (lf 9371729710346070769708) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404841) (lf 909804095509250060) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342661) (lf 111058056986674) (lf 3342661) (lf 3342661))) (node (node (lf 7449468967) (lf 9371729694952907980816) (lf 7449468967) (lf 7449468967)) (node (lf 44535523139655) (lf 9298086854736732602422) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936103172250681396) (lf 891790798927478798) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3277175)))) (node (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 9298239956233342550032) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 9372081028500401651824) (lf 1712209) (lf 1712209)) (node (lf 13798705064518622036022) (lf 127550328356884) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 113811198713999) (lf 810737553727979550) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622761) (lf 9372080980121890029592) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 6124949611188743929864) (lf 5973401625) (lf 5973401625)) (node (lf 16980599005) (lf 1125991174495322138) (lf 16980599005) (lf 16980599005))) (node (node (lf 50031738740763) (lf 1144013272338382900) (lf 50031738740763) (lf 50031738740763)) (node (lf 516129) (lf 7895981175048344272936) (lf 516129) (lf 516129)) (node (lf 14967038159) (lf 8560181037701221892104) (lf 14967038159) (lf 14967038159)) (node (lf 3408159) (lf 1125990074984284196) (lf 3408159) (lf 3408159))) (node (node (lf 57727112224777) (lf 6862873421732043227152) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 9371864818334892130348) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925323) (lf 78072707710990) (lf 1925323) (lf 1925323)) (node (lf 3375445) (lf 1044943972583931974) (lf 3375445) (lf 3375445)))) (node (node (node (lf 110511187435657) (lf 837759150552727568) (lf 110511187435657) (lf 110511187435657)) (node (lf 7718002739) (lf 7526983234382605828120) (lf 7718002739) (lf 7718002739)) (node (lf 16174948557) (lf 78072707817486) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955258445950812216) (lf 909818389160312852) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 97316511015049) (lf 819747502097350696) (lf 97316511015049) (lf 97316511015049)) (node (lf 8254873627) (lf 6420241642551826022428) (lf 8254873627) (lf 8254873627)) (node (lf 16711884953) (lf 74768535683080) (lf 16711884953) (lf 16711884953)) (node (lf 1153061709118619870) (lf 1044943972181000218) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 10551960982613844549646) (lf 981886984287633466) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 46734412161093) (lf 8855256902879259574312) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827037) (lf 8559928838321111941132) (lf 1827037) (lf 1827037)) (node (lf 3424553) (lf 891803993067012134) (lf 3424553) (lf 3424553))) (node (node (lf 128104984289417) (lf 6346391609265000529936) (lf 128104984289417) (lf 128104984289417)) (node (lf 981897982156300426) (lf 9298059828740921819182) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826572574767) (lf 7453223274187839537166) (lf 69826572574767) (lf 69826572574767)) (node (lf 3514795) (lf 1126035154961088622) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42334217805837) (lf 810737553325326360) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098981675520925860) (lf 7379472332187444281368) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564368581) (lf 111055640731674) (lf 14564368581) (lf 14564368581)) (node (lf 2056315) (lf 107759522054164) (lf 2056315) (lf 2056315))) (node (node (lf 3557007381) (lf 900814494413422636) (lf 3557007381) (lf 3557007381)) (node (lf 12685107381) (lf 7822338307344378200092) (lf 12685107381) (lf 12685107381)) (node (lf 8389369947) (lf 1044909887320178696) (lf 8389369947) (lf 8389369947)) (node (lf 3449251) (lf 7231871364596804927524) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 1117004868713644108) (lf 1351717) (lf 1351717)) (node (lf 179225630408775) (lf 8855364989270316662824) (lf 179225630408775) (lf 179225630408775)) (node (lf 16577781959) (lf 76973196132364) (lf 16577781959) (lf 16577781959)) (node (lf 3391803) (lf 1044942872669356082) (lf 3391803) (lf 3391803))) (node (node (lf 33538124849165) (lf 6715389541134645952528) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713566560397) (lf 7600959377255090946100) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852679219) (lf 891790796242960398) (lf 7852679219) (lf 7852679219)) (lf 3375473))) (node (node (node (lf 7527046286980976582794) (lf 783715955829489692) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1107989974287311014) (lf 7527082313574408159256) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1777879) (lf 1044926379994693665) (lf 1777879) (lf 1777879)) (node (lf 140204578791643) (lf 747687700647411738) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1253401) (lf 981880387217866798) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 6862963501421172195358) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 7305658325498614562824) (lf 14832738461) (lf 14832738461)) (node (lf 3457297) (lf 882795694300626980) (lf 3457297) (lf 3457297))) (node (node (lf 161631833489447) (lf 1135024764781297750) (lf 161631833489447) (lf 161631833489447)) (node (lf 99135164195684672269221896) (lf 7527082324569524437036) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905372803241) (lf 1107962482066341900) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293511) (lf 127550731649074) (lf 3293511) (lf 3293511))) (node (node (lf 105015105872015) (lf 7822230214356251344912) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556239) (lf 9298239977124063477814) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104933028021) (lf 9076707889463073259534) (lf 139104933028021) (lf 139104933028021)) (lf 3449251)))) (node (node (node (node (lf 40133852274697) (lf 3441023) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686313) (lf 6420169582758764707864) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 747672307484598280) (lf 5436465169) (lf 5436465169)) (node (lf 140204444672183) (lf 137447140966420) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 113811198828687) (lf 918823944785068062) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622825) (lf 7379409283991684235292) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 8559919828922833928200) (lf 8120901705) (lf 8120901705)) (node (lf 16980353213) (lf 127550328553498) (lf 16980353213) (lf 16980353213))) (node (node (lf 85835946946058649289785356) (lf 954863187500105782) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1056825) (lf 7527055300772736909352) (lf 1056825) (lf 1056825)) (node (lf 14966972575) (lf 9076707886164538376200) (lf 14966972575) (lf 14966972575)) (node (lf 3178789) (lf 891803990382493734) (lf 3178789) (lf 3178789))) (node (node (lf 97318121824421) (lf 7822104113566684741648) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560226109437932765320) (lf 9371900847131911159852) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16980517069) (lf 747675606019424270) (lf 16980517069) (lf 16980517069)) (node (lf 3490133) (lf 9076843030437243453514) (lf 3490133) (lf 3490133)))) (node (node (node (lf 900803498022609028) (lf 954852740864573456) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 33538661834789) (lf 9150296712871999160344) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948497) (lf 17247387668) (lf 16174948497) (lf 16174948497)) (node (lf 136905775554777) (lf 1125991174495322132) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 114908697043081) (lf 927833893154439208) (lf 114908697043081) (lf 114908697043081)) (node (lf 16778756283) (lf 7822203199355556839452) (lf 16778756283) (lf 16778756283)) (node (lf 67626072629275) (lf 882780298318872584) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056895) (lf 1126008766681628698) (lf 1056895) (lf 1056895))) (node (node (lf 999903581619609742) (lf 1144016570873266234) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 117111747322053) (lf 7600959370658021179432) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810641) (lf 738667307118788620) (lf 1810641) (lf 1810641)) (node (lf 3195179) (lf 909818391576526886) (lf 3195179) (lf 3195179))) (node (node (lf 8560081976655523119240) (lf 7526983229984559317008) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1679437) (lf 9298086850338686091310) (lf 1679437) (lf 1679437)) (node (lf 13503584176538449985582) (lf 9076536752677232869390) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3228003))) (node (node (node (lf 86321394720907) (lf 918823944382414872) (lf 86321394720907) (lf 86321394720907)) (node (lf 1499191) (lf 7895981166252251250712) (lf 1499191) (lf 1499191)) (node (lf 16443416773) (lf 137447611514906) (lf 16443416773) (lf 16443416773)) (node (lf 68727732068411) (lf 108859033698324) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 46731190542357) (lf 1080958479508570156) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058221) (lf 8855364982673246896156) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 1125974681820807176) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 747687705479266340) (lf 3178761) (lf 3178761))) (node (node (lf 160532187643941) (lf 981897979403911246) (lf 160532187643941) (lf 160532187643941)) (node (lf 127007486189767) (lf 8855392010868080934952) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 738667308058443788) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 1126007667169984562) (lf 3440961) (lf 3440961))) (node (node (lf 12684992677) (lf 7895981161854204739600) (lf 12684992677) (lf 12684992677)) (node (lf 14027432133) (lf 7822338320538517733428) (lf 14027432133) (lf 14027432133)) (node (lf 2007157) (lf 1098956382189010958) (lf 2007157) (lf 2007157)) (lf 3482023))) (node (node (node (lf 25840603766799) (lf 900809546141335580) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655833) (lf 7600896311467144855576) (lf 3825655833) (lf 3825655833)) (node (lf 14967038151) (lf 134148203626529) (lf 14967038151) (lf 14967038151)) (node (lf 1144052860663447738) (lf 1044925280483049498) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 12416393353) (lf 1144009973803499566) (lf 12416393353) (lf 12416393353)) (node (lf 8523341855) (lf 7895981169550786134046) (lf 8523341855) (lf 8523341855)) (node (lf 6376087631) (lf 9076545756577952743432) (lf 6376087631) (lf 6376087631)) (node (lf 3375385) (lf 8560181053094384680996) (lf 3375385) (lf 3375385))) (node (node (lf 819750800968704162) (lf 1117024659922944112) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 128106595147973) (lf 7527091331768779194412) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621465768) (lf 1044912086746726412) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3490121) (lf 134148204118066) (lf 3490121) (lf 3490121))) (node (node (lf 104465417232526) (lf 7527091316375616405520) (lf 104465417232526) (lf 104465417232526)) (node (lf 114912858300615) (lf 9371864833728054919240) (lf 114912858300615) (lf 114912858300615)) (node (lf 138555110105268) (lf 1098956382189502478) (lf 138555110105268) (lf 138555110105268)) (lf 3187075))))) (node (node (node (node (node (lf 1335435) (lf 3342715) (lf 1335435) (lf 1335435)) (node (lf 3288719377) (lf 7896107262643771342864) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 9371909869724328706120) (lf 122609439662223) (lf 122609439662223)) (node (lf 69827109511255) (lf 9224480000436622770190) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1216014783430656015) (lf 981874339434151964) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 3825541145) (lf 8855337958876459368472) (lf 3825541145) (lf 3825541145)) (node (lf 2023639) (lf 107760797466692) (lf 2023639) (lf 2023639)) (node (lf 14020102025499227619420) (lf 91262820859930) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 32437673631771) (lf 927840490224205876) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292335) (lf 7600977379558972555294) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 74774173073416) (lf 8523604047) (lf 8523604047)) (node (lf 3522841) (lf 9076707901557701165092) (lf 3522841) (lf 3522841))) (node (node (lf 26940786663461) (lf 5756068777307456864272) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125705) (lf 7896107278036934131756) (lf 119310502125705) (lf 119310502125705)) (node (lf 8255299691) (lf 9076897039547911536652) (lf 8255299691) (lf 8255299691)) (node (lf 3293515) (lf 1126035154961088562) (lf 3293515) (lf 3293515)))) (node (node (node (lf 84122371432581) (lf 734172510832263184) (lf 84122371432581) (lf 84122371432581)) (node (lf 16174686353) (lf 7895909108658213191704) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 76968028749836) (lf 5436416017) (lf 5436416017)) (node (lf 140204310192311) (lf 909817289648668692) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 927837191354310794) (lf 1080953531370700830) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8254890043) (lf 9150296715071022415900) (lf 8254890043) (lf 8254890043)) (node (lf 16711885015) (lf 6124958618387998687240) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186634747998) (lf 891820483057057818) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 120957017759884) (lf 1135007172595253302) (lf 120957017759884) (lf 120957017759884)) (node (lf 1564857) (lf 7527082322370501181480) (lf 1564857) (lf 1564857)) (node (lf 1056863) (lf 9224416946743304585224) (lf 1056863) (lf 1056863)) (node (lf 3326245) (lf 1107976775717503014) (lf 3326245) (lf 3326245))) (node (node (lf 128104984289447) (lf 9371630615761105649680) (lf 128104984289447) (lf 128104984289447)) (node (lf 50033081294923) (lf 7822230230848925761582) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554573144236) (lf 1044913185855062030) (lf 138554573144236) (lf 138554573144236)) (node (lf 3539291) (lf 9224471026222716846154) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13624254603) (lf 1134996725959720976) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 7527028270378879615000) (lf 64324987297813) (lf 64324987297813)) (node (lf 1786068) (lf 90162369667098) (lf 1786068) (lf 1786068)) (node (lf 136905641238713) (lf 7382384660) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7674638256168252833928) (lf 1116985077504344104) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094124061) (lf 7527082315773431414812) (lf 4094124061) (lf 4094124061)) (node (lf 14967070923) (lf 1098953083653881864) (lf 14967070923) (lf 14967070923)) (node (lf 2105597) (lf 134148204118042) (lf 2105597) (lf 2105597))) (node (node (lf 270353) (lf 981894680869027912) (lf 270353) (lf 270353)) (node (lf 112163609419908) (lf 9371846801737359360040) (lf 112163609419908) (lf 112163609419908)) (node (lf 1925351) (lf 1098955282677137420) (lf 1925351) (lf 1925351)) (node (lf 3326259) (lf 9076843010646034153510) (lf 3326259) (lf 3326259))) (node (node (lf 163834346455084) (lf 7600815242275805528080) (lf 163834346455084) (lf 163834346455084)) (node (lf 12249052440094493458444) (lf 7379517383576880857140) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16175145169) (lf 7453232281387094294542) (lf 16175145169) (lf 16175145169)) (lf 3211625))) (node (node (node (lf 95118293082253) (lf 1080953530968047640) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437512784544570728498) (lf 7527055291976643887128) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 12618104422856315822150) (lf 882795695575695396) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 69827243499579) (lf 1126010965704917012) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14429905049) (lf 819750800632234030) (lf 14429905049) (lf 14429905049)) (node (lf 16980091037) (lf 9372026939125384740892) (lf 16980091037) (lf 16980091037)) (node (lf 14832853197) (lf 8560027915313891016712) (lf 14832853197) (lf 14832853197)) (node (lf 3326221) (lf 909817289648783396) (lf 3326221) (lf 3326221))) (node (node (lf 810742502202319010) (lf 1080980469741125716) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1646665) (lf 7379481350381815316524) (lf 1646665) (lf 1646665)) (node (lf 1621357445551554600) (lf 9224119711366920847372) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3178821) (lf 1107994367903711282) (lf 3178821) (lf 3178821))) (node (node (lf 3288719375) (lf 7527055287578597376016) (lf 3288719375) (lf 3288719375)) (node (lf 14832738445) (lf 9371846809433940754486) (lf 14832738445) (lf 14832738445)) (node (lf 68727597867061) (lf 9002893891570336563214) (lf 68727597867061) (lf 68727597867061)) (lf 3309941)))) (node (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 3288670225) (lf 9298086833846011674640) (lf 3288670225) (lf 3288670225)) (node (lf 999913480378728590) (lf 8855392031758801862734) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 65428660084791) (lf 107756703137812) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 113809185431691) (lf 756694358199435294) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416639145) (lf 8855364980474223640600) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 630578715964833800) (lf 5973401685) (lf 5973401685)) (node (lf 14020102025498824769596) (lf 91266847391770) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 50031738724379) (lf 1080962877555081268) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 7379472340983537303592) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 8560172030501967134728) (lf 14967070927) (lf 14967070927)) (node (lf 3473693) (lf 9224416962136467374116) (lf 3473693) (lf 3473693))) (node (node (lf 57727112241161) (lf 6420151563962208682000) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906181) (lf 7896125292435443646508) (lf 128107668906181) (lf 128107668906181)) (node (lf 1007723) (lf 891790796242714638) (lf 1007723) (lf 1007723)) (node (lf 3359055) (lf 1098986069003452484) (lf 3359055) (lf 3359055)))) (node (node (node (lf 110511187370117) (lf 783715955024183312) (lf 110511187370117) (lf 110511187370117)) (node (lf 3959873587) (lf 6420178589958019465240) (lf 3959873587) (lf 3959873587)) (node (lf 16174948559) (lf 882782501436162060) (lf 16174948559) (lf 16174948559)) (node (lf 1144050110474928310) (lf 1125990074983677972) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 82209907429036952849055752) (lf 774711505823563816) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3959840795) (lf 7822176177757792567324) (lf 3959840795) (lf 3959840795)) (node (lf 14564368537) (lf 8559928836122088685576) (lf 14564368537) (lf 14564368537)) (node (lf 140204578889951) (lf 1107993268392067098) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1302559) (lf 927843788759089210) (lf 1302559) (lf 1302559)) (node (lf 1515697) (lf 7379517376979811090472) (lf 1515697) (lf 1515697)) (node (lf 729121) (lf 6051171644292049518604) (lf 729121) (lf 729121)) (node (lf 3309863) (lf 9002893904764476096550) (lf 3309863) (lf 3309863))) (node (node (lf 97318121808009) (lf 8855139796094808195088) (lf 97318121808009) (lf 97318121808009)) (node (lf 1486246157188972619) (lf 7822239238048180518958) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 69826572574827) (lf 1125977980355690510) (lf 69826572574827) (lf 69826572574827)) (node (lf 3440993) (lf 1126027458379628648) (lf 3440993) (lf 3440993)))) (node (node (node (lf 24740957921293) (lf 756694357796782104) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025317) (lf 9297915701458217795608) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262711230532) (lf 107756703195162) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9445854497302812229816) (lf 891820483057057812) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 150636448661524) (lf 810742501865848876) (lf 150636448661524) (lf 150636448661524)) (node (lf 8389107765) (lf 7822320292945868685340) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 74770146344968) (lf 1810525) (lf 1810525)) (node (lf 3252619) (lf 1126034055449444378) (lf 3252619) (lf 3252619))) (node (node (lf 1319057) (lf 1144024267454660680) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 8043699242826365239336) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577798375) (lf 882782497342177292) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 9224480013630762303526) (lf 3359031) (lf 3359031))) (node (node (lf 3288703013) (lf 9371702673355143708688) (lf 3288703013) (lf 3288703013)) (node (lf 114912724082829) (lf 9371765743541136310324) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153054011328954544) (lf 9076545759876487626766) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3285391))) (node (node (node (lf 6346382602072256233604) (lf 734173611149213724) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819292327) (lf 9297942723055982067736) (lf 12819292327) (lf 12819292327)) (node (lf 12618104422856315822150) (lf 91268122558502) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 140204713140443) (lf 137447141654548) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 117659959279768) (lf 927837191689322542) (lf 117659959279768) (lf 117659959279768)) (node (lf 4228341791) (lf 7822176178857304195102) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 9224110701968642834440) (lf 16980353237) (lf 16980353237)) (node (lf 3375377) (lf 1107975676205875236) (lf 3375377) (lf 3375377))) (node (node (lf 1368103) (lf 981902377450422358) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 6715425585324827770924) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 1044912086343630860) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162439) (lf 1098989367538040882) (lf 3162439) (lf 3162439))) (node (node (lf 7449468943) (lf 6715425569931664982032) (lf 7449468943) (lf 7449468943)) (node (lf 52232104534087) (lf 8855392018564662329398) (lf 52232104534087) (lf 52232104534087)) (node (lf 13724918087124272185396) (lf 9076689875064563744782) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 3375481)))) (node (node (node (node (lf 882795696314450053) (lf 3359103) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11879702697) (lf 5829873772398985314328) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 630578723279699976) (lf 5436465229) (lf 5436465229)) (node (lf 13798732086116386258998) (lf 7382188052) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 96217938911371) (lf 819744752982736926) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416622745) (lf 6198817663272125448220) (lf 12416622745) (lf 12416622745)) (node (lf 5973385289) (lf 630578717978099720) (lf 5973385289) (lf 5973385289)) (node (lf 16980598973) (lf 107756703334426) (lf 16980598973) (lf 16980598973))) (node (node (lf 6107389979) (lf 837769597188259894) (lf 6107389979) (lf 6107389979)) (node (lf 499745) (lf 9371720700947792756776) (lf 499745) (lf 499745)) (node (lf 17114587351) (lf 891787500392595464) (lf 17114587351) (lf 17114587351)) (node (lf 3440927) (lf 9224471005331995918372) (lf 3440927) (lf 3440927))) (node (node (lf 89462576903014139050622984) (lf 7379382255796850196496) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128107668906121) (lf 7822347323339725979692) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846250187) (lf 1098956382188765198) (lf 16846250187) (lf 16846250187)) (node (lf 3391829) (lf 1107994367904038982) (lf 3391829) (lf 3391829)))) (node (node (node (lf 110512261177481) (lf 900809545336029200) (lf 110512261177481) (lf 110512261177481)) (node (lf 11289920815357227335731) (lf 7600770210677578252312) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 14027432081) (lf 10804740116) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955258445145505848) (lf 1044926379994693652) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 114908697059465) (lf 837761900606865448) (lf 114908697059465) (lf 114908697059465)) (node (lf 94905178124558541550665754) (lf 6641602571436743295004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 738665108095533064) (lf 1794139) (lf 1794139)) (node (lf 9445881521099733975230) (lf 108859033698330) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12819095695) (lf 1080966176089964602) (lf 12819095695) (lf 12819095695)) (node (lf 178125984563269) (lf 9297978760649094119464) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827033) (lf 639588120282644492) (lf 1827033) (lf 1827033)) (node (lf 3506473) (lf 9076689888258703278118) (lf 3506473) (lf 3506473))) (node (node (lf 128105521160329) (lf 6420178585559972954128) (lf 128105521160329) (lf 128105521160329)) (node (lf 1053955576194228362) (lf 9371846805035894243374) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 62129856700463) (lf 8560027918612425900046) (lf 62129856700463) (lf 62129856700463)) (node (lf 3539297) (lf 9224480056511715786868) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1206988891270283277) (lf 819744752580083736) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 134153036562613) (lf 7527046284777389129752) (lf 134153036562613) (lf 134153036562613)) (node (lf 16443449557) (lf 7382245402) (lf 16443449557) (lf 16443449557)) (node (lf 69827377979507) (lf 1098986069003108372) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 5704491029) (lf 918828892922937388) (lf 5704491029) (lf 5704491029)) (node (lf 12685107373) (lf 9298077833243826683932) (lf 12685107373) (lf 12685107373)) (node (lf 6241869853) (lf 74774172876808) (lf 6241869853) (lf 6241869853)) (node (lf 3482023) (lf 7305658340891777351716) (lf 3482023) (lf 3482023))) (node (node (lf 29140078370853) (lf 1135019267223158860) (lf 29140078370853) (lf 29140078370853)) (node (lf 179226167279687) (lf 9298086847040151207976) (lf 179226167279687) (lf 179226167279687)) (node (lf 16577781927) (lf 1098955282677186572) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 107759522054194) (lf 3350935) (lf 3350935))) (node (node (lf 11068316686594672459788) (lf 7379472327789397770256) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14832738507) (lf 7822320306140008218676) (lf 14832738507) (lf 14832738507)) (node (lf 8255365235) (lf 909805195020877838) (lf 8255365235) (lf 8255365235)) (lf 3408241))) (node (node (node (lf 7527046286980775231620) (lf 810737553593761820) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515577) (lf 7822230218754297856024) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 108856349179937) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204578660539) (lf 90163309215770) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10330573028833030774804) (lf 1080959579020197934) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8523341879) (lf 7379472335485979164702) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 7453232278088559411208) (lf 16980353181) (lf 16980353181)) (node (lf 3490065) (lf 9076680879959936892964) (lf 3490065) (lf 3490065))) (node (node (lf 161631833538599) (lf 1144031964036055126) (lf 161631833538599) (lf 161631833538599)) (node (lf 99135754527527676485877768) (lf 7822230229749414133804) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789159081) (lf 1125976880844259340) (lf 132506789159081) (lf 132506789159081)) (node (lf 3342663) (lf 1099005860212703282) (lf 3342663) (lf 3342663))) (node (node (lf 855780697969049742) (lf 7896017190651223769104) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028197523471) (lf 8043708259921224646714) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905641074869) (lf 9224281842053018107918) (lf 136905641074869) (lf 136905641074869)) (lf 3473785)))) (node (node (node (node (lf 40134926016521) (lf 3473791) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686289) (lf 6862891440528599253016) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 882780302412906504) (lf 5436448841) (lf 5436448841)) (node (lf 136905775440087) (lf 747687700647411732) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 783713206245908618) (lf 927831144039825438) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711622809) (lf 7600770212876601507868) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 9002641686692668473352) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345000124) (lf 7382384666) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663781805736280084) (lf 963870386754863158) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 401441) (lf 7822203205952626606120) (lf 401441) (lf 401441)) (node (lf 17114587295) (lf 9224281838754483224584) (lf 17114587295) (lf 17114587295)) (node (lf 3195173) (lf 909818389160411174) (lf 3195173) (lf 3195173))) (node (node (lf 101716168335525) (lf 7895891089861657165840) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262138234951729288) (lf 9371909854331165917228) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16980517037) (lf 78068681228302) (lf 16980517037) (lf 16980517037)) (node (lf 3539285) (lf 1098989367538335818) (lf 3539285) (lf 3539285)))) (node (node (node (lf 900812294115631236) (lf 963859940119330832) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 29140480991253) (lf 9297870665461944008728) (lf 29140480991253) (lf 29140480991253)) (node (lf 8855378520966094717072) (lf 108856349040660) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136905775554745) (lf 107756703334420) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 114910844559497) (lf 954855490918711336) (lf 114910844559497) (lf 114910844559497)) (node (lf 16778772667) (lf 8043564128240474112028) (lf 16778772667) (lf 16778772667)) (node (lf 12765696389844770185290) (lf 891787497707831304) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 1056893) (lf 1126010965704917018) (lf 1056893) (lf 1056893))) (node (node (lf 1318945) (lf 918844286085726280) (lf 1318945) (lf 1318945)) (node (lf 112713432342661) (lf 7822320299542938452008) (lf 112713432342661) (lf 112713432342661)) (node (lf 1777873) (lf 747674506507747340) (lf 1777873) (lf 1777873)) (node (lf 3244331) (lf 9002920926362240368678) (lf 3244331) (lf 3244331))) (node (node (lf 8560118005452542083208) (lf 6420223621556246741008) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535388921925) (lf 8855392014166615818286) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 9224110705267177717774) (lf 1974385) (lf 1974385)) (lf 3260771))) (node (node (node (lf 95117487743115) (lf 927831143637172248) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339772796967) (lf 8043555118842196099096) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269854716100) (lf 747687700647411745) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 68727731871803) (lf 1098987168514752532) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 46732801155093) (lf 1116987276527599660) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058205) (lf 8855392004271011168284) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 6125057697579801018376) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 9076545771971115532324) (lf 3211529) (lf 3211529))) (node (node (lf 160532187676709) (lf 1080977171206242382) (lf 160532187676709) (lf 160532187676709)) (node (lf 117661570236615) (lf 9298113868637915480104) (lf 117661570236615) (lf 117661570236615)) (node (lf 66528037642313) (lf 9002749775282748817420) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473729) (lf 909835981346619442) (lf 3473729) (lf 3473729))) (node (node (lf 11611185293) (lf 9371720687753653223440) (lf 11611185293) (lf 11611185293)) (node (lf 114912724033677) (lf 8043699249423435006004) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528306159669) (lf 1107963581577969678) (lf 66528306159669) (lf 66528306159669)) (lf 3506545))) (node (node (node (lf 43432789811215) (lf 918823944650850332) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639543) (lf 7896044216647034552344) (lf 8120639543) (lf 8120639543)) (node (lf 16577716439) (lf 137447141163041) (lf 16577716439) (lf 16577716439)) (node (lf 1144052860663316666) (lf 90167335747610) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 14563877001) (lf 819754099167117364) (lf 14563877001) (lf 14563877001)) (node (lf 12819325111) (lf 7527082316872943042590) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 882780298319118344) (lf 6376087583) (lf 6376087583)) (node (lf 3408153) (lf 9002902910864219226148) (lf 3408153) (lf 3408153))) (node (node (lf 1035923583082487970) (lf 1144046257687216240) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 110514274869385) (lf 7822239236948668891180) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110232232) (lf 9003056020057410568204) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3539273) (lf 135247849963570) (lf 3539273) (lf 3539273))) (node (node (lf 104465350049934) (lf 7822239221555506102288) (lf 104465350049934) (lf 104465350049934)) (node (lf 114912858300559) (lf 9298086864632337252424) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135043461982617780) (lf 1107963581578461198) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3219847))))) (node (node (node (node (node (lf 10872766596) (lf 3375485) (lf 10872766596) (lf 10872766596)) (node (lf 7583703087) (lf 8855337954478412857360) (lf 7583703087) (lf 7583703087)) (node (lf 999913480378728646) (lf 9298239987019668127816) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 69827109511223) (lf 90162369609748) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1216014783430770703) (lf 1116982328255512604) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639529) (lf 9298059816646293913624) (lf 8120639529) (lf 8120639529)) (node (lf 14967038151) (lf 909835981346619425) (lf 14967038151) (lf 14967038151)) (node (lf 14020102025499227619388) (lf 882796790993436698) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 50029859676187) (lf 954862087988478004) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292319) (lf 8855392005370522796062) (lf 12819292319) (lf 12819292319)) (node (lf 6375989279) (lf 1098953083654127624) (lf 6375989279) (lf 6375989279)) (node (lf 3375389) (lf 1044925280886259748) (lf 3375389) (lf 3375389))) (node (node (lf 31338833174565) (lf 5829855753602429288464) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 9371846803936382615596) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960523) (lf 78067070566414) (lf 7449960523) (lf 7449960523)) (node (lf 3342667) (lf 1044942873072304196) (lf 3342667) (lf 3342667)))) (node (node (node (lf 92918464454789) (lf 734173610343907344) (lf 92918464454789) (lf 92918464454789)) (node (lf 32439284441139) (lf 8043483061248158040088) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965201) (lf 76969169657868) (lf 7583965201) (lf 7583965201)) (node (lf 1144050661371723990) (lf 1044925280483049492) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 9346855575561) (lf 1116982328389730334) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341811) (lf 9371657643955939688476) (lf 4228341811) (lf 4228341811)) (node (lf 14564384921) (lf 639585917232857096) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186634616894) (lf 1044942872669356058) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 120958896832669) (lf 1144014371850010678) (lf 120958896832669) (lf 120958896832669)) (node (lf 1564849) (lf 7822230227550390878248) (lf 1564849) (lf 1564849)) (node (lf 778273) (lf 1098953083654619144) (lf 778273) (lf 778273)) (node (lf 3162407) (lf 1125991174495420454) (lf 3162407) (lf 3162407))) (node (node (lf 101716168335497) (lf 5829873768000938803216) (lf 101716168335497) (lf 101716168335497)) (node (lf 58829174317131) (lf 9371756733043346669614) (lf 58829174317131) (lf 58829174317131)) (node (lf 131957100478636) (lf 78072707760142) (lf 131957100478636) (lf 131957100478636)) (node (lf 3318163) (lf 9224480033421971603530) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624270987) (lf 1144003925214478352) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 7822176175558769311768) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1786070) (lf 10804936730) (lf 1786070) (lf 1786070)) (node (lf 136905641107641) (lf 134148203626516) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 221205) (lf 1134999476013858856) (lf 221205) (lf 221205)) (node (lf 8389107771) (lf 8855256896282189807644) (lf 8389107771) (lf 8389107771)) (node (lf 16846151899) (lf 1107960283042840584) (lf 16846151899) (lf 16846151899)) (node (lf 2105593) (lf 135247849963546) (lf 2105593) (lf 2105593))) (node (node (lf 1319071) (lf 1080973872671359048) (lf 1319071) (lf 1319071)) (node (lf 116561655931012) (lf 7600977385056530694184) (lf 116561655931012) (lf 116561655931012)) (node (lf 1892515) (lf 1125976880844013580) (lf 1892515) (lf 1892515)) (node (lf 3391797) (lf 1098969576329035814) (lf 3391797) (lf 3391797))) (node (node (lf 163834346553388) (lf 7822176171160722800656) (lf 163834346553388) (lf 163834346553388)) (node (lf 12249052440094493409292) (lf 7527091336166825705524) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16175145137) (lf 8560036925811680657422) (lf 16175145137) (lf 16175145137)) (lf 3309929))) (node (node (node (lf 112710479126669) (lf 1116982327987077144) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437512784544570728486) (lf 7600842268271616311320) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1540282755513507910) (lf 891802890870751265) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 67627683373115) (lf 127550731649044) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 14429905055) (lf 837765199141748782) (lf 14429905055) (lf 14429905055)) (node (lf 1564735) (lf 9372080982320913285148) (lf 1564735) (lf 1564735)) (node (lf 16980353243) (lf 738665113061720072) (lf 16980353243) (lf 16980353243)) (node (lf 3211535) (lf 1044925280483164196) (lf 3211535) (lf 3211535))) (node (node (lf 774711505958748292) (lf 1117009266760155220) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535120453701) (lf 7527055302971760164908) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621361843598065704) (lf 882782497342373900) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3195205) (lf 1126008766681628722) (lf 3195205) (lf 3195205))) (node (node (lf 4228243495) (lf 7822203192758487072784) (lf 4228243495) (lf 4228243495)) (node (lf 8117504253868195217548) (lf 7822338321638029361206) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528305913909) (lf 9076680867865308987406) (lf 66528305913909) (lf 66528305913909)) (lf 3211639)))) (node (node (node (node (lf 11074117765) (lf 3473789) (lf 11074117765) (lf 11074117765)) (node (lf 7583703081) (lf 8855391997673941401616) (lf 7583703081) (lf 7583703081)) (node (lf 999913480378695822) (lf 9298239990318203011150) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 69826975031351) (lf 108856348983316) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 96217938927759) (lf 774708756708950046) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639129) (lf 8855401009271242670104) (lf 12416639129) (lf 12416639129)) (node (lf 5973401673) (lf 630578716367486984) (lf 5973401673) (lf 5973401673)) (node (lf 16980599029) (lf 1098969576328445978) (lf 16980599029) (lf 16980599029))) (node (node (lf 3959676955) (lf 1116991674574110772) (lf 3959676955) (lf 3959676955)) (node (lf 17114325151) (lf 7527046293573482151976) (lf 17114325151) (lf 17114325151)) (node (lf 17114587355) (lf 9002893888271801679880) (lf 17114587355) (lf 17114587355)) (node (lf 3490077) (lf 1098968476817408036) (lf 3490077) (lf 3490077))) (node (node (lf 26940786647049) (lf 6641512492847125954576) (lf 26940786647049) (lf 26940786647049)) (node (lf 119310502109321) (lf 8043699245025388494892) (lf 119310502109321) (lf 119310502109321)) (node (lf 876619) (lf 909805195020632078) (lf 876619) (lf 876619)) (node (lf 3440975) (lf 1107993268392411204) (lf 3440975) (lf 3440975)))) (node (node (node (lf 110512261111941) (lf 810737552788455440) (lf 110512261111941) (lf 110512261111941)) (node (lf 63225878470707) (lf 6641539518842936737816) (lf 63225878470707) (lf 63225878470707)) (node (lf 14027448465) (lf 78073982828558) (lf 14027448465) (lf 14027448465)) (node (lf 2039929) (lf 91262820859924) (lf 2039929) (lf 2039929))) (node (node (lf 79724190736521) (lf 783718705078321192) (lf 79724190736521) (lf 79724190736521)) (node (lf 8254873651) (lf 7895963154052764991516) (lf 8254873651) (lf 8254873651)) (node (lf 16711885001) (lf 639585921259388936) (lf 16711885001) (lf 16711885001)) (node (lf 140204578889919) (lf 1126007667169984538) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10551960982613844549658) (lf 954865386523361338) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 9445588753034933305504) (lf 7527091329569755938856) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 663585) (lf 6124958620587021942796) (lf 663585) (lf 663585)) (node (lf 3326247) (lf 9076680881059448520742) (lf 3326247) (lf 3326247))) (node (node (lf 101716168319113) (lf 9297861653864642740240) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410416455883) (lf 7822320302841473335342) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856929839) (lf 6125057700878335901710) (lf 62129856929839) (lf 62129856929839)) (node (lf 3473761) (lf 9224480049914646020200) (lf 3473761) (lf 3473761)))) (node (node (node (lf 42333143965709) (lf 774708756306296856) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702859460773) (lf 9371702677753190219800) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308438262711230484) (lf 108856349040666) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 9445854497302006923448) (lf 909834881834975252) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3556974613) (lf 819749701120606252) (lf 3556974613) (lf 3556974613)) (node (lf 4094009373) (lf 8855337961075482624028) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 882780298318921736) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 1126035154961088538) (lf 3318163) (lf 3318163))) (node (node (lf 1351843) (lf 927853684363739212) (lf 1351843) (lf 1351843)) (node (lf 1468220762757857351) (lf 9371864816135868874792) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638257863) (lf 891789696731136012) (lf 15638257863) (lf 15638257863)) (node (lf 3506487) (lf 891820483057057842) (lf 3506487) (lf 3506487))) (node (node (lf 4094009381) (lf 6420241635954756255760) (lf 4094009381) (lf 4094009381)) (node (lf 121509793849541) (lf 9371783757939645825076) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986913395) (lf 9224119712466432475150) (lf 7986913395) (lf 7986913395)) (lf 3309935))) (node (node (node (lf 7526974222789667537028) (lf 756694358065217564) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16577454263) (lf 6862999526919656341528) (lf 16577454263) (lf 16577454263)) (node (lf 14564384967) (lf 882796790993436705) (lf 14564384967) (lf 14564384967)) (node (lf 140204713140411) (lf 1126034055449444372) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 14362787992) (lf 954858789453594670) (lf 14362787992) (lf 14362787992)) (node (lf 8523341883) (lf 8855193846986918133790) (lf 8523341883) (lf 8523341883)) (node (lf 14832803997) (lf 747672308289945608) (lf 14832803997) (lf 14832803997)) (node (lf 3408145) (lf 1125990074983792676) (lf 3408145) (lf 3408145))) (node (node (lf 30239724216359) (lf 1080981569252753494) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 6862999537914772619308) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915945) (lf 76973196328972) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211591) (lf 1107996566926999602) (lf 3211591) (lf 3211591))) (node (node (lf 61026049777679) (lf 7379508356586416799760) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556295) (lf 9298113876334496874550) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936101522781667380) (lf 8560199055398266290190) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 3408249)))) (node (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 11879702673) (lf 6198808653873847435288) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 738665108095639560) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672231) (lf 134148203429908) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 113810124955787) (lf 837759151492251678) (lf 113810124955787) (lf 113810124955787)) (node (lf 16711622837) (lf 6346391615862070296604) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 7231754255613330292744) (lf 8120901717) (lf 8120901717)) (node (lf 16980549853) (lf 108856349179930) (lf 16980549853) (lf 16980549853))) (node (node (lf 15944730714125) (lf 900819991971561526) (lf 15944730714125) (lf 15944730714125)) (node (lf 466993) (lf 6715398561528040243240) (lf 466993) (lf 466993)) (node (lf 14967038111) (lf 8560199052099731406856) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 9224480012531250675748) (lf 3490079) (lf 3490079))) (node (node (lf 89464347826477860678582280) (lf 7526956208386795044880) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262142083443769540) (lf 7896161321232462676012) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16980517099) (lf 1107963581577723918) (lf 16980517099) (lf 16980517099)) (node (lf 3424597) (lf 1044946171607187530) (lf 3424597) (lf 3424597)))) (node (node (node (lf 110512261243017) (lf 918823943845543952) (lf 110512261243017) (lf 110512261243017)) (node (lf 1482805) (lf 7822131139562495524888) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 17247191060) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955257345633878072) (lf 1098969576328445972) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 114910844559503) (lf 900812295390167080) (lf 114910844559503) (lf 114910844559503)) (node (lf 12752224443) (lf 7379472334386467536924) (lf 12752224443) (lf 12752224443)) (node (lf 67626206978123) (lf 747672307484491784) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153061709118423230) (lf 1098987168514752538) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 14966579343) (lf 1116994973108994106) (lf 14966579343) (lf 14966579343)) (node (lf 178126521434181) (lf 9371765736944066543656) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827025) (lf 9076437672385918910476) (lf 1827025) (lf 1827025)) (node (lf 3522857) (lf 9224263840848648126502) (lf 3522857) (lf 3522857))) (node (node (lf 6789194545579406164104) (lf 6641539514444890226704) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1053962173263995018) (lf 7822338317239982850094) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 69826438094895) (lf 738668411596603406) (lf 69826438094895) (lf 69826438094895)) (lf 3162467))) (node (node (node (lf 1207006484530069517) (lf 837759151089598488) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 134152768102564) (lf 7600833261072361553944) (lf 134152768102564) (lf 134152768102564)) (node (lf 14832804037) (lf 8657944602) (lf 14832804037) (lf 14832804037)) (node (lf 69827377979451) (lf 1107993268392067092) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 5704687637) (lf 927836092177694764) (lf 5704687637) (lf 5704687637)) (node (lf 12685107357) (lf 9371864809538799108124) (lf 12685107357) (lf 12685107357)) (node (lf 6241820749) (lf 1098953083653931016) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 7453232293481722200100) (lf 3514795) (lf 3514795))) (node (node (lf 1315079681447624741) (lf 954876381639639118) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 179226167328839) (lf 7896161319033439420456) (lf 179226167328839) (lf 179226167328839)) (node (lf 15503777959) (lf 1107962482066145292) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 1098986069003108402) (lf 3375425) (lf 3375425))) (node (node (lf 11879686309) (lf 7527046280379342618640) (lf 11879686309) (lf 11879686309)) (node (lf 121509793849485) (lf 7896107282434980642868) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986896947) (lf 1044913185855258638) (lf 7986896947) (lf 7986896947)) (lf 3441009))) (node (node (node (lf 7527046286980976582788) (lf 819744752848519196) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3825655861) (lf 8855256894083166552088) (lf 3825655861) (lf 3825655861)) (node (lf 14564384967) (lf 108860308766770) (lf 14564384967) (lf 14564384967)) (node (lf 138004481663163) (lf 882795691481792538) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10330573028833030774792) (lf 1116988376039227438) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228243487) (lf 7527046288075924013086) (lf 4228243487) (lf 4228243487)) (node (lf 9298154428528259072156) (lf 8560036922513145774088) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3522833) (lf 9224254832549881741348) (lf 3522833) (lf 3522833))) (node (node (lf 100617059377319) (lf 1117012565295038554) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614661) (lf 9371756731943835041836) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835670185) (lf 891789699415851020) (lf 136904835670185) (lf 136904835670185)) (node (lf 3424585) (lf 1108013059601662002) (lf 3424585) (lf 3424585))) (node (node (lf 104465417232550) (lf 9371756716550672252944) (lf 104465417232550) (lf 104465417232550)) (node (lf 100949364644900102929465358) (lf 9371873833230728282170) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664330421) (lf 1044913186258354190) (lf 139104664330421) (lf 139104664330421)) (lf 3506553)))) (node (node (node (node (lf 40134926082057) (lf 3506559) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686381) (lf 7379400274593406222360) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 1044909887320236040) (lf 7583965261) (lf 7583965261)) (node (lf 136905775440055) (lf 90163309215764) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 927828394321764490) (lf 954852741804097566) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9150418326558640242840) (lf 7822131141761518780444) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901657) (lf 9076428662987640897544) (lf 8120901657) (lf 8120901657)) (node (lf 2089087) (lf 134148203626522) (lf 2089087) (lf 2089087))) (node (node (lf 85837127663781805736280076) (lf 981884785264377910) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1056817) (lf 9297942731852075089960) (lf 1056817) (lf 1056817)) (node (lf 778333) (lf 1044909887723470856) (lf 778333) (lf 778333)) (node (lf 3227941) (lf 1044926379994791974) (lf 3227941) (lf 3227941))) (node (node (lf 92919941079177) (lf 8043465042451602014224) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769480) (lf 7379508373079091216430) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16174915757) (lf 882783596853805070) (lf 16174915757) (lf 16174915757)) (node (lf 3359063) (lf 1107996566927294538) (lf 3359063) (lf 3359063)))) (node (node (node (lf 900812294652502148) (lf 981874338628845584) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 64324987412517) (lf 6346436649659320827928) (lf 64324987412517) (lf 64324987412517)) (node (lf 14698602709) (lf 127550328414228) (lf 14698602709) (lf 14698602709)) (node (lf 136905775456441) (lf 108856349179924) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7674566190327676371080) (lf 963862690173468712) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1548349) (lf 8855220867485170778140) (lf 1548349) (lf 1548349)) (node (lf 12765696389844770185242) (lf 909801896485748744) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 1056889) (lf 127550731649050) (lf 1056889) (lf 1056889))) (node (node (lf 270367) (lf 927851485340483656) (lf 270367) (lf 270367)) (node (lf 117111747289221) (lf 7896107275837910876200) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445732885817342951584) (lf 76969169551372) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3309867) (lf 9076707902657212792870) (lf 3309867) (lf 3309867))) (node (node (lf 8560118009301034123400) (lf 6641584550441164013584) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 51132458688581) (lf 9298113871936450363438) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132323012656) (lf 747675606824828942) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3309923))) (node (node (node (lf 112709673787531) (lf 954852741401444376) (lf 112709673787531) (lf 112709673787531)) (node (lf 34638307680295) (lf 9371720692151699734552) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761367) (lf 747687706754334756) (lf 1761367) (lf 1761367)) (node (lf 69827243696219) (lf 1126008766681628692) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 46732801187861) (lf 1135001675037114412) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091061) (lf 9298113862040845713436) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 738665109035188232) (lf 6241755165) (lf 6241755165)) (node (lf 3293449) (lf 9224119724561060380708) (lf 3293449) (lf 3293449))) (node (node (lf 99517413531813) (lf 1117005968225271886) (lf 99517413531813) (lf 99517413531813)) (node (lf 126457663258823) (lf 9371900844932887904296) (lf 126457663258823) (lf 126457663258823)) (node (lf 66528037642281) (lf 747674507313201164) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506497) (lf 1044943972181000242) (lf 3506497) (lf 3506497))) (node (node (lf 12684992653) (lf 6641611572038928285712) (lf 12684992653) (lf 12684992653)) (node (lf 14027432077) (lf 9371864822732938641460) (lf 14027432077) (lf 14027432077)) (node (lf 68727329415221) (lf 1125977980355887118) (lf 68727329415221) (lf 68727329415221)) (lf 3539313))) (node (node (node (lf 43433863553039) (lf 927831143905607708) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825639465) (lf 7527172385566955733016) (lf 3825639465) (lf 3825639465)) (node (lf 1827031) (lf 891820487016497220) (lf 1827031) (lf 1827031)) (node (lf 1135045110511911098) (lf 1098968476816801818) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 14564139161) (lf 837768497676632116) (lf 14564139161) (lf 14564139161)) (node (lf 12819325103) (lf 7379517371482252951582) (lf 12819325103) (lf 12819325103)) (node (lf 6376054863) (lf 891787497708077064) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 9076689887159191650340) (lf 3424537) (lf 3424537))) (node (node (lf 1035927981128999074) (lf 1135043456478969976) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107132035271) (lf 9371765739143089799212) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129196200) (lf 9076842996352382992396) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3162443) (lf 137447141654578) (lf 3162443) (lf 3162443))) (node (node (lf 1450033) (lf 9371765723749927010320) (lf 1450033) (lf 1450033)) (node (lf 114912858267791) (lf 8855392028460266979400) (lf 114912858267791) (lf 114912858267791)) (node (lf 136355885252788) (lf 1125977980356378638) (lf 136355885252788) (lf 136355885252788)) (lf 3244411))))))
set_option maxRecDepth 524288 in
private def p31288 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f34400510783061ca2882cfc7203d440e1ab91018ede1cea015c02b01dd40460ae871b8a86404438d50ff8ee605d2879d0f30ee11fa63f487caa1fb16142ea86a10ffd43ee7de8766a1f3418419c50f789763fca7e6c58b09760eb23ffc66b1f9a1ffa87ac5850d4243ce3f487cb0b75201639e83568e831d04335875510091ef63de8542a1e3163415985d51fa143be7ff81728f931ff43e450eda02605d23e0c7c10a851ee63dc8542a1d70dac19a50e982e217547ff4fd38a863f4c1a950e78282036c14280f8a1cb006c105804d2145438e360820f0ac2170a870c21d0181437e2c385b907521f3e7f587cea1bb143c35c439d88760894061439b873614f41ce50db8012049286cc43109ca14fa2e0c6c10b81435e21c80c0a1ab081c2df50d38bee13b434e412b829204aa868c2d10d1542be26986bd09fa04fc163865d02260bb4857868aa19f147418786b90d6e43362a69034a10b003484250cb8946144c215853ea1930ccc20e83c6a12714c484981328f4b044c32e82271d450dce24a833306e51c660a082c5021a047225fc12f097e1e9438c50c7828a013c26f8120a18b0504167804d0241430e35e84d90bd21a32860c23f048a38fa379c5310de603d2397c72f02e51fd63fa83368def1bdc3b1877ca17f036c26d908ca17b1f7437ac7b30de942ee108842701511c0e3d9870301ef050c07b50b98a9a152a859c4e1213242cc34650b7801a0df41a250b589c20b44346811d21672044387c7b30e1d42c62a783a0a15f204c09886d98db21c62856d0230b8542ae15981c68e13050438450a9892e050414480db0e1303e4384811c8ecb1d9419c50a78506050424f80d901e942360a1908c8eb70c8407b875b0dff1fcc37f50a58eb60c82824d0490641428e0a180f9015a421e37f87f30de11b5e0a187f70dae421a3cdc6d70f351d4636c87508e9b205c3a650a18fee427e3d98702a13b081c2e1509b808e001a84cc2d1024141ce2f29072a12f15142bc50958a6204c4849c7110f511bce37f87f30f591b5636a86f28f4b1b643d250918fa61c4640b8710a0cb41943cb508f811a001a846c0f90e1204823f3c7fd0fcd422e0228006a11341a419b4169829e05a2843c70301e942161c88344a10741a40ad503b8db21bda3a3cfd30a851bf60a0903a8497092c3a386fc9feb150c7fa83a8a1030cd43fad06902b11c26384880b0df91f6636a87d88ef31fd43ed8778a0ff003c00347378db21cda83ec33b08b941ee1aa9079866e41de7f0876ca0eb084421385c2a0e70b34346507185a2138431b868d20df1fbc404c80b101141b67e381c6a0d7406c0b950698e461da63d38768a0cf155c2a550658fe62032382c6d90e09057e0af81b8805f00bc0035063866a41862a1876520231fec3db4ff187823fc236dc7fb0db51cbe397901106a9417e2418362a0bb09140ae505b8d86146429f5059860204ea82bc5730ca1070682581c0a0ab086c0af81b6a0931b4c3ad4b17962e0482228c53120921142829c5310d4e20543d4505182920b5c17e832e9f6f0cb41928fb6a09b01fc03e8a2c966f10ac286904d166e14fc1d7904f89520d22826c4e309ca0d22533ca3500f6299a3acc75906413f162a18fc503892cde2158b370a7d07060db81c10aa20602825c14f02a206da59bc37908111fc636c87b48da71b4c3f84b178a621c2440587aa8e872cdc17c8b16823740cc08d412990161d0a035c14909e601ac09450498f561e5640587948f631b5c3d88530a08f09dc307832120521d5c40ac81710291d1e4058746a08b092c190874710161d62821c4af0c9d41062c885a8947728f42f28a3aa07f16442d3503d84360b6c0af81e0a0770484125870b0e931fcc3a4503985b6094a81bc5510a9540d62c8854aa0671c3c19086d70ebd40c617e82b68dcf1b9c3fe878090071e9c40147298a861ca40b846e9810e1ba43b8502f9f7a1e02813c2d1204d40b6043872b0dd31fa437446ab8d761404355502b8a9e3c1a814c6bb0d55409e35e84e1064204843ac902590161c22811c3210fb21f6c3ae479f902e1e7a810c7d30f1b205c3c64773a0160d4a39ec7a70ee51b36366873ca03f07a40e4501d82e2056c80dcff90e4d30ee0218c3a8da31b443a04fed8b1e0eb47f681c8a0333f941a9501782ea4056368872ea0271cbc1ab90118da21dd2807c7fd0dcd403624180f0a0171dcc3d3872c9fe73fcc2a147838fd21e0a392c6d10e49402615b867aa00f00441e98348a00b0574801cff90e713ee62c48fb8a00307ac0e24fff8a861ca639487fd0f713ff60c5815a9ff707bc0ba4c4b86d60d4a61dc011000d30de61b8c4b018e30ea7fcc7fb0e353fde36783aa9feb3f0c3c14ff38f7e3f5e7f583ac8f771eec7eb4ff187563fbe3bf83349fdb1cfc7f5c7a70f091b3e3c285430d9e1efa7f4c1eb1f823eea7f3c3ef075a0d5c7f2c76f0f013f8e1d583390eff1dfc7f0c7fb0ec93f7e0c181709fbb096c0ba46cb8e761b2c39481709fb7045c02c4fd98086001a7ebc5cf0a853f562a183571fa71ee43b7c7fd0edd1cf639e81c69fa3150c7e281c89f9f1fa439e4fcd8d9a3f2e3dd85429f93120c2234fb99f723f1e2a18fc58e7a3f0e3f487ba9f8305d47dfc73b1f7b1ff43944fbb83d616240e44fb983d6072261bc0c9019630da7dbc15103e9) (ReplayFast.packedGroup 6 0x23242d988aea3d723ec2d888f4a3d307ac0b850b5a16a071a8f3c04320ff053c83f51e590121d7a8f1cfc3217a41528f0d061066d3f5e7eb873ea3bf174431886a123bb18443f587bc8b5b16b42a151db8f721ed42b3501987de161c80c83a8a3b3054461d4fc583d63f128e9cfcb0566474a8ebc7d9103947560cf817ca3a73f3c0e451d18b22415a8e7c593008a0f641da4fd583a23f52885c36b22160d4a8e6c7890ddd472e2c983b4a3930a4432751c7828a1eac3d486d50dfe02ac18b80f8a38b12b42538442a387138c26551c180260d128dfc30b027546f601b8299020146ee1b2857ca3730c148dbc28f04e543260f190c8a36b0fbc1d451b390121d62839c44920e5441e0f49106a36301fc05551af818e364a8d6c0c71cb546ae1308172a3530c0415b51a7819633528d2c0cb1d51468e22f91a18892110a8cfc0c91c29467675f80cb1ee5466e2248440a23f072c88f5199856e1a028cbd1931e314656195832d04a9464e0658e86a3230b4c15b518f9b4a032c6eb518d85b6084c197502187f240842e04fdf838a072c7ef8166a20f441c0b381cb1f89462e7e585430f061cf438f51838aa2460a8c4cd9f06da32828c3c3f1075146161b68cd2a30706840be5181852606fa8bfc24d02d145268a48786a2fb12d47e447d18da21f428bdc4b5088e117c89d513f872244fa03bc48320be0d84215807687070024060407786c2111c1c1915e80e701dc0008072a2f31114221846f22bd45de33f867b0612434a8bac009007d45ce148864ca0e712d4222471f87e241ca366c6cd0e3d41ce8398352a2e311fc223516f81c6111a8b6cfcb0a861e0c3b483ab22d312d48b4516b88be0d528b4c44508920ce28b3c45b068d12fe27e84bea2cb0d5c888c45f2221458e06c80f8a2c315f42bc829b0c99457e26184c70a7d45762518442a2b700441a2515988ae11128abcff92285455622d8442835315440d4826902fd454e39e8354a2a306940be514f8dd61cfa8a6c2c10ec11b96372876aa297085c0fb51498da207128a3c37706bd45162a7837b06bd450e0c48158a28307b40e2513f801a0d1a89ec429068944ce2a79132a2770fbc1ab434f87de0d3a89cc717064144de25a83aca26b07a40ba513386f60d823a3c74706a944c6252864ca25f08fc0ae477f8efe0ea2896c27322570a3c07551299f9607a47e781c4a24f0624394512586d60d52891c1e9038944861b78354a23f060c0b350e784b6060c0bf50e586e23342871c6310bd943863f788090d11437611b85fea1ab0db41aa50d198c61d82867c19302b1432612d8180a17f060c0be50b5a00605627f7cfef075142ce3688159038a060c0f1817ca15318c43dc87e70c2542760098348a133004c0b55073875241c61b283bb0689415e0a7854aa09b0fc41ab50478fb21eaa813c2f5208d12fe09f84be962f050458b411b8282046a533c42521c9205e0a090b28dfb0b2c37e480b8d7a41c23fec499217d1fee26d90a88d871b0c86747f3828242d23f1d04d14cd1f860a090268fb7126487347cd8d8243521b9c41d06e51f1626b90c88f871af486847b38d7e41ca3d3c6c121391dee0a090988d8f1b1c82b46378d7e18da31ac6bf0c69047e0a0811e823b050408e412182820482353c6bb0d4d1aa635d86a88d4b1aec35246338d7e18ca343c6bd0d0d02b60a280ac8153051405445c38d82170a07cc14301f103d60a180f48d131af4344468d8d7a1a32342c6bd0d091a2e35e868a8b7f1b042df47558f661dea38bc7b30e2d1d163aa87448dcb1d5437246e18eaa1b82371c7a70dc51b7e3d386de8f231f6c3c8478b8fb61e2a066c7f301991e863f987a08f2f1fcc3cb47778fe61dda3c4c80b0f111d4e40587528f47205c3d147bf8f9a1f8a3dac7fd0f891b763fe86dc8f5f1fec3f047ad8ff61f0a2a1c7bf0a8514c63da85308f571ebc29847a98f5a14c23afc7ab0a611d763d4853086431d7c19046f98eba0c82066c6f90199436e35085850b7504be09f812e826304fc09840ab828a02aa099c13f0265435e21190e28293052486d50d38d864372362c6c521a5410e3639042a187053487050bb829a435a83ac013068d416616690c2a0ab051485d471989aa1c627e1c6c120e91fc60a390588d930a4c82a40c5829a031205fc14d017d030e0a680c2824f052409340c1829a0302092c1490249048e0a481228b9b1b242e647cb8b1e0eaa080c14b020105ee0a8817a82fb05440be46518d8e19420bfc15102fd06060a881808d731b0c35c464f8d8e193a326c6c70c99192e363864a8c931b1c3244167829e059a0b1c14f02c505960a7816482d7053c0b5413b828e04ea35bc6c30d6d1ad636186b48d671b0c359469d8d8a1a721cec14d073901ae170806a8e671fcc3994761864214c43f887608eaf1d5c190476386421d8c3b04411808602bc038440b8a863f0c3e541fd882214dc20541f983f20c9c0fe511d88920cda88dc587075144661a991178ede1c727eac71b02b11ede3db85428d9f1b3c1d684b51faa111a88ac5871fe5200e006839e8f0b12d47f9466b8cd6200c3c24fd588be3f52889c6cf075a444625a8446a0ef41dc1aa4fe59fca0eb23b2c7fb0ec9443e1b5910da0f20d4a885d0770669055e11f8156a05b40b40ba46eb8f4e1baa884c18d02e51fae3e687ea9003)) (q (ReplayFast.packedGroup 6 0x205e1688816a663084499c5325840e4c9295fc28d257d4b361e892cc8fe71af43f9531d8be64cc2986c49f26394c0e213930ca603153498152e78a9a4c02964c4e1259106f62c992e6837706f419681baa55b127c95652d1808a4b4292ac59524a90ea62c783a88f8713843e1477b89c21dea363c29b0d8d051e0238146a68b155c1b152c18a9e4b0296bc30f25ad4d0e2ab8360a52f052c94b523b853a48ea927c4a5249d4a2e181928aa37b12c48de525386d6494c2b3534186e20cda99fc42f0181419e0a89066a67b056c11f823d1b294cee1fa81ef21d94ce621380a9217a4c3230ac5d50c294cde3f4872aa66b15541388180a667126c2ae8634a6630b7c14b932f8d3a14e4328532d89ce1a72995c21303e94ca600781dd02cd4c9e16082770df14c962da85c0a6470854182817703e94c86196832b04a14c7e28786b6a63b0a2431a475b893e0a243ad531b82ee07da98cc4e10d1942b610884272159411e21390471f854c5e15682611229184e3188612a62b07448084fc58b123f1290ac585242908b67de822d02e94c4e2428446a6231204223530f8c0e43b23e8c7d10b754c3610885be8b2f165c2a546158d421852985c593008a0f641db4c35819230d2984c45b08894c1e38680aca60b06c40b352cb850a4b2a981c6390af14c0631c857aa5ff0a043fe52fd87e607b48a452fb90121a2a915c509245543868708636a5f3186435c52cb8032083496580f8a5ef012c05642658eae1d3413247a98f521e8423452f58daa1be2979d13902654bc62749250a5df07440ac4a9b8282051409f89a700662a6a3a3c36b0e8d31ce14a8c1f895a040260dcc73183e062c60d4c738312064c63952ed83da16242dc52eb89d204aa8bac0c122ea030a974c21d01894b9e1e883b68dcf0fcc0f786e6a5cb0d842158362a467150491952e385b60942970c2e30426078283cd07906a14b7e1db842907714b762c8868f0cfd0d0e0068342a5b710b42e652d986fa0d8296bc51d0d694b562c48542a5a717e414b8600a5a30f4c1d950b18a6a14dc1b190b106b949662149179088e496422252cf866a0e9c1a94fd980123f62966d1cb029b14341db4147829a051c200809ea037406c0ac520ba4160472965c6ff21494b261688688a58f1214139528f885e4a3a962c293051605fa3e3c3710c620cdc3e38566a587003c0ee816aa5830e1c1af52bf851605a295ec03f0072128c21c832e98970fd462551b58b0e46d295dc211084e170295cc30b0a3a1ae295bc289093e4ad607b9087a10e02aa959c07b05ee04ca958c42109ae1ea2957c3bd077e1ea2956c2890c65425e180813b08fe144422345f78bee17d484b85a2a55712a42508360a55314cc29d840c83af076c0eb82bca54f0c2428a92a58c4a1ae2362c2df0d894a8e2c990568f8f1da43e352a1808e10041da529f90121cc294ed2810b9a10ec01e529b8aaa152a94cc26d03014a5e0cf800b0aa2460c0b49201252b05fc182828b186d4836005920d052a05a2906c03921764832948d291252a0fcc1fa8f5ca52b3dac1f88f60a5270c3c28e813aa52337646e983ef1ba94a3e10b809301814a3610c85a4a517143c33a86b4a4d3142c93452898a2e46fa3bfc3c10efe0ce2943c4f302554a161b88334a507029c0105281886e173293fc2df24b549f6005819f24ed49ee7af836d1ea549e6275832ea4ef059c16d8168a4eb18a431684a50ca149ce28c86b68d3f1a7c3405271853203a292ed25d0acd49be2868513088d49b62648446a4d706ac0be52698946432a933c3f30759499627283e6a4c70fcc373c3ad0dce021a930c21b05aa0af292fc44b066d052e0a6814b0016067c01c5157a2ae1c9a92ec73d0f8d496e2a285a90b4a10cc2e652598942495e289832e8dbb1dbc36e8fbd06aa008c0b9845f01e6096c077525589920eda929cfbd0ede0d543048172a4a30b84093524f8c4245ca926c4a50c9d492e2428442a4930ba413b8758a48f0a0c2f28632a48b145418486250d69472e1e891caa48712cc14e8100a483128c25880eea47f0024095523d8202421422e848509c6111a91dc4b30ca148e62a3857aa31b1324222515b87c6456a8bcc4e509d6111261bcc37231901de61b8076a2bf30dc8bc50d9986e457a865cc3721b1414661b90ca966f30dc59b453f986e4142197cc370a7d0af661b832e85770abc1598e0a84b30aec19182bc84af09641948256a44f002407e9226a20344041a95237877648d61f483b48817102c2dd52338d9a0572918c1cb20d948be8eb85c0a107420c19b522d88020ee2829c50905f6414a915c2fb0d5148a628482fb0ec1489e057803aa1cf047c82a870d8daa1c32309c7b50fce159c8738612a44b06340b852238026059a910c2b30391487e1578fd0a43b17542a1521b89760acc7f644118012104290ccfeb0e451bde37b8374a42f1c6c0ad4ff587823fd290ad0db0baa102a909cfff1ff5484600d90a2a41f1fb440a86a6a41b002c0cf803ea403002c900520b8e0e1c4409752098f5e1eda903c2af039148160c58170a40706e401e5201833e059a8ffc24502b547f63b88352a3f7074482e51f98b9e150a8a4c58f229147de0c58159203605c28a4d14907513f4e1b58fd2a3eb16142a151f38b1207128f8c73d06a51d063a081c8a3df07bc0b851ed9186) (ReplayFast.packedGroup 6 0x521e16e8250a9070b8415e821b2905521616b9030a907087401c4a3b85c20184091476d828604fc51d8a2e8e9711642224567828605040a2813f142a00944d3424983160dac8858353221a1db43ba84d71ff21eb480a815b0ace05cc164827d092e179c11480d704921d2c3cd844e8f9b1f640f587cca70b0a2c9c2501d831240720d9c0bd03660e4c0205481802605a2a3fcf4b1d1a12ec79d5463a6ce518aa3ec4e5075e132aa3dc4e5099551e606d8a66a8ef1f2486d5475852a03a2a39c5e5101551b6160946ca8e310ec2e647518ea22082a37c4ef024d51b613f8756a8d708940605469860a086415e54678c0217e425782970c9d51962d385a324b30b8c276869c876f151492c83b6a8c7128492b546189c61284285832ea8bf17e416f8250a8a7514c1a3545d894a18eca2c43ab87820eaaa2dc4370b45516632384b301de03aca2bc30704e54eb62fd862b05ba4eb2a2ac5150d01514e1a4926908895146286832ea4f32404482834d121145861a38345094249e2390c54722c117ae39085eaa89f053c12b544d82a2001aa25c2af19b5405e0f59017271150162a98f0aa04f14048135047828a411a856c6c12159414e35d9052a537054494d53fd874650129f0d3fd27c149562ca9254a41b0cb490648178d7a205a855c58d215548862c69220a64b106499252cd8b264b321c3c54f070d512600480af0079051e0238146a88f0a54129544585aa0adaa21c68f0cf1510687d9340a5070dc40c99282828f051c2a38006a87f15440a893eea87b15440d5817ea87706c4a1cc00b02d1051e0238401028d50de0a8909aa86b10041b145b98b7246ea820c68f208150ce1309134a44f0dac7bb4395872a489a98ac589262950c634785a4a3771dbc7de8353237605c2a17c1cb0b5150b612580f8a85718bc2bf54298d761af4334542790121a32a12c593217106862a881a0a84718e42fc542183624ca2a0fc68f0b455016a02858b1d9150762c3858b1efd506e0c587f4a8330eec2d454178a2a1acaa0acfbb1a15504e34792dd0cf6496c19390d2a8231a843a051bb830646eaa07c28d04e5503618786b8a81700fc01d8221037118562c286148b7316f42dc54098396169a9fcc68f27f24b72a03c68f0c013fee1308ffaa80b161c2c28ebca80707b40e453ab846e4eac2ff540183064ca29ffc58520514f263cf846ca093412431951d58a2a1ada0a3c35f028e0d8a86ed3c90c4d1fae31790dc8c2b1ef43f586148297052c8ea5349a05204cc36cc6d91041051e0a3840126924a827efc1eb1fbd4b1631c8626a3ab49f48ea819f240205fc0b48213060a4b1415e53fd8bae17647d952958baa3de28c1c2af1d2506868c181a102d24a540b353fb9bbe17446ed53f98cf24fde18186b8849f093c0b553f58c0217e49f9c29724994fc61b2835ca7df16542a553ed9c9617547244e718bae176473853eb9dda175477753e99bba17546ef53e79e4e175479253e59d424f8e2ea8ea2a7c33df42ea8f7e9dfb090477e53df848a438a9eec30d24e54f6e16b81228ef31de41ba43e587be0f929ecc5870f814f5e0c993aea7ab10141ff832ea7a7161c1f98ff2a7a3161c2a153cf822e1b9419c53cd815e01ba80dc18b03d6406a9e5c30503e94f26315830924e54f1e1488650a78b02b481d85309fcb0fc47f2904c8f1b117c82643f78f1a0fda9e1c6830bdd1b9637280588e4f1c9c7fc93aea037406c90253c189e604929d8d3b10f6d4efe01c90bb007d4da63d79368a77b1c1440953bb847a35129dcc197276f1cdc3ef53b58dd20d4a9d9c44927354ec67f090eaa75f08f40ad53ad8516094291ac3bb246a0d4a9d5c62f0acd4ea675782ad1eb54e9e16287fca74b0dac6724f178bae176478b53a39dce063476853a1831647fa9aac19326a94e7e1b68352a1030dc40c9908086870e3c1a1539d86da497a9cdc36d22194cde2dc933724094e66036807109e6049a1f2c3e5065d4e5e28691c2a72b4cc42b25393808a0f5c19783fb07694e4610f822500e1420e1b8819321054e3e250845ca71b1b7c391538b85a6094a914c13f24514e262c487c0a70f00644f7538585fa0af21ebc3cd07ad4e0e16b8126a17f1c940f190bf02b54e0625d8ff6a4af0ee496f9256a6ff032c6d1537d8a6614d422e537b8a7614f422e4da39b46369c1f78da0a6f336340648dd2a6eb110c9ba84469b1f03246c7537784e205fa9adc217018536569ad8d95047a376a99ec15b267a4d6c6ed537589c611729b9c30d0d6d077e0ef81d905794dc6253803ea6df07ac902536d8b1216346ff4fbb85663eea9b5c47706c14da631785eca6cf138c27583b6a6cb032c6e95363895619229b0c58f07594d7e2398442a6bb0db483d535b847e09146c452558992495492cd25907714d662558442870f0e1c1b05357819636629aac15b0bce159a9a9c18b047e056a6c8c0c91b214d4687d83368e431efc390534f86d647829a6c2af038d45ae8b58442a697032c6cd43d787ae0cba9a4d26907714d1e264930aa673163c88346138b9e184a914c6bb2451409e35d9026a08f1b04823475b82861d6a856c14521594b2e0a292ca8dcf161c373523d895a48f2829c13f20a51d062c6874080ef153c03b532785d24c9a906c19f24194ac60a292b0a4930b0492450e38b9e438a533c49d14cd))) (q (q (ReplayFast.packedGroup 6 0x4f62b0813f028214bc296831d0b621704091c7dd0eaa0dd4044c34d011102e6297831d0626149c2d885c123ae1aa2014c02701c2009c0128141028a04fc4d38a9b006202ec05c8a950052156c2b085cd154500a60a08025027e009c0a289a7006202e454d80290012005c091816d27962a640f481eb1865048e0a0813f152a21b4297852d063a0c640cb87350eaa0dd41a5908b03f900a60148141027e009401380e101130394550405b8ab6158c5528621249900a622f8029004e00940a0813f00ba2a6c02d8a9c80bb03840134029804e00941ae836501c22a6a013c025011205040a1813f142a039c5128027060e21240a28985000e00a450c821d00ba058a014c143028200940448145130a00a421c812301820cac10b8a1b038640c450e41238282050c0a28025130a212409f8a150112039c5128027000e0c1c02f804502762884288851b144e288c1d28c53019631e2014c14302820094424813f142a02240738a25004e001c0a28985143e00fc11093231436070c50e87f10a6e144428d80c1144e288c1ae805f008a0d3451083a5190d009e0a08143028a2614297852d063a0c6400b8009004e00a4a358a17143e28a42b0812314321e8c86b81d10fbe308439b819702da07a40fc8a1a824751ac5148561043a4cfc51190d7069a1f743aa8374811305040a18025109205144c2813f142a02440448a2301ce001c5128029143e0d7402dc34d18790096012830700b6048c16e813d05160af40a480b3027614cc095414982920e0c01282dd02860514a428307027a0a2c15e8a2b290626ea0a4c2dd0516002c128412387060094294831d06320c540a18145002e26dc091816d02a228b416b82e5029205dc25e898f1316264c4dd8989134602540aa9491032a267c398865d25f512f60a48a2d05ae009407384f282ef052451682d7024626dc1c18025028605140bb89bb0112009c4da4149945a0b9416b832b136e048c0a8816d0706016c0128307028605140a493231376058e0608537027505261c1805b0a520c7418c83150286051400b93bf000252443b6898f1316264c4cf89891346055432e84bc8247016c0918a2f136e0e0c0128143028a0b5c07384f3104626ec04a9491000e058c0a444f3936e0e0c02d80250286023c0488089136a000c006800b004e052401484ef09e60d744259491076626ca425c143109626e45304a2f936e0e0c02d8143028a28b419582d705ca4f2c3b689ba945b016c0914a2b842a00e24dac53f136a001a4dcc1431372070c5328a63066629a24ddc98d1316070c4c949b780b626da4d0c5450b450e0e070802480c7065c39b87f880b7009407080090286051402d80af0086208c003405b801200940a1806300ca016c05c94850a7e0e0ca26884f279626824dac84f1343070c428453f90ae001a031c009004a0c1c0a1813d028a523401c882313160a34991898d0386264c29f813b000e088c288851b00c601144d0899f1332265c2da83a5191126ce0a18a5d14ae296c52a8a53074a0d34643484b8286070c53c8a4114de29f453d8155069a319a3d1c31d0632158486b93b703311db6060946b086a16aa2fec21d03c112f60ca929f0d15058e277844080c3070c4484025828a04fc0308163097a17f40128009015e02744d981e304260b844dd402582c612f42fe8145027e048c17089b3111e009400345fd897a050c0a2813f130e28ac03289b6897b01840e584bd05ba049c09184f3082112f60b18061097a002405785fc897b12f409245fd828a04fc4138006897b13bca44816300c2050c0a2813f130e28bc05993db1462070c5168305251e17f43b684ef09e628dc25e8a328edb058c09f81431096523a25ec13f02860b9451e884b20b2201c3d1948f027e050c1728a3d146a14a429384e914720e9432e84bc8bfb04fc0a18a35028a261c09e949325d604ac15e8a33076628e427784f505220e942fe876d1915058e0308143028a04fc0218163136a261c0458a2d03864f6c51849b99856074463149b580c2010c4da416380c2010c0a2813f02c626cc4dbc2e10245058e51d8061011a02cc0218143027e28ac14780330a7e4f0409f8af315ea2be40a18a2b00c2011c021800115ee058c15680e515f60d741a68c7482c7309462983c1068a3132030d49902c6009403089b900b602e44db828f0a7e04fc62281c32733225c0034c45827e223c00349b782c626e4a4c802500b602e44db89bb851e04f409f82bd060a26ea4dbd49902c600944dc80b900b604fc19189b71377224400349b982460494195853b0181058ea4c8163136b0494277948882c7051409f81631376018c279800900c226cc9cc938306460cac4dc81c3136a26dea2681f482c7051409f8163290a26e20b1c0610012526409f81451366070c4da932313620a3ca4a82dd136e058c6225495877604f4a34812709ea16aa030c145027e0b84a4a8827024600240308006a933050c0a2813f130e5264a4ac2e100ca525429d812aa933051409f8143130e28aca428a31038628b41828c61842e07ea622c155188a0ab4630549785ae0adaa4ac0652185524e0339286870702bc05c8382a92313a4a47c149000d523601c828d29050e0e183813b0a6e0e0c003506fa0de18daa45c4f5025551ae21d946a987b30f40638c4ea913039409284e90881) (ReplayFast.packedGroup 6 0x21d4444888102aa08ec82c887110261d8c17381e7054e21cc43c932b04260b540f083e527991f6e62686010312061c0c28c431c8e3104266814f227a24444b481550476237c8a0811d0e161c3c37f83210fb60b9c12f81e7054e21a449288f912720a3c10982d503be07828a0c2ad12720b5415b903105fe24940b788f8a27b032c3f950cb829e231c43790cb102e0ab402581d1116a22b416a82b7064e078227bcc4d228213dc122891110ea4584063913ca2c3176c6268539120e178c06d890f10a60a74925864ca27b313448881510a92138c485915f22c113de8a0815109ee44f427584e3232208f47425191989a13340a88549122221d448582d10d1a2044387811f009607444668c8905aa458633f88ff0cba3a4a89ecc4d02a2180474744f7a282313429c853302a244f411e82ad10ea23fc08b825922be18046b083e5098613da8afc2590a9213ac271867906060adc16a85a8a27b31340a8913d1e4545060a89141019638ba897c1510a9245e42d48e2f21b3072c62682ad047e44bc47f804b21b1452611f88fea2830544704512f989a133411f891110ea0b44090870f10221f0c157858d038e1ce47fc912ea27b116430050d985aa3222865c8c70fe621ba7ebc14f03a23a0a626d1791fae31342a485a8a11f423c6ba82ad1ab1423e15982af1a95416e0a79486a0a301ec4395013821a3b341578e9e9faf053c34b82569f8f2204199887c9a4300dc8254c8b809a013c46a4c4da89e1a5c16d8c4d029e17e414b8250991315240a785a3043e0782626c4e31899321e001800510c621a4168868d10221c3c08f810d18c30adc29f477b92ee25fc3bd870f10221f0c329865d057224da629c6530cba0ae443c4c4d829e1d2c12b4c47829e4c82622c3012321306e67b8d2304c2340a012c55b02a2053c0128c1b18ba063460b4c3d850e157c31a4c39842202aa61bc50d216130d62ab934525ca30ce286832e98571434271845314fa0cbc51b913c944b03ac07884ad144930962a7905f090601dc57b47418b0a484a0d3c5d50d420acc0f587408347068c0d382bc89eb13d4172812698432cdc66f8ce9048232d259bcb371a0e091465c4b37847e08f46624b059a42339411f8d0295f710a41c4834495f3144c1a2842915412bde2219397088d2bd622d83f895e7246400343f987f2110a553d01302e12a960c687c687f30fe4a294aa187f24582044c3f901112a761fc946895370fe4a314a9987f2495a1dbc3f9076d2a5e1fc9460952b0fe49c243e587f20f920d0c3f9034129f61fc93d494f70fe492a43d787f20f5a53cc3f92725077e1fc81de83af0fe40eb4a6f87f24af2534c3f924d129861fc926094bb0fe461b407787f201da52bc3f922bd29061fc90d894770fe48654a3987f2414251bc3f9166d28d61fc905a865f0fe419742bd87f20af2519c3c9146600041da4a3386ee0f241a24a318d760bd48524a2f80d24ba2516c01302ce52048e083470b3e15f42c0854d095617d414b864c94571fa47e783f503da162497681c50b7a50223bfc5410efd289e0758a25851e0402511c30501450d6e1fc800d06fa120c1ae836106b60d1c7e491790852114ca284a218b224a6a1adc35b068928761e891cb00020d1250dc00d213528661e885930b45285e7f591b4942b002c98249bb83964102366c1d10d9a4bba4dcc6570bdd1f2e1e087ca936f40148914055820601524d9c7870751269e06c8a80934707bc90a499f8312056a4c9c1d12465261603d807f160917062e0901e90972ad450c80dd15711f5e7e390aa8f470f441a2433f867e11123c7c151206d19de33b854a8efb116c925476d8aaa47423aac5d528211cd60f692148e63163c0e246f7a24617067df91348acf16248a0452f9fae0712296c1b70af914a60f491f689e7007c4cd44bd83d205c21fcc3f9019630d21fccc39018e311a1c1c1eb07de45221bac36b20f50c761e08fe28633011c05243158b2245da189c397073e00341a44177844203120b1c551030105266e28dc907de370a091c2b3055e39d2059c13b0646049a044c4a109da0cba02ec3250646094202dc30701dd00a69ff86a6804f126c00e85630dee02aa012c02701c200a40128141028a04fc4d3856710da016c045800680b70504012813f004e05144d38031152a00a405a80b310da2a6c2b3852f0a5a0c7418c8527002e2a640918aa300b61e3c0a48163011201720b1c86d00f20dd43be8737032e07ac1fc805c827b0d341fc405b827e05040128017004e00a42b38a9b028a269c0188a950a5e14b418c86d30eee058c54e805b027a2a9c301861b154a158c31a4163828204fc4368145211e269a0a4c55b0b99016e3bb86d3004a050409f8a99004e05144d38031152a00a454d8079051e14bc29683190626149c00b85b7027a180c814881d0f220fe41a68aa100b6188431a8aa4827b02241ba855b0ac62a9425991c88247050409f8a9910da05144d3852f0a5a0c7418c8561027a065c0f585c1000e02340918a9c827b158443687330fae4c9402ed08f153900a601380250a5e0c740a08145027e005c014805d134e2a6c018946b152a2a8c2b0813d153a4cfc947821d15322a5c0a487330fae170a0a4c31d0632065c0cc81e903a2308209ec561028a04fc0a089a70a5e14b409e8aa70612048c9928c611531)) (q (ReplayFast.packedGroup 6 0x1b1c2ba890f120207dc2f1833311c63cb40f58f8c8bbb126414485e3101514ae62689070c02244429c85330a92012c1f285a3092e1b1c29544f1989a047c483841f03ce180448880d50a7215242d288cd09e21b1c0e8852b90a6243c06d85e3102d0aae0a7821b055513c6626811f01aa46f4480853905320404018882f084a005c483841f03ce180448882d1099a15242d288cd0d8e07440e6890f015a178ca1386ee8973053c155c2d503c1047e0f3811f0555125e14c8003000a01d4037821b0062412a155c5490555047e20f81e701aa31340018151000a053c111811f092e0a64690904b0372252c018855b0ae621144bf85fb093612e411e824501be25a4275895500de013c6b844b98506211416584cd097218dc3f79025218e43144aa859f11bd12e64228003000a08fc2f3896909d62554037804f1a7d125e20f81e7023e035411182cb099a05440a788690502036424b904b0372005c2ad857312fe127c38480f9211a427c0e887f711be18d431b859f21b2173c63d912e892f107c08f81e710d203641408c4d01aa0544146829b124a25fc2fd849f092e391c71b8261214e4284319449781b205442a4823f0bce1774717896909d616a40e58c7a823f0354111841f03ce31340a88549029e047c2ad81b9064a0ca414d82990bf612e427885e50bd2259c27584e30b52125c3bd44f1829e205c3f98e470096074415681e1056e234225cc4cd0a92091406c80df10be13ac27185a9190e125e0258c88823f035411181e7189a05440a7811f03720a6c2fd817782ee08f41228f7482ef39a411f8e42823f1af406a8223083e0b2c0f38c4d099a15cc2ba85fb092e2524278852b101a203c40886ff0f161c3c08f895309d6259c2cf80df11ba0744090411f8e1e0b2c0a0853b099a10743d88177078a047c3e284b912ce138c4bb41778096013c4218177002e00c4433828122c514ae82c87c312ce194c27185df12ed13c620f82cb01aa060c29d84cd0a56123c24a849d12e2259c4338a9709d60a644bb89532096005c018884309e21f0c32985df8cba096449b44f1809e203c40886d50f161c3c05683c5023e082c2c7810d2169125e16584cd000600143d985e509ee204424d849f092e1c3c42c8941053213ac825893d006201bc41a804f218e08f46b8441f81aa31342668875083e13c444485df0ab615cc2ba888710f6126c27b45df81aa107c278871909c62214626887511120b342ef8223099a05440a781b903760c9413a829b0532005c629888710921a2c24f880d0fc31bfc07b47199112088c62688750a7213340a8814f0c0222043639059110e203414184970dfe13dc2ad81b903760a6400b88490d37037407c44f1883e000c00284f10b3a01d4438869303a2096484788788bbf088c6268875099a05440a783290372156c2b98575110e21ec24d84f70d36222227bc2830f661794837441f8a92079c155d1790b4503560f380d48553107c2e141e789da042e273844481ab042c8af80d4830f152408dc2d504b219e418182b68217035427184f7189a152433f810b1162231c43788b51182043432e8ea3047a08fc865410b8a9213ac2d48187030a138c62684cd0236042c488887511fe0b442ef82a70551042e08d84eb09c606140c382ab127221e4499892b059a079c11f8e0b021621e20f3c1410d7a14ec2668003000a1a3440b87f31026012c02781070ec620cc9cc81e72186023c47342ab89c6152433f84cd05820aa415682af1c350aa62a4867f05520aac35e85df110a19743458c7d2365177e35e81410eb2202481287c305660472155c88912f205040868719189240ca08dc4eb09c606140c3811b0a9219fc62682ab1222222449c8979048a116480942ab830e06142718c4d099a1af42ef814105a20aac47f890b021a19743e18ea310260a9c3b142ab8d7a061c0c2823d048a1a34409876303ce0aa462088e685530aa41558ea28bbf138c626887510f2221411e82450cba11647c1411b8a9219fc62684cd05ce0c8c644804b0236177c35e87e110ea21e444282cd047a091432e8c7d23661a323f0c6bd189a13340a082d10eb22024812868d0f86047c3edc245056623fa2efcc4d099a2444444893912f20b2c11e8141021a3124819811e8237152433f8c4d0bbe2444444893912f20b2c086811b18b60abc62445df989a133435e87e110ea21e444282cd0cba1a2c409876318fa0ab462c40d589ee31343ed80d5188625a445e890702aa08fc2ef8c7b9f8a3912621c0d50fb6313462184450986096472582bb127217a447f43e180060f841a44c4381aa1f6c626860109ee14e4266823f122221d445886bd05a2178c0c281870312243c62188fd249e45cc30d8909122612340658141189a133408e87090e1e214c19080e105f6224a621c187030a050416886bd04be0c8438780cb023903563ed8c4d048a21d406a89068fb713dc62687db188622c443780df1179310e6268185030e310c63d891101be25a263dc141189a133435e82d10d1a204c3b182e703ce31ec0a8854903ee31049464c7b91c6037c4774c4182a23102621c187030a3134300815110ea22244408155059a08f435e905910e231ec409876305ce079c4398c41842607da3edcc4d0006180427b85390a660544002814f1882391c62190cb030a061c0c48cc50fb6) (q (ReplayFast.packedGroup 6 0x22d4360821121110f1e1dd85490b460f1c46347018e0223441628c590c8a191c2ed8003000a152414b8291053a09d4194832d064a0064418882f10723314025906f106e01c420a908d0be221142d183c7859a137421b868d0742203c198878b078d423641781430c0220ec347859d0932135c15c884110661b04107908985d24532837c54719bb10c41cf8c4d06c533164178151029e078441581552746089c15b88328e032344162870098fb247c485822712651c0662c863d0c8a191c14d8297052209d41948cc50be21c0445988b1117a3c0c06e8cb88e03053c5b787011e06337448d80dd1982062c65a470196de03540a8882f120a31f4483841b041a32dc24c80db01ee21d4380812b0daa4bda662c5490c02116c662843128b53c0e0a78cdd04c2331c6754cdd82a2053c66e823d196d2dbe0a78b6e91a33c0c4685013803620a263ec14f11fa22c460d8261031633aa468c54706be0b1462c863d0c8a05440a7829b052e0a4463e88d1202622cc414801b19c6306c679823d198e32da679ccfd06d633fa663c23d04c2331a60dc151183523460a8814f11fa22c463088d119c633c48378cf699e3062c678836b19e5404e0a8814f18c22344671823d19823c560c58cb699c7338c9d28ce098fb3164322814f05360a5c1488917116e24046308c7d1252089c5b7cb6f19bd31f61948325056d318600c801f10690b1662c86450c8e000c002854705360a5c148829d06520c9478a835f1e060b1442c885510a62134468822718c1249628a867891a3404c8198b6e910b10d42d142c58c8e191462c80d5029e0a5c148829d06520cb419288d103c201948e7804b00d2422415c82c50be21c242658444902f22c44808875120e007c63e42c58bb603542a486010b4610ec1ce832f00f20b1454b80ee858b111c28b82c5124a221406c8816910b21e444290af10d942262a4868f28e2168a468c329064a0adc468506f84c2348a5b7c15116dd40ce93d902586de0dc47a75013829e337c771836f1dcd2dbe677818b1a052346323864518b23c5406a814f05360a5c1488329024e234443d887510de21dc43c8871003e089c0aa8cde91a3050c323864518b23c5414d829705220a7413a8b6f11a2036406d88fd1162241447f8901119a241c10482e9093a105c2f889110d7a13843b04f1581aa10e41cf86c7065d234678184ef11a222c447f8901003e32cc1568cb89e07000c8b348d191a23bac7db808f01d123460a88f0302aa233c46888d302de089c00f8cee9e0722b40e188b49dd722bc0aa88ca9cd331340774e2b9166007c48b4c4d81aa31341974e2591ae0d3446c4ded90f6220c1a6887e92f3037406c8880924b242c44990af11fd0b16492891110d225e445489391112135417982c5020a03649054d2181aa053c02581e10256213c0298848998b035419786c7072d321e426816f10a131f642993a711fd316e465806510e5316614e829b0c8e0a4462c4487890e0d8a62cc0d5000600fc01c843918a60cba5b7c2c5059e0b2c5b74c5381de313628b80e898870544a0746d9825e1b6435349778d82083c3ab49558a0614244ba493d829e0942408d26f102204dc23f8811000a1c3c052481182a207e449e881112aa121c6f64955927a20440f488ed07e6121c7ca493d9022151c1b18ded03d2237c47683f31f29204640888df82a207e246ec0c91b2d204640881e903d637f2408c8ed07e20fbc6fe480b86fe0cba3fbc15b04561ee2393c72702e51fce06a854706c211dc53e405d988e05440a7805d03ed1ece147830904e51dee33685a28e3312a48ae470f82a203ac8dc80f08e13110c28584448d8f151c23d83630a1a111a2bbc151029e005c00d8019120222c42bb81ba8d17108426e80a90d1620243774635a1120572319c0df01ba21221e6c003000a15241e683b5085e01ba2f4c14f04ae0a54a2f45e38006001449981072731177e2a38431086615e2277c151029e38747108cb51c4e0dc40c688b68737053c1cd81e70bbe3384671836b09dd177e0a8814f03ce0634769837109df25242af894683cf230c462855d116d061e10d904a8237257c1a689488217016c09d40d58a92042c27684eb01aa046c2d440d58216138c27780d507c2042c271874b0a9200149b381e681ab042c271874b0a9213b433f818701aa053c7778e2d04823c52295c93b0b6e239a277c10b09c61d2c0c380d5029e39d473f82411c0d133624292d68237152408584ed09c6046a085c10b029e313430080d5099a38ac0648eea899b061c06a84450986096409189390bd224ba091c14f0245079e0c380d5029e3b9478182411c49061e0f384cd030e13bc12c84c3099a1112277cc4d01aa053c47f84ef0986048e091814f1dde0ab474144ef989a23fc43a891101aa15240a7890b0cfe043432e8e82899b03546268549029e138c277915f11fe133433f82ad055e3a0a278c0c91c35133647f887512221524485867f021a1974751441f848a34fa1f0c4bb056624ca06ac0d509de061e2748444823f385c11e8e9e81ab079c2a480d509d6138c2d48187189a047c20f81e70a920354271890b12220b4426688ff0cfe043432e868b1d46204438780c90239035620f81e7189a047c48880d50a7205442a4814f0c020f8448384f1043614ac0f08323065206e48bc85a31206) (ReplayFast.packedGroup 6 0x3f2428880ea946f472c0de8a370f4523f6229832e8aef10ac1cf429b87de07ac7f642658196031c70f418f85220a74629857701aa0a6c148829d04ca21544688e2b031d2346257863d88560cba0c7c2970522099447e829d031e000c0a7829b007e3082132c57704ca063c06a854705360a5c14e863d065e10bc215842d0c8215f41d088d1121a31642b0890098b3054467b886302de238a1d0cc610742208a626cc2303163ea411f8f7298473d1c11f8f20962f23b44ae85b312c526d62a480050772256c63e9290928b000c00289b48c8f321c42a45778aee191a48fc2c1059a24e231fd091026515de1328297053a247c31f88530aee007c41784391201247e14e829b0c82099400180050a92151c14b891f120a2c5c1af8901128a10ec21a890d0afa0ed41a289030ac234346898d17066649e41d28907087e242a4a2c29d052e0a6c320891f10a62c5c480849d052223f4209826504ea20bc4a2820d1f6e01e495a47e18fc21bc258bc29d052e0a6c320891f052223f41328151065a0c9421c81f7128b20bc4828151000a238c050816f00fe3292431c151065a216e19281f68c83000c01c8439007d18fe14e8291053609943208151029e18fc11485248f4b3d0c0c98eda8c7f0a7414d8265065a0c940a881f70522190431f80050a921e941b2843908620dfc05083b510b6149c114929090b7054400c885d0c9221423d2c151000a15242a3857d06be10ec2198c6101420ed442e88511046192603f81488c8321547158019087220c231fcc8702de007c00c88e9087220b215cc92123c620c2132c18f01aa000c0a8814f05360a5c148829d065a0c944588265057218fc45d86470a6e03bc53781f70d7222bc46485b719ce216c682463f8c7a0ae414d818f0a8e0a4414e88630a7a10ac216857d0c910ae63208297053622c414888b3031e0354001829d06520c9431f8945007e10e41978b170d5a143c28e869d0572230444688c70f4a22d258bc64101aa18fc14e80030536251401f8439065e0a442a384890c5925161328297053622c448fc18f11a3053c610485b847e349a31fc29b04ca0a5c458818f0006053c14e80391841099614d829d109a050c14b88b1052222cc13a8329064a191c42d86030c7e234421c84371052230c10886c1056e22d411382e905820992468c84d11a222cc001854706be22dc00d8829086a0d148198227056e22d242dc29b053a213432388d1117614dc31e82911166063c0a88547065a0c9432481f70d7222bc46485b710b615f445b843b2025216e45788bb02a200142a4843908620dfc41480a1076a01fc9488dc904c237f2323c29d052203bc31e829d0522313231ec29d05220b1625280ee831f035414d8291053a191c0c782c5109a18f442d88d1885e10ac422c8290e03006c45b463d85360a74162884d031e191c06a82910e020cbc209842f0c7a10ac24e88b68c7b0b1414d8829052e22c414e884d031e15240a7827506520cb42168429118608441e381e10b46012c2f890a301ba22f21e3c5490b4d0b160c78c590c7a1914323829705220a7413a8329065a0f1c4318413085e10ac21682c518c221146308b6f029e20c448b8921041a12742b08ce502aa08f446790a3009607821e3c0d511fa214c42d842f085610b46308901078e2432431c0d510b70cbc380c51b01d10f1e2b08c1a858b063c214842f08260a741e3885a831f18f414d8297064a0b1427c818f1176141427f84fb119222fc43188c0831f0b1427c863d052e0c940c789050a0a13fc27d89131212218c485418f864a09d414e8291052e0a6c2ed86450c7a3164162818f0c8e035427c832f0e02247c28288d0923f211448c48d1858a13ec27f82910536191431e864701aa13e4197832504ea0a7414b85db18b2063c3808845123e249c48e88638d6a19b441fc43f0c011c060a8814f003e006429285270a0a13ec38084391c5625344a28227251624a2380c831108e20fc113928b1065149e49f8439107114969d1818903263c7a0c7c5270a4a147c27c800302a200140a7885510a6213442e850509f621ac43186b5251619b4329853f10d2089c17482c116de1a249d18813031e1d8a1d0c01d10b10b1614d829d0742213414b8853058a2174411841b078e216c148885518b218f432286470e0221167818b6e8e03007442c84311cd11a3670e818d1c4d0f1e14e88230536213414b88530522215462c86450bb603540018005029e09d4194832d064a0eec1e385f110be3484346884f00e2055409586331a751a360018151000a053c2ce868f10ca0ae429f822705d20b045b790ad03264e8a1e3c823041a05140a7827506520cb443486bd059a13741e3884f03c2012c346880f10261b543b180a905e201e47db8850878f0eec2a4942e87430b1462c86450c8e176c0a7829b052e09d4194832d11a21c0445888bb1052106c42281e1115a0b2410583a11172014458b85f1078d2c5e45880d5117a04ac24c80dd09ae21bc6118b16874303542a38431065e0e841cf833b06c622f453485170a2a1264460888d1192133c914484585361c0445d82c51052106c14888d118b219143238547053a211466e88b8908b012c14d8829052e22c414888b30286316432286470bb6000c002827506520c941dd8071078e17c4347859d117a0ae4461849909ae))))) (q (q (q (ReplayFast.packedGroup 6 0x484c353475784f22f44164815514621d241148246878b051426b842100a21a8c1e2848d17ae0b2464343c580a210840a287ab0f621b543c5820901520f145cf807900fe0e8c0fe8bd28d47135c24a86a281af035c4f68bcd16da2f1c5e58bc5028a1aec26b841d00a21234351c7ab0f161f1206bc6a316f62de45bf89d309ae107435d814501ae3ea2351c27f059205544f386bb0eae2eac5d489e109ae10741998495028a1d8477986a31ded279e4ff8be517d2109400e80510f8a473405647578d760be43ab89f913f6125426b841d066643423abc2f90d7605143ab8759102a04a481481d503d601445fc8be2832b06545f88b7d17ce2eb44fe8bc90d760b240aa805105f2051413f8c7c832b059413c8a03032a2dd45ed8be1174a27cc20e805105ea05bc00e80ad0dda1d341334195940609e40ca8b9717362e2c5b489d9091e10740a2801d2782279c1658ab9247e00f24f3c2f50d7613e43b0902709a216dc5cc850d17290656164815517f205bc5e0819513cd2fe67698ed906d63b520cac2f50d7609e40a2801d14621d643998129032a07540b78051176d280e13c8b8318062fe45018bd505921aec17a8051028a321a9e0cce319e233dc0b78b6902aa2e929dfc4210ec14eee0288cdc937f12640a189bf138627344e080dd09ae107419986bb08a113ce9dd84f314054eee00e8019150142c617c90b0a65f187c30e932ea7734edc3d28cf8a76f06240c58d1ea65f1a3c91d80ee955f292459f89c928f22aba355c2f50d5535766ae93bb1ae12d66195832d265d1bf602686fc969b2d3426884d716b12d365a684cf16914e9e14b85f304a5294617d86a69097294442553a594d2142c00883dd15414e8e00981a0a72f14549a4539388660cba9c2c3ff06ee0d728b8c32f148245c29c0c3c9065d4d6e1b588b6a0d7062c835534d8a1a144405253498b22510a519c3fb14654cfe2648fc8a657011c53d532589062894221532188f64c6622b832ea413173c90490e2a18b082c86252f180de4bc4038530783ba0f7c820530587ca410241fc671107d4bde9908a94909717fc921884aa59f10ac21c809ea2cf1224197512586d6459c892519b87fa0ed219fc45b06820cfc1a3435186da4b3c1a883ad08be12d48cd8336a5df11cc07e80eea5c303bc921862aa483151c06a836125ca49041975261885e498294cc1f325314b5e28584caa58b0e7406192c1886a169a02fc1ab00bd499e2c39266a4c7161c93152bd8a2246fa916c04724594aee2a9927f8902492622384430ea70d8c972850d09c64aac19742b58582089c92487530569082610482c9064105ae15e81d724fe05aa832c68920ca113a530c2ff14c12a561698a9488cf1d743cf8466a56b19b4313529f8a1a10a41975091801a0e1c89f90b725821284275851315f60cba81bc14f206d022e2a692c480bf15440be8391001a421401e8435289a022c02f9090a51f0f8c84241f586460cac0fa528d86d649ee1f88352a4d3111422184c108e20cba880c56707ea4402930c09326b5495e10a81b7064a07d28edc5cf0c62476a398c1d10e6147ce0f591f2a4ab0a2c139832304a548de2c59380a46b0984884511986de44648675233846208ac83552298316471e3dc87b71f7a3fe48e3817284d7063c135862a9fdf0f047f747f78e3a1fda909c5d9243d482e2eb91e584c2405a8ebc48524d93ac675880451a9d46162eb85d31d954396872836b230943968728eb2a38f08a40ad51b9831609848355173a2e6150a8d0c1d126993e962ec85d31f491b3e1f886ce9f6b17642e98fb4a0d741ac0ad4e5d847e39728c8c449088e12d47f151738e7a1da41aa916788be468419b51658782163c8b6516383a241b28b0c32b065a094a8afc3ef23e24f428aec73d0ed20d4c91b8334a29b1ee49d8876f246945060f68fd0a27b45947f94f918bb2174c7c8512f8bae174c6c250d98ba61c6a86bc0c90196383283bc36b20ee43aa54dc4471536111233ec4f5024e13a433e50cb84460a3415e50c5a18a013498350c7a3a2078261ec4c322b12e4613c816f04cd1bce2128e2a827b105c09e46378286136c06d86f28bcf109421189d7044a2e422bbc5e70c6d0d6625183590aed018e2af80631879430e9dc8fc2a16b435c00e8561277142c628480810b6e4d2231fd32501020bdc31f502188324082857c2f30a0e04ca853c01b04f6127407b50a186460cac0fd5091842e0302206c50d08191ad618686b49cff08f41208e7ea11b168c97085a6a113032c717c0c71c5d1c9e130872687670ecc000834890070d244018340a10f128c197442785fa298218fc04f01b2323218dd2bb217a109a07cd1c706360c7c84380f8a0df0b4498c50438a0a105c3d85013828213848f287c28aeb088c2ba92809f53125419984508ef315c482147058aba1de49994637850618da202c5f10ca103d638280f4873310141cc4f4785da04c2202c4052161110624184409e0717c43264e698a2204ea528ce6914a2036c5ba4e6981be036452c4e2b80f608140554e2782020cbc147851301e11dde283909286e74ac43bb83729c3b13ac218832e9a4f10d45174d2189660a74326413d89fe04f268bc34d08d930e630c9130884f109c61c469b85021a6a66ec0dd198b10941409210990f055463ec75918c304a40ea4c5988f6) (ReplayFast.packedGroup 6 0xbe43818208878b1a6c37f824b170a2e1c28086bb2562166c5c0424b84fe0b240aa824a83ab1ae408c8bd514e22f5c4f78bd90a02006435d948b0096166c5e8842109ae4f1206fc5db03aa13cc06f938714e1037e13f83c314a6265450f815501be136c37e43c384fe006406e8a0b13c6275435d82f90592055482241d58bb607544ca89ef082227520eac1d507862f545388ac3050a0b3c02687fc8787055465a83c3159a037450f43c381be269a0eaca5316e22e1c5b2884b156e1aec17c82cb2595033e0148327065a193c29a86b90c96176c245829d048e0654112804103a6087c0b2924d01ae090c2a283c5003a0f0c067859b0d1e0d04039844d03aa212c65d8cc102520dac8338cbc83ab01440aa804d19d6339c67686a115ad04a66608f151969033e2cd83c301ae00a40ca81d304860a74196924d048e087c0b282250082193c29c85350916192c2ed83c5003a109419386b902320cac0ff841d019e179c05686ef207604a422882c902aa0752228ca5b14b2297c26b86bb0a0214c2067c5e7019e331220ec27f003a1094196864f0916086410f81ff032a1074228804b015a1bd42f98cdd17162edc2678c0a8be709fc5458a5514ca133e17c820888a30cb43278539065604aa20ec6bb183205545c943c381ae00a40ca81d304860a74196924d048e087c0b282250082193c29c85350916192c2ed83c5003a109419581ff0a8a107426784510b3629cc14283c30bcf012c09544cf8b360d0224ec10b01d5114600e8225043e1514228844d0b3601ca228c59b16e60134562441d803a087c112816500820eec1a0841d00e61134028804f156911366488c9b192e062c1b58c9320ce326220ec32b0256007421281ff009602b437786f10f121bfc02587c514ea0a1407b43c5864e1ae410f822502320cac1e2801f08a210444fb89f313ea1aec280844d01b626a4a45804b0b3627c420e86a2889b1aec226859b13e111464ec89d113b6277406e86bb0a0211342cd89d6889b107426b8fa888230a141648155049650b406c84f51355092e06e824b0d350f161128219043e07fc193899d131e266c4c5898d04fe0b2435c859b134a265c35d850105f2107426b8760823305140a1898f131626540aa8c69182e0dbc0c68c672686317206bc29d048e00a412181d3032a04642e6832d044a4934327864b0a6a035c0a281431311035e2ed8225043e07fc1938321078a035c1dd841d08221ae424e844d16562c2c35d850100a21a8a226c44d08a112764c489bf0a022732226c0510899114626b841d162a28fc35d850101ba3ea2226c4d7083a33743e28a4f0f121aec280875e88232c4c5248b292776272206bc1ff0656087c11283c50642035c5898a4916962ca44e4828119ba2abc025928681af089410c821f065607fc19383210b362c9458d8a45161e270c35c828101ba0b242128cdd169e299c06b804b15524bac5a643c58642291c1e2859b16910f164e3801b084a2c9c1408b1100a20f0e3f080ac8643125424e8a46853b00a43bc8263865a1732123c2230b99046608c859b167104660148243167a074c26b81190b99090e2f8936283a70a5c2f9864a832b12cc14e864e82330c9c0ff832d043e08641128223249a193c3bc8b19161a2cfc29a848b09662c8c4e08a4305020b240a2842101ae1ae45a240d78d760be428087608053180c30b861d0aaa154c30f85cd03fe087c10c82250446166c997931d16b2176c31d85f10d2e0c4c401832f09f200a406b81d302322c345918b3d168a2cb459f89c104ee0b2426b86bb091a05149df411983a6035c27c841d02322c445ab8b3116be2c744e38b27091e1aec0a2827705921d848138b4d0b6e14345a8411986660654121811883a7074c3a142438d7631c463f8c81190a2c5459089cd03de0dbc0288c31183a104461641d385ea0bc45904195827e051464189b1137a27342db851b13890466199849509ae107427c875f0f2a113206bc4f916722d244e18b2516362d3c5978b4b161e12540a2842504ee0b2417886bb0ec2409c5a685b70a1a2d1a014c4f90bb6059419581ff032a035c13c802903a61aec17a811917022dcc4eb8b8d0bce2d9c24a814502de2fe412184cf171e144428680a3130a2e241a68dc284871ec43b0874f0476098a08cc2f50d7613e426b811913aa2e145b28145084212343d8874f1721046626b8279092a107419982431f521ec4351876102321d3c025812b17222aca121c14518de05bc4e741d384f22e745b58b87172627745bb848d05e205bc20e833309ae05145fc8c7108a2090c3b0402989f200a40e98bfb1772091c5ef41d384f2074c199832102aa2e9c4fb82f102de31c41e24321866610745fc8c6518c605bc351805113d5074e26b827914162f646028bb5028a10841648155091a0bc40b78c5f0ec100a613c84f90d760bd4014832109ae074c4f189ef140a05bc1648155091a3b4c62e87610eb20f0c63041d389ae09e424a841d06661bcc4ef816f17f231bc35181d30ec11bce164815521a10c8650089f113ca091e0aa816f17f100a617a86bb04f213e40a283c50eae109400e8029174205bc5fc824703a602b4376874d1721091e2128495028a13e419087610dea133c3798bdd0a222bf2014c14505ea1aec13c82c902aa28c43b18bf90e9220840b782470052)) (q (ReplayFast.packedGroup 6 0x1f843428ad1135e2b8c56083c5159103e628a93f681af14e434794230b22110c06b93490a2a4fe206bc4430d1e17e4a038297034a0b6c2c885a30a72190ca1184e50c6e1d5c09c86ef0a9615443af856d0ade14cc2ad85db0ca618ec33a806b082603e435487ab0dea136c20c80e30eee113c3ce879920761f643f18a131786035c54847778932125454344198146106237acc0118222fbc50883c5177d10660a085db09b61bd410784190fba1e6c227849517661e9c50446f59612301c5098bc318260bdc03e84950d761dda354c4e10f86201c406880f0e221e5c3ec87350fc613642278521092a281c5d892b3160113666068b0717da1f1450740f98bb61ff40718301212e0af403c81ff0b862b6c5718ae5159e26b456e8a290a0a125400e84d901f1170e2e187d30fba1f5440a86f51012200c3a486a90f55200e4d584f301551aa65738ac905ea14142d886a88ffb176c05187e10d0a1eac4d78ae30f4e2b02342c6850e92147c56e8ad9157618fc54f47e1900e203c38887d90fc21f8e10785c28fc32b6c5638aa3135a1f1603e90ae8ea3050435e90130ea2123c5ff47b18d8614449a44139886a0874517806901820cbc15e913f07ce04e418c47ab97fa2fac5dd8a0d078a303a3d3c5b500fe364a377c68f0bf2501c0d282db052e151c377478b8cfe143c33d44198832170a2b7c2db052e15bc377463788524a7c51a93488a671a3c2fc85390c86508c2ad85910b46501c0d282db052e176c32984430f56152c2a8856d0ebe13943c5867b26921d5c035863b082610d429980e306020af40ff87a70f622d745b18b43166a2ac452686bb092a09ec5aa85050c6d1ec63a4906f15591e9e406880f0dfe1f642e18b411496272c8538b328f17156c32986c30df614541978413086a01ac299c5330a3e1e2c3ea88090d0a2d542838af08f171e2c28389c51f862d4a3c5caef0f4e2ba2299c53315562cec4e28b5316a22d542708495208d14ce3c5853316c22c7c31f8af08f172bb43c58b1c8a671e243a48533100e12543888aeb16324acc4e047ab8d1e16442d1854701aa15f42188a69272e0cba3cac6c301e11e2e31f8b5a8f1304fc0a289b089cb1644272475fa2ee1d6617e82728eaf0bfc52e45398d1e16442d194070bf20a5c925864f27e6519c93685388dfb0c3c05246d7950e036c60046a3935a036c507468d8f86036c6084539a80e069416d868f0bf20a5c35186fd0a710f1610886d6825304a41e2868c8ea31234299474f80f637da2e3c1a5280e0b6c34785c68e9b222c43990b110fd1d2626c86848a671af426c85328a7314e429e83e68e87087c2e6473586025112381c2db0dfb077412845338ebe202434244e58a6613949fc46fb861a2972379c1d725c51b5e13c816f216918ee272850b065d074e2578396834b41042c8868f0b4a10cc2fc940703a64d24272863b0c8615c42b4832f034a144428580f08d571f8c4cc89870102263231dc68f03a6501c2c8867b05a618ea351d07504a118ee82085910d1e169421986aa8b8f17e414b86ee83a741042c8868f0b4a10cc2fc940703a61394287832f0c86129431d86a30a960544a2c41d3a082164434785a508660a5c96e82d306060af42e381d327f218ec36b46cb8d960cba0e9c53503a51bbe8e882508daf0cbc30b86cb81aa152a355c5cd064e0ada351c5912516504a0d2c5910d1e0694287867b05a640c20d2c2970a6a4d2496e83090d5a2a548e482730b8e06942be449fa61a127c36b469b87ea1cd234bd1532439192e2ca84c907610e3e1e8904f0f4509066ae8241047e34ea039c585280607b4a3b873a806b456c1f192c303ba4ca41c5838f062600d403982dd28dd187e1b5914c8be7011483f45e783d21b2c8914597842a0c1498d45318aae05f226bc1b1072228b2267d1e91f7e47ca228c3f50002164c3d183d106ca28ac8fe444d8cca16ea20ecd3f018e352a208c00115e90f160c481931c690f0e0c98176863f206c3d0846c84cf1e7c37d40f58c1e0bd413d80f50ea2099a07ac60f0d55037606e8281089e03d43ce4181830206e214ecea10192386206fc0df277a4162131c263053a136426d8ad4853b098c56984e11811098e26b84dd09be2b7a125c01b063d091e047928883a71ab4131864e805300a40a781d304870b7c9d341d59226241444990b111c5074e014814f02a2063c121859d0006151c0ea81d30496129425584b3095e214c427884d06c20d1c42c803f048d092e0c780d50c9e0cbc30c861b0a3a03c20e9c18f01aa03cc0e9864f065e186c629424782aa033a0e9c4a5031e05440e980f3094a186c077420981b2036c48341d58052075406a8247096648ec19784890411091e01481d5048e063c06a854718a649d431d832e848f07540c7862104124d643284243844606e2104c5f1088507560c78151249a193c0e9d4590c9500a62cb80290b99046620b86bb0a0a1a8a067c0cf19c60dc41b68efa81bf126434d40d7840600648d840cf99c23bc40c68ed28053035c14e82470052090c0e98195064e07fc195832d043e0864112924d0c9e192c0b280410a6a122c2ed81190d72033c06f81d504fe08245318a5315022a0c4ca8a8905f20b2428086bb0ec6166c53f842109ae14c2104c209078613ca104c20904960f144ea420984fe300c5d78b830d76) (ReplayFast.packedGroup 6 0x30cc1b1416182a21d62012c02502c2151c31380d501d612cc223929f088603ac259818f0be248f420241a582a20ff40fc40b9896603aa030c33301d900962a381610c5a1524012868105b240c2012c5470c5a09bc0b08671029e151c3138243031e18b430181510ca60694012813f12aa018405c86bb05f6294440f88150e2e04cc03c81f90e9a075417282bd03fe0b44858892d28da22ea168c8e728da22ba05cc93b1226222c46482ed05820b9413f82d10b3a2a7405c42d192c604fc0a8897d12ee1c440998079010207e447d4061804a05842a38627031e194c030893b11160b9415e821b042a02e647081c311f501864aa85470c5a180c17d8a51103e1c5c0998079264613d43a64025829e151c31381610486063c3168603000600143299399114222ac436889d11260bbc28082e50d4e0af440a8025111a086c10a8061111d00960ff86bb05de51b40a280250172209c11288a4834b151c31380eb02c219c43018003000a194c0d282d1082e140418b831f0c06054432982fb14a2041440f892d0e2e42c409988e700f207e218bc6530c06105c28081a501d6151c3138003000a0c5c18fd39905de1a9c40e86d5113a05440029243237a005c019888d104e027c20d820d03f202ac03f889085a3180c0b086710a8e189c0c78653034a03ac25980d512ea22ac168848d12d617c4202924307221172168c6711276041417689750a0604bc38a87a10c0611a20d2c1a512ea22ac49d8963129a140c1768105069a123c097846d0f421c520d2c1a5082e0b44494831f1131105e4508931063f041418b42d18006001424782d127322274177834d063e1a9a168c48f062e2944082881b125a1e8468b41618a8e189c316860301aa1524329867b0cf20bf407584b302c24a7c1b18417292e10640d2844f05a2252c4b988a912c2123c1a6831f14a1113e4368883034a37b443d8a51091e0c7a0d2c51f03490b4620b854701aa152433c86270c5a19ec17e80eb0966058494f83630c06194c270841905a2069629185010a0a06944a142d18a8e189c2a4867b0cf218b417e80eb0966058406a929f06c6106427082d10282105c35d86030ca6113c52892fb1031113e450889d078a226220cc18f08620adca2282d3083219440e9833b0c0110662a485710b49105e2a380d50a9219e4313862d0cf60bf407584b302c24a7c30189751156260c4b18503027e1af415b82d7111613841e2894d086229021e2c48f069a105c9e4875c862f255417d86d885ab2c5c14bd1eb0b6e16d44be41a592b222744b1848f20a505862a485470c4e063c33d862d05fa05842d44199829e4e2a0b0c2d503be32220afc4dd09be2222086c5e3021a0414451414d8d821afc4bd40ed829e054406780ed0326062479440ed82a2053c07a8d0c81af00142a4840f029a07f2051c68f280e16442fc8297034a0b6c051821f057a0664181934901ae143421680ed0a96054406a945d065d03b62b492da81af501c0d280a3043e1a3c2fc829705b60af40cc8a95060203b406b843b0b8e15a42e640ed834a1a3c2fc80a3043e15c494040d78d1e1644a0381a505b617e414b80a3043e0af409c80ed062e066418193490b3e058494d815f0f12046430e80d68233152c08c90c6862f501c0d282db0d1e17e414b80a3043e0af40cc83032692167c2b485730cee431c3c48119917222ec45e88b71192012c08c41998b221a3c33d878b0d5e058432185690b8a1b2a0b0c5cd0a7a193a09cc30d05fe19ea076c68f0bf2501c14b81a505b624f407640f599e2338a076c183034a028ca0382db0d1e17e414b821f057a16442a585690b9a14f432786af0c3a19ec9a480d78b8603b2051d407034a0b6c34785f9052e16442ed86530b4614e42ad94230c86139431b856f0a661bbc2a585510ada1d7c051867f0cf61e2c36186fb21a60cbc09c82e7082601ac1e284190282113c06d81610d56035c0cc87c3062e09e440780f51321035e3d58a3d1522035c536444f89b613643d584f3089e1e4c3cc87110fb21f8c5848bf3215e01f450944f38a4212545818c070c7e2eca26cc4db0282066416887c304f241944038521092a1c444fc8aff25662ea20b0c2db052e094492181610079066635e82d10f86203c40987d90ec61f8c101820d13d1035e283863e81471a3ca0385910bf20a5c29c94230dde152c2a8875f01461e5406b40f58daa1f6405587e3003a2a1206bc0a3280e1a3c2fc8297034a035c2c885a305b614e4321942309ca18dc3ab81390dde152c2a8875f0ada15bc299855b0bb64d242e180f508260cbc3d880ec81eb01ac14b875705b6194c07a820f0fc613643ef87d500f21cdc40481970d560a141288153033213cc00f80190e92282207ac0f5041a080c351898c8b87490c01e8001014203c40cbc5110fe103d634680f50d0a2afa07ac27902de065c5708adb15ca28a42db80f4832f170c4068733032e13cc06d8a8f15222a3427f87508d1b29dc5f680db158d028ea03868f0bf20a5c0d287030b22168c16d85390c86508c27286370eae04e437780f9269218ec1e580a30de51a165de80db14d5170e346906f1521136636085c30fc605043ee87d5101241bc3d586f50dae1ddc06d84db20862a4a051c75705b60c0412880a302c2012400344198dea1f0c403880f0e221f643f184d8878b))) (q (q (ReplayFast.packedGroup 6 0x15bc675818b19f5083e0a08641004e10ac291854706ca48e4313820f0abe19242b7886b0ae6190c42e456f803215ba324c847107a149c30286438b623eaa291d239130225ec4218867118a257c00c85b10509009e32081410a46009c31fc61b12f615844a4461b8abe158c4a340278282190429183a12472151c3138d23004e15ce430886b0c0a219a013c14f19ca054467b81850a8e05043138d231836104c012856f12e2210c491830704e6009c43181e9083115be69181410ade211c302883c8adf054467b8d231836104c012856f123a0c1c1398863256e07a4478456f828214dc2098025062e0c1c95b80790275148e91c85470c4e23244628829117e21340f388b70c0a006c691449f8512127a142c151029e339c9db8cf8804f0a1410680ab256e1bc44b886ff004e03da0a0c523004a0c3c0018005028215cc62083db068a10ac2b74573828215cc1ed83c68a7321c446680d9109d09ae10d85a680a701440298870828314e40a0861b0ae615240a784470cda09ac31f85fb25c6169231fc53d26e916de2a488848a4715cc21a85490b4614e4012830f252609ac05b869505790146028804d0b6d0146412805110f9050629181408c6f20c411388328c3b07f44ae8921126a2434113929080c3000c1a48837106a018441d43c586da06247984141804a0c3c0a09293078a035430e80b10249187606a8003000a178c03881248bc703540a88005085202842e1c1f70656049a1e2c0d524a105062a385390c5615cc1e281408b6f20dc029cc8b00a620aa1e2c183031e14f400185490b4610c421a803d0b6d05062b98549028210c42d1414185ee05020afc82b0036213a0a0c5470a7218ac0c785730c06170c21a80ef0b96230c45f88b9117622dc43786c109fe057c0a083c48b9705440a78221006206da2e1c025000a0c3c2b985c30add171e0568211040a23d22e1c549188216922dbc10101dd15ce012830f000a10b421d85690adf0284949426b8a8e09aa2b4c151043207da29cc0250a6e5032299c0512661148e33684468a43000c0a8814f053200ec0dd42b585d20ad2281c7d9260513ce12f92f489cb08540fb44d989b2224403f882689bb10c41da44d9810201f441644d3831636da20dc151000a152444a889102de106c21c842b0862209c44e83b50c91106e45281510a8e22642be856108da371a097c005013a10bc0524025804a111a05ecc410b4d009e248848f1291009601286750cda03c40a8830901d60a3c139861b083602f4013865324da492c09784d309b221b4444813f0a06221c35f853d0a6e104c0018151029e11a43cf87ed248e1d7443a84dd18e6311c43e8a3b086a177c90144d981aa000c002814f0a8e4eb4512812526f602ec1ee92f089a7035400180050922123c4438949087210c49788124825f151c972841309a61364281810505da04bc389871510121e842348491091e25fc4a492c9144a176c1c5937a89b3050420988a711521afc24884e10f5213fc44e8429085a10ac21781fd1136229444c882700f2157402791e289a7050444b89371272140c35f849109c21ea220dc02502a2180c07887b301d50bde2a48429085a168a05ec0bd01e1085e0a8800503ee07e410b809e857f000c0a8814f28150a0e2238719148102f68958025061203540a8827301d61ab40314027804a03540a880f101d60c2414782730d5a009c031d1c5065d009e01280f101d60a3c05e88a10612054413986030c3625c401388f105ee104c35f813f000a053c14182bd036e0afc45f828708361be43b186d50ff20a8c269896f00c64ccc26c92cf1285134ea389281107a250c00e8e2a8547151c2bf843724710a0e4788283054622fc26984d90b9648e226cc151029e113c0f481ed0f49113e0a8814f089e06340c98dae89a7001405b809c88db07a40f68f42889f05440a78db50312371a151c32b02a215240a790cb043606ec2ef85a685070cac478854725ca096c4508151000a053c1418183219608840dd883d013a15e403d8365194a1cbc654428391e21724031c8bf12e205442a3896f0af6157c68f81eb19ed009e209825b02a200140f181f90b2e07dc10b821900f24b3c04f88bf03fe20f44b7894307d20a1c013849b003a43b403141e58506054415140bd804a0544078830908da23c405e81e505060a8e26c8dbe850705440f481ed1e41079600284e4817b228401280f106120544075828f04e611b447882f70c3625c40a78653017a24c4337867525ee25cc4b6890909a60b342f284fd089e0a0c0f240bd802e104c4b886bf114204fc0a782ed055a0a8c0e188d925c6242414184f3057a07fc05e86f9107a1b5471544f3921225c40a782e312e617ec2f28e7f1c2d11b60a8846d03ed139605a809c89b307ac6ec446d817a000c0a8800503f20854967803c8837054410181f711e1079635e813f02a21a2440388130e221d8c09881ff00f2079420d444f820e0adc16b888288370af40fa88f0883323ec30288f6863f24ec302893682c3058411e8e5c82c33bf47114025804a03c418f80eb051e15240b08681238a290407591c50886000c9ba8a250716105e1ed8344863f009407580f1051e05842a4868f0cf50c5e3028609124d0b964c0860f124507562a38361095e0752168d1c501d509be2a383610962075606a854725ca) (ReplayFast.packedGroup 6 0x81c108882c84cf063c012855d041f1214898420991ae236c2d888e0816702cc10488748237054418581f681ef039c01240d98006105c9bd40278a8e0ffc1af4025804e0354107832f09160364012814f0a8e194c2b9860324da111c22191c50e32115425592ab04ae189c95a84070cea178c07b8971121e046c0b0c1610c363d8a07bc14f04ae03dc4b989091262491c16385e50b6e1fba07bc289029e095c28f86331202170c93c80f704ce11aa319c14f0bca252c4b0834d02c2186e8608ee28a3f4ab43f687ef0f3e2024235846924f2147c27f891f0d1225822f1c14f04ae2184433885310b221a442e85e5069a05847b145dd82a2053c2a3904b0376088c2bc45c3802e007c00d88b1105e088482545b790121a1a2b9c283238a03ba2b7c0c71c91158e0a7825704a21a442fc44db90ee233c48b891b1062109406d84db003643120a1c1450286208a299c005043a084c050420981660824429428382a2515a107c0250a92144428e820f0cf20c0416c82b681b303641948027004a03548d4820f01fe0cba06cc18f06520cb40138025000646a4077828b051a0a14141803f01b2456c062850589ba107e1d088290e02213206cc18f004a0ca48d480ef051a151c141857f000600fc1b0828b050a03540a7812709ba107c270884d116222dc437816101b20dbc0bb84ee89c305440a7812909c2216448080d910f513860a8814f003e033c1e1885289bb151c2bf814f1842243c458890111fe2dbc2b182ad19a5107e0a8814f2066149445b4283804e0a0a18bc90f10a6244448385dd10e90b962a3857f000600fc0a7884d116222dc0f3882900362c12142c68f0bf509d60c78275118a22c443788c703ce51ca107c5490a2214743404141831e09d4440896912ce13842f290e0816718cc4bc885e80e315cc7d540538482357420f8d5a804f009c002842d087614dc01281510b92014c19281f70a09014e0a080270b8a0094216843b00b61a3c029923b0a8e189c26e82e5000610cc002859d00e21a542e48549076a0af4180830b0d02028418b84b525d601446c28d731af234dc2e993d280ff053ca234053804a0504013842d0876014c02dc5490cf60c04059405382a2009c21d85c9085a14dc012800500a60c940fb80a10215014e01386950b92009402d82bc804f151c0a88549029e009c0c78053087210d4107807f0afa08840db80bb0b4e1a54863407f82820094013818f0a7a01fa107c5b700a506ce9dc82851db606347834053804a0504013818f0a7a014c2ad807f80fe1942059c151000a152433d8679032e46a4050832b03ed01fe2a4855d0a6650c2029c0250282009c0c7854725ca14f420980050a92053c3298053085210c41ef80b30a661694121868f0d2a193432886030c5a15f418380e109ca0af40d982d5014207fc03f856f108e210410788388adf170c6f6856f009a35ba2e1cd151aee029c6f5456f829e49e46f6804d048101fe03f882a8a6715242d083c78e6a19ea059c4290a6e009406a8005078e028405943c7804a03540a8830b0b8501fe16a88e111b2236c46b88d3119614041088e2500fe4082029c141004e063c29e8547078e18b42ae864c80a3014402988d4878f009c0c7853d004a000c2a380e1078e14cc215803b030e15f4328855d8a92507a299c025060e0f1c6208537000a1416050813a841f1414107452390fe20e4027894e84bf05442b74027828200942a38627004e137417285490ca6148c299825f05aa0c2c620855d0862169a2afc95f0abe25722aec0250282151c313802709ba0b9429185330ca6097c16a84e524720c2c0a88c4103f2000c002843d007a178c036855d0ae6079c30d89810b6225ea2b9c151029e3d147858d231afe0624267c1d1099d1576002800300da21fc41c893f12be257446b804d0aba35fa12fc5470c4e137417285230a664b940a884290856097c2b7c09b03f1097e2a3857900060d14172862702a2097c7a28f2f1e6a0dac4a6894704d716cc474425f80060d1417285470c4e053c12f826b1dea3bfc1b581eb11d1097e2a3857905ca189c7bb81eb11f623c447b88f511ca23a4280827d04be483c999426b8a8e15e42a4814f0316079c14c826b030114ce2a392e5000605440a78f111f2a3d24299831707d210a421583450af23e3c7d5836b0492062c1a9911702b114ce0a88f49029e3c4418581f91882139403c92391f56062c41488c303ce22b4218853311710c5e00280a1062d13760a88307236d0c5e2a392e502a200142a48dfd1f2a3d240f488f111da0d341f888e909ba3e7a172c31705ca25c2291c42f0ade0b5429182990b95148e2a48005086a10bc1da800308720d142a385790c4e4b94291839b016a02ec31f8fab1f2e3dcc7c38f931bee35ec2c783f10bae3fd2291c5470af2189c2b940278a8e050431392e5004a000c0138439086a10bc2bc83450a4619042b782d5073615ce46488c5117e079c3028faa8adf0544185914a873705440a793b9029e0e6c78340278a8e05043138025004e148e28180ee862f0c5c4ba86071239140e1838c4289cb054418584e4841f48bc35240278282194c32080270856148c10788c91052230c45f88bb0a0218142d886a50a062072107c1410c82009c21585232472151c3138151029e083c4be896f10822194302820d0032)) (q (ReplayFast.packedGroup 6 0x34b46d882ad10f220cc027892a84f7053c8b0821b065a03540a8854704f6113c0c482a30afa372461c8a3905a909ee6538cb1055a4522133c151029e366c65081891b31041e4468829115e22e446188b1116a21bc03d82c1020a137c02790e680fb14f40138005013a009406a80030a9200f41c08a3907260ed43288107111a20a445d88b510de01f40828da2820f152400283b5004e027401282670cda1ae4312841b0c3a26d413d8107053f13640f688ec820f152400283b5020e157c2918d32820f16d46d1810710e509ee002809d036613640888da284cf009c002809d05aa06cc26c8d93018e368a123c4d91bee134c6e441b382a2053c482855f189a3c1a07bc151029e06ca060c005013a000c0a78547007a15f4328804d23da18fc03881ed11c623a4416801d160901c62278cac809b151c2be8003007a05440a7804d0c7e4ee4783404d8a8e15f4002809d111a20a445781e70e9d009e01280d50006152428b804d004e01c4a3580bf086a030405b85a281831524026800301aa009428b802700e202fc21a946b0b4d01c6060804d004a145c06a82f7065e10d40018439068a02ec21d802701ee091c949826700e103662cd857881830134012851701aa10bc10740bf865e129c06080bf044229ba013c02508e6009a05bc14f05c617f2038c5470c520d7c0a8814f0af20b540dd839b116623140f388c90c0e3eaa013c04d011e024407b80250a2e0354001832f087210d421d80b7016202d4013834501b20b54038818f08d609ec09a82bc84f700942a486910cf619e4169883e80e305440a785470af218a40dd839b119222cc46281e70c0e01c206cc0250a2e1214a06404d804a038c026405b905e478c486404d809a016c16e80d5024d01b6001803b07fe0e8431f8c1b0571016e02684f5009a016c01285170a9201b406c85fb0286147c33d414381aa4e0a06cc025094203540018549024a4e0c22e867f274a0d12036c0030076009406a81510a92053c300812727060cac194867b036e30e4282404d80b6000c01d80f7004a145c002804d009601bc03680d9053e0c84300859f0166050c0ff821b04f50c8601280d50a92151c250832f07ba10cc9bd85fb087e063c33c81870c3215f4327429f800a000c026806d0b4201ba13dc5470afa000c01d8151029e02cc094884d1166230c45b8829064209ec211921081b30014001804d00da01bc2d080d88153053c05440d9804a145c06a8549029e311433f83df065e2a5c25280a98bf2095a026c14f009a02a412b404d80b603dc01280d9009a105c05980a30287000c01d8151029e151c2358579028606ec14f446b82a2053c2a3818f094a11aa20bc00300b6009428b80d509420cbc054841708b911ae29686508153009428b80a90396057a026c00300b6009428b80d5000a152402684a1065e10b42198345087e117423585fb0d2246a43409293090a4ae4050446b804a152428b843f0be219fc33c830125f10136051804d0152072c07b805b09b609ec00180b309e6036401d81510a92053c235832506020c3c0db867b0b360144120881688d7009428b80d5000a04ec17b832f085a15a405042f788e6009206cc0250a2e035400283270276036410c80a1085a083e239832e81b3009428b832d0152072c02d80250a92057c2d280d9004a02cc1078143800600ec0a8814f0a8e17742bf80ad82520b92054c05b004a145c0a180a9015a0c9c10f813b0a6611cc13bc0d5065e10a417b82890aba16da0a1c05b01ee009428b88cf000600ec0af8143115a11ac2b9414382be053c12b814282bf009406a85490d1e028c82085a509424e4a0a1c8d302be000c01d8151029e14e44668573025232dc65c8cb5050a18e466340ad809a016c001803b004a145c0a88549029e151c05490c709720c8c1948695036e19ec0568c3909ba0e8442240ad804a4be4142404d80b6000c01d814301ee009428b8151029e151c329885510b2208c424804d109e02a44298277059602b486384b906521a5442b81b710d20ba442686bd0f8608348d940ad83fe086c109821f109a191c85a88648153053c16d8c4703c1013642c8823084a2124001803b02860134054846b109a0e8413c80ac88d705440a78293188e06da054c8231092013410581cb10b21094001803b0286214c23583a1109a170c82583250652063c09d91a910ce01e442b86bf01521b5499345c3865608548d489448b6f063c001803b0a8e19442b9859d030e15f22b9c0030076053c46988cd02be308228fc30f25f102b660a80ac88d7053c2358c91047a3232279c14f1a7e074470f449f84c2127a235c14f19be074464a40ad82a20b3c105804d015a324c2798c9487ff0544001803b029e151c2bc81bb116622dc426882903ce230c7e187dd213e429a144c151000600ec0a785470af206ec01285490b4615742d38695218e458417281290166036606c808880b7016c14480250a2e0354251832f086e15240028a390862053c23591a90d020ffc949446b8a2e0354251832f086210dc51c80050a92053c191813b07ff4234050405b804a152406a851709460cbc21884370ef6009428b80d509460cbc21884370a92169c06a80251472151c28b805b05120b8c86383270a6604ea144c0250a92001406a851709460cbc2188437000601bc27a85a2840f) (q (ReplayFast.packedGroup 6 0x8ec31b90ad1269081e47a882d11d6081c15490bd0b8d087e0a8800503c607b404e816f83d6372a0abc0d50a92055c9c1868082af03540128513065e0fa4013845f02a212d4338831103c607e40d28a7d02ae2a9c7ae85870a5d055e0a88f1d0b12056490c83ac81830094056859d003a151c06a8061147215e40a7857d0d1e493c0c78c390e4201ac289832f03be090c0c183e90ab6012c013845f02a215240608079025e29f41fe805b0572078c5308681096a055c611816f154e3d820b7c23f044e3fb47ce4157829e3c04774812b844e3fb2060c027004a03540a880050a9207e4188867115324c440fe407b8ba608fc2f5815680c3009c0a88005013e07e405b80ad0b3a018416a8dd9029e36dc00e855b00d6012c3478dfb047e095c02d4061815a167401280d50a2a0cbc03085a10879018600280d50a920094056866d15321454197866f004e054404f81f9016e00742ce806b00960e4c218807b064a4a94030407b804a061c91c855d187101861bf839306ca156c0a8818f05461b2430e91e3050900760138151029e007410d81b9051a49c200ec0ad05c61674035804b0396009406a800302a215240a7807b003a0c9434785a10ca240e40958a39007a18fc06082ff060a07e4186868100f229f402d82b9160a10fc2928061044e478c49a40c1800600f407b83250ca218fc0138151000a053c04e80c1043e0a64337830903da0b4c29288e5044e238a095c027004a000c0a88005029e027c13381f9007a09ac16a82470255007603d80ad05c6167403581cb004e0094001854918820074133803d04d605bc534919882df3104056859d039601ec00e806b05c6009c1338003007a09ac01280d50a9205bc197850b288a1a020b7c549000a0ed4001806b188202b42ce82e3007a00e413582d506ca005c013809d009600940a8865308260e04072841b04ee1bb42e3882d0a4e20c40b784d902910a1641785270c6e4a4213bc8150e2248ac493896309b242ba135c02501aa000c0028515065e10c413b401d804e001404e802501aa000c51c8513007a0cbc07b8429050a09ac22781ed105a0074474426b80060d14002809d02a2053c14c863f031e101413588a5108225444a3897d12ca142407a86bb092a0d2c1b9426b8ac209ac4a6429996de05440388cf70b121bdc1188fc4850b03540128513065e104c07b8a39004e001404e85490cda1ae497c8a990c06087c0fe81ed069623d441688e911ee0074143849b0e0909de093806e83b305446e381eb1bed01ee056859d118620a4013888d00d6012c01280d502a200140ec868f00f622bc62081f9064a01e404f865123c628e40f3407b918620a406a800300f6478c99885b5117628e401e846b03cd02b6035804b004e03540018151000a194c083832f015a10cc9c8842d086e01bc04f82e10b8a07e413b83250a424a7413382b7111a20a445788c7117222d4102807b058e1a2a13bc0ad000601ac00280d5020e0cbc219806f02a2009c216809f029e4e440fc85c50096194c82d81b9253a099c4468829115e231c45c88b1040a01ec166868a84cf0544002809f03f203dc14f844f04ce032c65340ad820e02b403541b38a92525c33d412ba47203540268a39036502b62a483e50b4501f60018025094e00ec252812a80d701f42d081ff004a000c03580ad1a4e4dc413b40ad80d601f42d081ff020e009c01280d5000600142a48299085202b41d786790cfe0c0c35c8c41013a0a12035d03d00d50a660a88005004e027c0fc807d0b4207fc2cf80250a8e15f4144818f094a194405185f500d507fe01284a303fd0a2613d804c850b10a42078475065d09ee001803d2472001404e829f043e22bc46185b5117502b655083e680d701f42d0810700d602b210fc63f00e101ae035807c820f00942a4850b124902b6056821f00fa16840ff800304ee09ec01e810709720cb40804107804a152433d8101064a041a13dc14f00fa16842cf802502a215242a382990556086c3c5867b03c206e419192f90af109de03e85a101aa152410e8435097209da10fc07d0b4202b40ff80d50006152410f803b007e10d415582778f160cba10fc07d0b4207fc2cf8027004a151c693812b031e061c2be864f0c4203a2095c285025507fe01280d50a9210c45348925065d04ae0a8814f0a8e15e40dd82e5083e04a40648b6e815b053c03e859f004a05442a3853d0942129425384a3014615e4059812b25d206ec056412b8006053c15f803b065217f203ec07d0b3a087c64484b90646152433d878b004a041e24286b880fb00942a485470b460b8c863832700fa142c28a9198816f136444e883900f623b203ec5490b460b8c05b802501aa01f419784a5094e128c095828880fb053c2ae85470a92168c17190c722c2086c19681ff064e009c8468005016e02740e5802501aa104c29e9445025601f4083827b05a60b7413b8827105a2104417813f05da07b436082c084ef009c26c802501aa051413b82ed00f621cc47188f511da0b2c13f8a39215a15844744277804e009406a8653114a224c44e86c1147209dc15a80e511290b7617b814505ba229444888930d8207b417582c184fe0b0481185be85ef209c082882485bb041482842d3912e20cc03d88e684f7053c2a485a305c603540958327288a02dc846826704f6) (ReplayFast.packedGroup 6 0x29400e806900ca01fc465889111da239428382f3027e0b0c0a8814f055a366c6cc8c2f026209740e6913880ff054415681eb1b35019647381eb02a24d2a018c01f000a009c052803100ca01fc0608005004e029400e85491bb207946ce80af1122044c479866d0b49030600f803100ca001401380a5003a01a405780c111ae070c47640c1829a0304452897b11b6248447a813f0a0e0bcc13e82c304024bca060c14f0b6a2394113825711c502be49a88e70b6a24b203fc1510a8e0b543148da71bb2372498b8dfc80cb001401380a5004a063c61c82d500e100c600f807b004e009406a8547016e02b40578031031e129461c8651062215f411082bc8063009c012801d003e035403d80b7015a02bc03285470af205440a78031037501962a38579009a0184032806b00fe03a2057c01d0a9202bc05dc2df0b4902be194832b0a8e0354012801f00f6009c05b80ad009a007403580af094a11ac328857d006300c407440af86520cac0a785470af206040308064815b128c21c832e80f700942a4850b28a901960a8846d029e239c77582271dcd007e013801d0a92007c2d38005014a000c0a1807528d602dc0288d31019634aa00fc01f004a019428a81070b360b52032c01f004e009406a80a9029e151c21a843108660b5418192f9056e177c13d832b0652060200fc005004e02940128549003e01941dc807b0c7610d405b8071a35e369a032c01f0a8e01941af8005004e029401280d500de01a402680b7086a01c408380a9865e01ee25380e880e30014052854706be01bc03482d9056e0c940cc822900d7238c4828081112501a60658da6803f001401380a5003a000c2a485a7028601d4a35801e80cb0074013806906560b6416b81ff00c901a60128027003a0adc19384a301aa049c032843120fa1c241974065800a029400180752176007e05b80511a690076013802501aa00142a4801d043a007c51c84a308720cbc2858515020e1a0417182b720620bfc05280c3006603a2026c89512320204472401f804e0194001801f007e013403d82be80cb01ac00e806500d2007c05d804d00e202bc01280d5094e125c19785130a2a041c46f859d05aa01848ce4071804a03540c784a522ce4932026c06b003a007c05d800300d20d1401280d50a8e01342bc84a5065e041c347845d0e1101362ad806b003a007c05780bb00d2009406a85470b3a041c19784a50afe06d446f804d08ee035a026c02500d6007400f80bb01aa041c19784a70942129403280a9062e122c00b80690096009c026842701d101be94881e511d9013605480b30bfe098c48f8003068a053c037804d1c4238f411f8e5480df216443d92ff128101367e381210e0e1c2c38886d3009a227c4778957125e020428381051e8d01361998070803f007c026818700de0c942b4404d80d6007400f88df0162009406a8547009a15f42bf859d094a041c197404d80d6007400f926111be02c42a3835f000601a41a28065043a009406a8549029e51c46208323064a0bfc18681390d1e1a0423590390a162a5c030832f09ba129c05984e1187e046200fc00300d600740348345043a072c013802508be05440a78547003e0e74061804d00de15f4217835f015a23a447a88af019e158407680f7078a0a62056c1ed01ee22ec040888c803f01ac00e806500d2012c013802501aa0544002814f0a8e194c09780a50a260cbc25084a5094e007c056857f018204a405980a904ae16742ae40c180060d1443788bd109a22dc45c80db06660302056c003094e1284252848b068a05440a781bb030e1b24037855b016616741318317018202b44a484f7129503060a8805b1c6102b61318fc7059604840a0870b06661b4c038c57712a5016e0f58e52803f000c0348345039605440a78c5b11d623a447788f710a20ccc06d8e211c6232ec71e801f115e47dc0c3849f051a2392026c00300d20d14032821d039605440a78547073a030c21783cd06be013402d88e911da052403788af0afa01c40c680f480df05440a785470376061c0c7857880b7151c1af815100de016c056836d03d63702056c15103d6370a02dc9470b6a24fa026ccaf1b6e37246f18deb0312056488b90d4803b009c01280030a8e007429e84a5094e128c01d805b009a15fc0c3807b851a03a2037c15103d63292026c00503c602740a8814f03761d0c026806103da0762036c1e91959016e012801d0946000c253803b0a7a1294250848b00d6012c0a8814f0a8e016c0dd81870d9215e4192859d0ad223e441688e911de2144471801b01bd016e0a885470afe016c1098c4103f21734182830d00f218a403640618c7e079a02dc41f105a23a447788f710a222bc1068425050e0344851401d804e0544002814f018201bc00e81e303da02740f58dae803b01bc01280ad0b3a00742a380d500c228e42bc814f0afa1a3c927818f1872061c00b8513065e10a4209824303060fa42ad806b0096117c0a88549040e29840fc81a50d0201e453e84b500b60ae403d8aa71dae04ac768407b829e3be40958ee280df030401280ad0b3a00742a380d500c228e42bc814f0afa1a3c927818f187201ac0ef82e70006061c00b80050a260cbc214806f0826090c31781830ab61a0c02581cb004e05440ab807b043e081c53081f900f2016c15c8239044e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbb622b8143065e0bb4223434388a60d0a1e1ca250a223f221bcc45306f20d021cdc39b25410ece51380f0876313ac47e43ad865e12949ac408f811e46fa1d0c45302850e76916839b8a8a50d21ccc399055a0acc7b343999d2e0abc75d438b812200ea1bfc4a126310dce1b9846f07f64c840a1844486e711ec23782f706e615148a3847b08de0bdc990814307650dce519814307610d1e008908a8653139c2fc4321a7ea139c984430d829e05440dd430986ee0d04214914685ff0bdc22b864b0c7a0d1217ec40f0c950bee1bd833e85ef0f3c9c042f18b260f541e5863b15310bb6285851307610b96023919a85c30f6c1c5800d06890b7623b832e85b3116c05142d7889200341fc42cf8b9e1edc3d790e308920fe2166d24b090a4642164c58f03d244d42e0902d0e5a0bb47f59361042a0ea2093c5570886049c2234143898a050a163c3d507960cba162d3a905870acc1578e94858300749f742bf8dca0cd215cc44b21f10ade1e18b36856b37440f48f188557329c0f48cee855307ac7e091f28547074439290b2854315142c1862726d21eda14fc64d1a420b1214cc00b02cd0a562c3840a850f3c1c78592151e190a169b384a9065d0a063d68ff906e2064c9aa87c684f717542c587c084ef131426088fd088509d60c581e90e5109ae0908267a22e4482131c19306de4974890425d8ba216343db420b86e2064c39487c10f72150c3708725202a1ed43b480210046450c8848565250a082c210828105921f3417886f884a7112483d42478eea4492120c447047315340a0422987ea440c06d42218baa16340db421f8b1a441210ec58d04c20abc2e0421589a212fa109d1552612117c25a8fe48107162c2c38fac80130024845405583a2029c8a181e90e3a1c8c80786e300aa020a106c12509d21d2a103c4a70c75080625281ff886a18ea0f3c2950201077e27f834d091e119a0ecc5d5271106de7ff9134836b0fcc0f68fec836718c42e791dc8333100c1974187856601ca0b7c37926d5057e0c691e882af453c042414d8dd616b20a5cfcf01b50526150869e8287130419741418c72022c3158309263d04e611f8120826717ec30084ab2391042e28d810a82633f8492f4029886e15c4014411981520cec08c412b84e203c2093c4e3255630d2090c19302b5046629b8398820f173c854406f83fa01ba082c5871fcd00d6947803481eb054c9dc40dd89320372076c58d242503968128cf281bf16449fc405180a2426203ac2fb00e9036e2c4940281af175c7da40d189563c0a067c4ab08090316286947c815f002c0a540a98952387204ec55124d501f628e830f0d6e0074866940c80f716247ef406b8baa1852032d15b07c6077499492c30aea40fc028d22300260d248e086c50aea16aa026c4a5065d00960c7924c803f31cc2fd401d803e009400e850b272d00c63478138804f34f40638d48803b007c00e815e803f009406a800302a215240a78547003e493c05492a700a20c94196828d051e01340138107036619e4537832f152e122c25180b30afe04a42e68274804f0134028832d02a20c940fb801f051e0a341948025249e007401380d5000a15242a3803100ca169c2e6857f147202b405292c5210a4df4384406582a207dc00e8027004a035400180050a9201ac05292c500ca29ba035c0d5000628e4289803f22ea03141ec87f3080d00c602880d5009a0cb40a8832503ee007c147828d004a4a9c054924f003a009c001803900d6166c91c80311472144c03e832e8063001404e814f016e0b5413380311b6e37ec11f88b080d701441968325003e0a340268329004a493c00e80d50a92151c2d385cd0afe128c1978065856e01ea026c051065a054419281f7003e0a3c14680a9004a493c00e80270a92053c32082a3025e01ac03280af0b4e10dc216841f016e099c65188b1009a22ba057c59b086210a4144406b80a20c94012801f06524a9c2a4900880a3009400f92a7249e007401380d502a2014419382730912039423c832f064e000c0a88549029e172403285a70862177c01d84290376085c1444051815e152400f82bd05fa19ec340807b060a02a4012801d004e194c33e80e5249e000c0a8814f0a8e10fc059805114d2166c1a3857903720afc035405181ca03540598051041d01d6284813280a315242d38003000a01d4032842d086e02dc02840af803e00940a88323258d02a601281510a92053c8b0828b24aa2a54129862505be19ea03fc151012607e2028c14f04ae014400183451a7e35146a18d3b1a82162412085d30f7a2334417890110ea240c3df82cf039a0ccc34585ee803f0354012801f00fe144c00e80270152152405740c3819634e2060c151029e085442d81b6815f10b42d3407f804e009400f851301aa10a4054401f803a009c01280d502a200142a4801f03f2085c04f82ff00f60194054406b825213bc03081771161019621d92c0809b079411f815102de37ea018c14f1b62079477588e2803f001401380a5004a03542a3801f00f600c403280b7009a10ec1ce822528d602b419785cd239e0d7c25084a500de15fc0da856300d6089c44b88e7010224b2032c031003e001401380a5003a00940a7854700ca36c40f28d9d11962244473811303a223cc69891cf00de10fc1af843714ad019600f8005004e) (ReplayFast.packedGroup 6 0x10fc1fc82c300ba031451c82f3034a083a03fc0030a8e15fc060807f0075017623a81f7003a142c001843f07f20b0c033806f000a15242a383b514d20d7c1cc805d11f623a432b836b11f2034406c84a5058d03662a380d880bb00742a381f7000a01bc2a483b514d20d7c1cc83bb08ea000c21f83f90586117c83b806f000a15241da80bf07b2151c06a81f70a160cbc2528a6901a215e4103843f024a166c02e85f909720c5a05fc0050a920f2c1da406783ee01bc23a801d000600142a4850f03a610fc1fc82c306460ed403386b508e20b1a033c47503ee035400e850f0006074c21f83f90586151c191800500de15241da8a6906be0e64474836d099a0c6447782b3054a367405b8435017e0804033820711ee21cc3fd88508647035400e843f018a4f7451c82f391d623bc19988e883a707dc06a801d0a1e01bc23a800302a200142a4854708861d4c1cc82ef076a0fa49ee81d3050a0d1447482c306d616341598e9b1d0a03ac8e2832f085a1acc8dd93010f72174474f4285800a1524215828485df07dc221806f075e02a4163801d0a8e07dc22187530732053c22a8257097249e2148c8ed11e20d3447441f7811201ba0efc58d23a5074e1879272821b12cc0744089800a152454d406f88ea007412c806f011204340dd8af703a60f8474b41d3888a128400e80d502a24c4453e941703ca07e447d88f30cca239a0ddc01d01aa1434265410d8112007406a8f5d0d8e132c0864089811204fe74c80cf818e3902044c06f01aa007457b8a390006144c265844509420cbc2148345085a10bc224845f07d211d42c6825903760d5c3b88fcf0f063f3474a936107520dd406783c1106624d480f91e280df0ec423a858d003a09642a3806f092a1114044810d037604fc496893309760e9474b892b0d8e02a41af413f888e1114250801d01aa151c1cc813f0d8e202c1af41bb88ea007412c815107c23a1209fc447088a12842248475003a03540a8814f0a8e0e6406886c706be062c1978365070247840dd8667118104367e48f5c811301bc1d8844708be11142248089019e04344ad83ef08ea007412c83e11d39043623a82b31d31033e23a858d0cce150c87c873d06ae0e9408a8e98811301bc2228449076211d42c6801d04b224b44998089019e13ec23a87bd1f9643e48f088011f9e10541d284d106d250a463c8e990eba407c7dd83f68113007412c8933088a1124223845f08ea000c002865f0cb224ec49c84cd248a14540449399122a104c179907b06d204fc74c810d09ea21e209fc13f09f60fc425b84bb18924252067c47502a23c7425d8e8480df0ec41bf8475003a096406a84b50996143c288850b0a6e14d43638709089201bc74c8f5d0b1a0acc4968931069a478449485d10baa0e5c7b6808b1edd01be22484f9076211d400e82590b16033c4ba893112b2228435d866105de0e6432b813f07e20fac4b9806f0be225c487c91e1077e126c84940d188ea0acc74d40cf88ea162c22484f90a6e0ec41bf801d04b2000c002854701a2180c313818f0522033c0e981df06461af40fb9399125204fc1a6848f08ca1e849578fe28647007412c893912960d341cc429188ea162c1d8801d04b2022c03781df052224e44c183990cc2128a148c01d04b211d40ef83b10b1605442a481f7127619542518f1b1fc60eec2d48f6103963f120fbc475003a0e6432d84a283bf24b44b1865712c101be00e80d502a2001434e8323065607dc052806e81a3112423a801d04b2122c0ef892d12c6195c307860512c224644af829101a1077e23a85d50b160ec42518c7518ee3fdc8f083bd077e077a251c34d23c1122e0a888111e490ec61bf8475003a096406a82c31d2a3d4449683e109961b1c7a783ef1ea90dfe00e80d5029e0ec41bf8ee50946132c29a84d886ff0ec423a8003029e0fe4229845b04ae136424a84470916134c25f890b120a19941d28913120614541ed837e89b3007406a84cb0a22142c1d944b9892e11d424cc2b309720aea24bc01d02450ec624b8499094611d4001814f07f24c24223848b04ae12fc269890b120a19941d289131206145417083b089a7122c23a801d04b209141f0811e897f11d400e8259126623fc25d84b9848a3a7a251c475003a09640a78e9905664c24720825709463db224cc49708ea007412c80d50006053c265850f0a22142c1fc86c722aa112412b849f09323a6472087db1ed9128e12288fe893f053c12b801d04b20e640b088fe893311d42c5814f04ae007412c849905660aec74f85d1048a1edc48987af137112660a78257000a24b449888ff07e20d346ca8929013e00cc0754497829e099473a449588ea007412c814f1cea0f84772448b88ea007412c83e11c1512268e28473093911e67ed8e4a88eb0074236cea308d7031c725446786de1dcc912444fa692146406f443d83a2179a213c0c71cc9103620684468847189c9e3862c8843120c1ae8fc906ee144498c8442851f0404147900c8837164c2d443e786ee0fec1f38344882f49a42628444881701149784407885a10dc50e440588b6455451c834085c7164c50c81bd05c6169a201c59328c906661fe819885c70b8c99643ff83da07ac6e243e780020ed42a2835e87bb4b6c50e43d588fe04dc51243cf887602821e6c011008a28da1e2c4c122b1)) (q (ReplayFast.packedGroup 6 0x142a482e507fa10d4050404f8bb2087a012c067009e02a4037804f01aa144c01283fb05b90096033804f0a26000c06a80b714de28e422f83e902a2151c02e842f085a107c2be8485004a018467b8d1300da306c87640b7809e144c03380b701d204ec193832501aa28e446f8003029e070401d842f065e11dc20740b7809e035451c845f00de019c1f4800300ba14f4217842d07f600ec24280b7051a412c1938c42816f000c01d825b02a2151c2be841f2392018467b8d1300da43b202ec04f0a26035402e40a9821603aa037c04f03763f240fe4067809e019c28d80e101c649040fe80672526013c28d80e30a8e038431691bf025a01bc05f80b707d200740a880050a9210b496f84b501523a3474980811d2207b43aa40a98052007412c81e911ce40b447a808711f602cc117814c80cf237c033806f009e0fa4014801d01aa000c2a380bf01a202041578123015247149378089065e0314216842b07f60d1447480b307320b142c4836b1d8615f48dd81830fed034600e825905a610bc05b40bf80de00a400e825902a236b46cd82af017e239a05bc0630111019e037801d04b2054446f80b711ce019c6cd80bf83d6369a033c8df003a096405b804f05a649bc2178066816f013c00e806f11be02dc0338429010206ec01482af054e02a44798891042a23aa05bd26f009d02a615781e91b590206014801d02a2460a03fc04b2119019e06a8547065e102425384b106c1018e2868062809f00a403382ad009e019c00e802902a20abc0918dad1d2607a447681f51f6e00a400e814f04a2386c11e8904809f019c00e804f073201fc01482ad055e36b41f88ebc809f013c2a38486809f00a4065804f003a01fc03380290a8e0abc6d68ebd07e2417c1cc404f81aa007403f84cb009e256c033802902a2111422380811b5a3a4c0f481f911d9020600e8003000a199432e896312c249143628af3044e2412027c95b00ce013c089916f113901fe2a480050772013c05f84c500c5019e02780050a92019c1da807f0796018a03fc067000a152426283b880c70354031406791be02a400e804f00ce09bc0028259000601fc9cc892d0052239c040937e8153001400e8259000601fc9cc892d009e03540a785471266111c25380a90a2a491419788df11ce020435986b70c320c9419380b7074a24ac2ef8433086a10c40c08288816f05441ff8df08153007412c8005000601fc9cc815103f202a203fc12522de013e00e825900060544002804f01a2036446f80b7125a4e64473852b024a24cca3f801d04b207a403f4125803a035428884ca816f013c05b40d9803a4a4c075924501d10346027801d025a03ac0748067248a237c05480b7816600a400e8151055a0abc75e8e931b5a07ac1f988ec816700a400e82ad055e3b22054c01d04b224b4473852b010201fe6d38df107c237fa037c0cb0051019e00e80d525ad013e2a4800507720ed406a80030a8e1314027832f05ee28ec1eb8433086a0d7c01d8125093a10fc033857d083e01bc064802880df05440a78129198232f49ad8cba80cf000c01d801d02a2053c2a3830d24ae15e40c7904b064e311c73486b7016602dc16a8d92809f152400283b9098a1222014c029009e079202ec489065d013e03780d500fe06648e2814f00ba07dc06a801d0052078c033806f00fe0664221845504ae0a14062825900060014054838b0122102c092804f125624a429f883311fe092c43c404f81aa01740fb801d00de01fc0cc80c50006102c092814f0886115412b84b9211e240c43a804f105d02a602e80ea80ff01740fb80d5003a00a40f18067088601bc0018549028e096400283b501420bbc0548435125224b4498832f069a115424f4067800a4d3202ec02903c607dc037800500ba0ebc03380a108e607fa033c1e50051017603781f701aa142c014820f0a920b940f2402980ba0014037854900520ed4178847300b900a600e8259005207dc02e80d50a1610fc497800307f2117c473806f02a20fa406293dd14720694495893b12520cbc20b833308de129478c8f4f1eb24c3c49b405d803a096401488e703ee01bc06a805d00ce14340d29359065d019e0fb805d00de00142a483b500ce12bc218814280cf00a400e8259125a00140378549076a24c40fb805d03aa11d4494834d1d2e488439f876908860eec22484ab06723d3c1e4814280bb007412c802911ce07dc02e850f26e5017600e8259005224c447381f700de11d406a85470c4e0c7c75092210e761cfc7de876900ba14340d2832f08860e8438c91c525563d64494807f244e3d9202ec1511e4a053c7768931000a15242a383b506c624b41dd8f65069a05c49028929066a06247bb8f591a120cec89f402980ba034401481f7000a01bc2a483b505de144410b830501e100a600e805d0a8e03441b18399000a01bc2a483b500ce125c23a8151029e23b447d829101b2198c330865711f21684014824311960a5c47181550e523c82068c05d00ce07dc0378475003a035428680c50886034447d865711f2036425585f1065e10b420140d980ba23c403384750a8e189c20c82b31d41034623a801d03ee0314001806f0a1a03542218285068a0b0c2a387530732053c0d2832f238a12ac22a807f04ae12e4068836b120101760fb806f08ea007406a80030a16) (ReplayFast.packedGroup 6 0x152c0c18583242d02b60cf92010eae05ea054c01307f10296240847b08de116c1908309065d0286a209108813f08fc8dc407580ea3a62049d34121f64892047c483249102062c29215217e1f0203fc4e7099501d60648e1080db44ec1f790f280c7000ca12406189861d2a004c003001101761308e74809f176473a404d800640d201ece750192381a01dc3ef03d6119a01cc0030b121edc7fc8e77262a04846a68fd9199d00a60b9836b26a1009625684a90075001e0018006803b1214078401b8a16013200cc50b210d0016157804e8007006c012800501360fa40f180810032007406a800306ca28e407880eb04b612c487f8a7d0731000e012801b000a024c1f4806103c6020400c801d00061fcc1cc802908be2a9c0c18189007a0172014c029004a006c002809b003a4f7406a85490a8e03c4075870f0c4e0c142598569065e10a405e40298032007401280050fe60e6400d809301360fa40f180810006151c28980f1060a165c2b4803d0afa01742338028800b009403180390009018e0028025026e11fc0784061892e0062014c0190052007415682af1d85017600c8029003a0ab4a2540058036009406a80050a8e017410c856902360c94182809f087651c4197807f011e15fc05680f080bb006c03a8217064e0c940128063003202cc0408029003a05440a782ad055e048c02e81b91d86062c030405d803601d410b8325000a009404f806d00ba023e2e580e881130744154405d804a035400285470af601742be4075804a018c00c80b300360204014801d0a920c2c2728c410412018415682af02463f5c0c58189211e169c7618cdb072a0f92030c8c3119216c445d401b80320094002807500c2029400d80b300c60b52030c3e9014200640128029003a023c1cc808903762bdc222845f09420d5c030876f01ce133405980a90b6616bc493822f0f7102a600c808106ae1cf4050802921da23ec11785ac8113006400e808f07320fa403a802501aa000c0a785470332022438c80c5068a0b1405482f311d210fc22a84ab06d6095c2bc90dd050e05dc47140a9803202cc0f58080814301d4040801911ea07ac059408f804a007406a80030a92051c53e846f15ed01d605a8547016e001401280a1044a029406a808f01520cbc03a806328e2189c05c87190afd02e628180ef01fe172a05ac0d5004a023c054832f017211cc05a40b9804a024406a808f01520cbc03a801d04b2000c0a78547016e437422191c50e32115407782570076140c28240b7804a035404780a9041d020600c8029055a020205ac0d505a20cba054c025000a006c93780a480eb009403a8137004a023c06a83ac811f001421683ce80eb009400e80d5000a029403f806100e901fe25280b880bb12bc967832e803704dc0124019804a017400d801900da03c200cc01d04b2006403f86b312760174498808f063e183c0c782831229023e00c801d00fe1acc00d8259125a00940148135011e032c763408f927614ac2d88569126901fe012813700ba006c03f80f08033006c02e8025000a151c00c807f0c5a14743588217014901fe0128039826e01b200cc603003a096400d892d00ba009403c800302a200140a7854700c624ec316862700da0c1c070853f00fe023c2cb8569106622d401c8935003216c467c8ce703160c6a03fc01d04b2009400d806312760174498892d09fe01e406a800511ce028429582f9205220743c8813d125210e4257832e80c7007400286b726e61bf200dc05d004a007406a85470036018c86e862d27ba1464939830f025e04341974063803a096400d891500fe018c01280d50152066405b40a980ba12cc077407f803a0b9c17a92731275018e00e8259003624dc031885700ba24c448a860904fa1244012802901aa03c404d809111ce20cc0a280a9016e081403f8199016a23fa05bc05d003a2bda05ac4ad0bd102a60a8814f1dba07ac788407f8d7e08fc11d904880df17647e8406380ba03cc077401b803a096402e8931004a00a40018151000a053c031809b01220c1c473883324e60384102893b0a7e1aec17c801b04e6310c0c7828b116a00e449b831f11fe00643ad823b19d5006e00e825900ba24c4001800500c6038429f8493004a026c473830724e624ec28080911066081428d807901aa151c30190dd11a224a4212801b01561bb43cf846880c7007402e802501aa151c031806f21ba03ac259807583322bda037c1512259018e02e8025060a04bc0758063088d01b600280a5060a085a02ec47f003a096402e88e7004a03542a39373127611cc197806d125a01bc21d8439016a24d406085b1116a15f407b406f803a0964036892d00ba239c9b9893b004a01e406a8003000a027c419813509ca038c2b48a6f116a14fc49a80190b620c6c2ad80f680db0354239832f003a096402e88e726e624ec012807900060014217842d0852097c4198935273201b482a86ed0e2201d2036c549029e01fa02ec02503c60174073847300c101760f18025003a096402e8857094e038c030c0d5000a02940978513065d017600e8259122a078c012802901aa03cc0748c53026a4754239832f00ba018426582611266121400e806703d63ecc25d8ec680cf07ac7cf4061803a096449d81e3004a03540a8805d099624cca3f852b0b6624b4216893480bb))) (q (q (ReplayFast.packedGroup 6 0x96c0c1806b0c22056c0ac8491038643f433484b709ed03060ec86d1240e48541f78e96814b354c1738cd4810b4ff475d81450f72150c3e0876f201e1f247f582a30ab63b241f791b5273e0efc09e904d03da0214976846308c2411a037c58b0cd64d8201fc14100de0134739803f01820b740378e73007e01340a080c1014a0aa617982b881833a4c1548e8f1c12174412280c101790506037803f02823a1c93f8e8900ea3a341f782f900e9050601f806f1d1639cc0268e9302823a3c2e88e85047e030407b430787de150c7f9873d22f5050601f804d02810bee1358d4885f30dac2c782ef86a644343b884490f0644dc22242a79d46079474e406f854e01bc01f82ef009a0b76925848508ae114c22382dd09950bde74b8eb719a20a5c38d813885eb3a5c7078eb71d6a47fc2e9872527b10bce20882f1801a001a15cc24b26120ae48aa42ef807e1df403742e784de369a16ec50f08450ae623e8471073e14ec26542a780de00fc01e804d017a0aa416e82b9054e091406042a7854e382a060d24b090a030216ece9f05ab032470b42a988b6092ca11838922aa11142738018827b36b41548cda80df013409e80751d5e162c75481eb058a01bc74a42d39d86176474d42d19b4a09bc6a842078572081c76642b98ba2174c75142ad99b617646664141890a0502154c26f1ab10a1e2ec85d31d99081e2ec8e9e827b013401f8287027a49fc1034291a7624d3c3a38fd3077a0efc24683ed0f51081e03a93fd0522081c14b825f0541081e7e58fcf040e097c9148e9c85233b0c75f81e51d6504f6026808f00ea04f414842a7a496121411f80c188920304223413da7fa0a5c09e82a19d92176474e413d83d603140f2873b027a3a8a14bcebb0bb23a5a148d3fd0f723f2c7e78207018a0a268cf8e9c840f3aec75a82071d2d05060a084468413082466d428780ea3a0c0478e7903ca39f2001c003068d0a16001908a8507000c50d427d8006426a137c0031fb100be001802e84d7000c61d40c583d60fbc062410d9d6e3a5c86c810c84c70fbc885425f87de07ac12491f6848707ac0494217a6de3efc8004147890a022e0458446827b08cc0e440c58f9216e201fc03f028e39cc09e804d042e3a240628ccb001a089c7478e8b1d2201d4749858b1c12091416740c59d22090c0628e8e842f02947478243042e332a121c0751d223a2c749827b0e4a064c8ff8e08828f00fc09e804d028d054674280c91c11051e7488e930baa01d42c58c251d12031474791f90e7a44f41f78e8c818b01d4749858b049605448aa403f853a00f4026813d007e03140a3807527fa05ce3dc87c11f7a1c94071826102e6062c112c0c91c25038e74d8e9f2742382a062c04d027a00f4113803f80ea03140718075007e0e44112403f834a162c0a287bd0f7e09ec80a8725044a003489f8449048609840b981830afe348401f42439d3e382c12291ff0bda060ca1540e38006116c2a5913f0b06092c1b28243028a06243dc80e304c21b7474b42519d3a3a5c1f7877323d1092e22d833f22aa0d04285947a818b42440628225828a06941128243999a08ee0648cb2844b162c0c4823b04f6038c3928261044908ee0c48e170e4e3a7a117ce0f1d6a334475b8245251e4c546a740c586f6116c17d9145018a0d020c6c18d21dd05de221825b02ed089e22d915526120c8496b4225a3fe382a10fd15b1a95085e00692d906fa2be41af42158f723ef4100420fa0064002082c445088612d422f8104814b02948aa413d827a042a104c58b19aa3334103c1eb240d08060c491ab0e5207ac74e413d809a01d409e8ecf011e080475c41ff83fe081203fc4450886142c03f4205a4523a82100c1f51d2107fe2ec8ea083ef000c0928fd91aad07d676381e58b1607ac1f781e503ea198433385bb0f9e4d820fac3ef03d6162c14d81c90cbe1f420f2c1eb0b163f447f98665052907569d78e1883a7000c7ec81251a9107060c58d5083773a5c0dcc0c91c1d06962788ea281ff000c07f411f847e047a0c7c0c91b0d06061e082b881bb120c1c34023850204840c980dd004505de22f810682eb1ed474d8e970316494a0a7c3c121d504f6026813c829b000c091812f0299048e0018122825f07ac097413d80ea04f474993fd029e3a2474681718006487439e85d50d360fbc6cd8ff5273e35247ec8cca829f3a4c2ea93fd029d054622f83650d2d053e2a18feb20be120c1f4836126c20d9425a91e1089211020a3c5cf0baa3b3209ec075011e04f40a393fd028a053c0a882af202e3a720a8c7c10e8a1b443dc8fbd1fa2071c0f58e9d046a05540b9414fa02e3b220a6ccd51aa63f646d3414784c23a5c7518e9d03d60fbc90a41458bae4f8a09ece831cfa07ac02e808f1cf204be0ba83ef025343d43954125878245b2091cda119a23f646a7411b8bae3a12089c3bb137504367598eb726a63a5a085ce950192383207fcd9d199a3f646a540f78006152a079c5d70b9e3a7a073c26121dd038e0c490ee81c3112405140d98f821edc8f087250f5a11249d5815a81ab15549bb40d187ea07bc55340bf800615549258271088e18b405f854a81830a8405fc50f0ce6470a05ec003217102e6830939c8117000c12090b90ce6022a05bc01315e902d613187eb04d501fe9fa8445014601fa059c00302fe) (ReplayFast.packedGroup 6 0x43410b80a30d1e072c0e8845908aa16a46a783df22e1048e0db8233024604e608d85570511048e2c78fcb0fd23f3c092854503a6155c74b8eb50272052409141398f6e3fe409c837103260a6e06c8eb683a7163c7e587e91f9e15147428e8d0536332c0e98d9b02930fcc0f6814927a50a6e3db8ff902720dc40c980d91d1d08ce119820a85133a5c2eb8eb8846703cc2c7854504ce07ac10b82330396074414483f3266e0a562de9430851303fc2eb8dab1aae09bc66c42679d3a175c763423383d60384049420b8316163c13a87b71faa3fe47fe822f18a2313c1058122845f163c100cfc9090612d422181f79fe611240fac3e927e247820dbce9b0b1e06dc75981f51d8215547458ebf07de12142239113046612d414d41f59d66163c2eb85430e7a04946a88ebf07de4e7c7f98cd3096a09bc223878d1b4906de74d85530aae3b047458ebf0bae098410a8fc5036e334c0e882d082830b848b84113822600341fc871f089205040fa826f1a724f7c6aa41f59b0e4f7c6d4411399ae33646598c8f048a004416740b58226116c8aa845f0169044e1b78ea907de406408991188043163c2a1873d0f6e1eb436d819306de00848af8fd524f64e520e1c36b0a8604949a7873d089249ec221845f22420d3c052414981b616ec25a8148829b028c09ec449221d04be2299170820b0fa41ae40c185b23a7a036c587060d017603680230a9e15342a88075018201747488ecf1d8e079475c405d80ea008c2a8854d0a9e01b4060805d025e3a347448e931c1217540828e8f048a1a6c98a82fb1b3504be03a802300da0304144814500ea153c0dd858f0279041622d824b261245541c4856d0652006202ece731d063a0473c8e7d00ba04ba060c54f0a9a154401e80c1029a3a447638e1903d6041422d845708a63b2c1229171203a0b8466c414d8aa215342a7803d0182163c0a68e8d060e173c747817188b604120a6c5510a9a153c01e80c10b1e0a2409e82d901e504f60f583ef202e150c14a873d0c1e44ea060c58f1d123ae416c813d0f723ef4100822e80db01d4011806d0a9e15342a881c301823a1c7568ea91d4a3a547578261025d03062c7854f0a9a15440608e911d1a05c474440c18a9e153406081f50a9a153c0608267002e0a9c2c7814504c204948f28ec9036e0532060c58f1d723aec75a81eb018107d60fa8ece82e305c4749406d80ea008c2a7854d0aa207dc2c782c30ca601b47468ec71b4e3a741f88261059101b62c7830702360fbc329806d1b563a8411882c880db0fbc2c785d71b3a07a4164860d0c1601b2161ce891d723a5c6d082358bae09840db41f78a9a15440fb8e871d5a3aa49058e9483ef01e42c7854d0aa2070c11a826704de07dc7638e9d1aa6175c09241f780f208d4133826f002e15342a881f70586046e08d8e9085870b0c2eb82330456264c6ab42c381fe0ae61e081d1070507de03c823504ce09bc2c7854d0aa2074c0fb812523ca352a133c58f0a9a15441338e8d19aa3b1c74e85d70429099e2a8858f0a9a0fbc01f8ccb199a482c66c42358b1e153c2a685511d123ae474b85d7042a07660928122838739cc7408e7d241639d20d2c1d11f8904f675c85cf1d6d00fe1b682ee804704f40d28ea1009a3b3c2ec807503863a049fe8023007e07641338eca834b07640268145038600fc03a93fd004600f47e587c11f9e1d140d282b9046a0b5215cce9f04cf3f2c2a187c1034a3f3c3c1873d0e4a1d141338235847e0abc90390c90469099e7058e9723f6352c008826b0e3e36720ecc04d0046089c01f81a9004601348aa845b049611141c4801914d2139c2fc86010ae2072697185aa83870a74026814500ea4ff4011807509060d6c82f816f25ca0ecc1f4851b065e115c3c2844082ff336c70d8ec3032647fa0bbc267219d03ce07991851d41058e0f891508047008c09ec081007d041e3c19136817f04f4761404f809e3a0a059c3ef2276021688893608103121405f402380460a72035c58b0f821b443dc87c903da036c9e983f30899008e026806b007e01d404080231d5e175474a80750b161f043688725058607240f1808502f9008e03a806b009a0204047802280ff089474d402380ea00fc0a293fd0f821c94368817f004601d40a293fd0f821c94368817f0a861cf403f810701663adc9468da8816708fc90480b3089205da083c5431fd601e40b18449088a110c25a845f020e3adc76283ef26c101fe03a93fd00fe11249a781b8827b04942a1873d1d760dac9a7927b089204f4221845f2241008e3e087250a861b7c39e87b71d2e0a8c1b5934f276249ec1df802301fd05fe9fe8e9b1d86481c0f1817d03064ebc7094163824a47849a783710245020673b8e7b1d06023c73c836b0baa02020a0cd5704de36aa083c0f30f72041c309825b06d605fc0c182f48103457c73e406b984a013401e803f00ea01ac0408ea4810b060c9d78e0c81033ab47578259058a3a542ea8ea90d420fbc03784b5010a3aac11f8080810b3ab47578ea90d4211143a5844708aa383423f9417047a0cbc5fb8bcf0b8a10a421585f680d73094026803d007e01ac01f80751d9e162c75c8ea10bb20abc3dc8fd10ede078c04e8cd9273e0fbc763406b80ea02149fe82890baa156c35081d90f721ef439287e7100203040f1816302fa)) (q (ReplayFast.packedGroup 6 0x8361f7820d23d108f603b823c81f319e407c867e847b029401180cb040908ce2e98fa2846316448209431077616f486f422b966e057210fc54d0099086e2de92ec8063164401840b5814a02d4011421787e6446a10ac3ef0b0e0bba107c00d05c230f409783f883773f2424184c7088612745128c1f064a39a205ac0c7016a06ea106d00b273d082e06580ce81a347bc068872d08be3fac22384b524cd08262e78f56816b032c05a414187760d0c61e81408383031c73040b5814a02d4067811587e2045205ac0a5038208147e484b5018e390c7228e41031602d49334205818e38fa0e0c0c7014a309471f41b987e6045209cc1ef0b0e1ca208ac1e9022a403c043810f02223fb208ac58f0e761e0408a901e8207043c0818aca823f032c7b54115822a4d8205ad02f23dd029699580b5014a3664052933f1cf21324223845f1cea12147408261267639f205ac265014b4cac9a381b9016a02940c780b50372029408f80c91a71047e26481d1088e111453d845f0942000408f813902a23aa2052c4c90382367c69593091b0e36a412280a4838313242ca83a303d208146a68447088a29ec1e8845f06e612840008eb10c960bb41f48afb03822a9a102c4c90b2a074403f8139088e111453d845f094200040a88e9507a2192c1768afb1d7d04e62648fc9088e111453d81391d4906e60dc834b06621324223844508fe121426481ff081e113c9bd41b9a67e02d40dc80b5267e3a5a0ffd26d0c9611cc23f82c683c307440c49157097902960528da683b30e1451d41d5a80a3bea0e9c36d22b902d69a380b483871714207413b864a04ea05ad32b016906ee0658d88836f031c721417f818e34fa0bac0cb02e7031c71e415187ea440c8f9414994f649b48c6813988a6000408fc47f05fd044e0638cb8821b49b48c6845f08924d72085c3751c8502d68eb80b501cf032c0638d88816b02d40b681e90992032c063926d08be039c7238e491a7e173c0e88c7a81cf031c065820d03f239141148109022a2af2071c44901463dd205fc1eb0b121ca205ac2c1267e02d40b680bf0a9a037e264926d018311fc06f40b5816a05b405fd1d70ab102d69a391ad26564d94936858908fe02d429d917905f902d6936847f231a12842a6859522e2171416389a10b4e192c34a81cb03c2086c21586f7065a160412d829e814b16240e8820f02b901fe0e8852880d70fbc88a405d9cf2154c740404f9d0a155475040299d1a155c75a4023804600e4014855500d6013c74985d91d09013e01c806b040e008c0148553052e01d4150804f00fe017412f82a91d5e176474a406b804600a42aa8151004601d403f8029007a00e49fe85530f6e3fe403580a500ba0aa491480e2814b029474a406ba4520302014c29d00ea008c02e803900fe00f4014806b021a4ff40a287b90ede3f2c3c18fcf0f6e1ebc7fc810b044e02d407380bf0226074408f81c70932057205fc2f705ae02fa073c0170326039c17b406b821a4ff40a2806a82470dac17740e786de048c8ed8ec4817f383c75b8245241102d670d8ecd048a05fc16b920880d71edc0e180bf1d6a01ac1b8819305020a6a035c06b03b100a614e807500724ff403a805d007201fc01e81490052051409c4029828a00a4767858b040900a60a2818b00523abc74a858b01cd00a60a2818b016a0984914858b1d760dac01491a30e5d052601c8145007a01fc03a8173029105169f281450bb23b3a0b9d3fd03161edc7e58ff91f9e05cc0ea8ea082e74ff410a835b0411052601c807527fa00f403f8173028a00e403f803d00ea05241a5820a82e707fc7674149a7fa48a474a4139844e05ca091c36f22bd04362ab815081833a7412f8e96816b062c7508e9702ea0dac38e87670f720cd40ac83a7049102968cf8587245101fe02e807e807301740118075007a043403f8123014a00e42aa81508073043403f803901e6030405a85d71d5a0bcc66c40398b1e008409c80390292047e2c785431fd61cf43db87af0042044c0e8811f2021052622d930907f212d40068ff307de335201cc1390b1e150c39e8ea907de3fcc25a844708be11fc82680df1b3e3aac11f80388273163c2a18feb0e7a1edc3d78ff900423a540608e9f022647ec70540a58696062c0528e951d3a09442678365043d029609c80a50a8a174c0a4877d05a905262c78ea91d560fbc0f58217266e072c14a40a58b1e062c01082750e523f540f580a4827305242c7818b00421edc13a90ef1faa3fe407f826103a9048e03a802300ba00f4086807f024604e42aa85531d1104e60dd8075004600f402e810d00fe163c09181390f6e3fe42ab8e851d1a3a1c704823d262a04840138ccb07c642da091c18b0246154c752877d05e9048e091814981e605242eb82d91d59052607980c18bb6030474a41238b1e1edc7fc818b1faa09d409193af1c1e163c7e48483096a130c2218ff307d20d74254917106ee3832091ce951b3a09ac6a5410d836e04341b5858f0246074c2aa81491d19074e2c7836b0386099c0a4c3ef05dd048e086858f036e0dac1a5818b04be048c301825118ae31540e9829082470dac1a5812301e605240e9c22b046241aa0a4cea102ea1d9c88e80a28247163c1b582ef07e2062c010820521de3f5413080fe821b06dc2a281230aaa154c7448eb50b1e) (q (ReplayFast.packedGroup 6 0x29ec17a812c827312d415890fc8267000453d81f6825b161411740dd80520a8403f81391e8101fe24184470886131c24e84ad0259015609982a1042e01546ec8f7f1e424aec74e93e103d2077a02ac2170542075409980551b6236fc14292bb1a62065c0d24055842e0a8409980551dde3b4495d8e751dda45f40d34055842e0a840ea813300aa0ae40f7858500fe03742ea82fa81bb1ca40c4818b199a037474d407f8612175495d808f0a9e0a147bb807f1ae50c262c28fcb1f9e3eea17dd2bb1d410ae602a858525763a149f3829f83da474a02acf2709060a147518d7500fe01547bc83871a15085e1508133042e0a7c6db8f131db64aec10e8f10853f4d5c09d829f01964aec10e8e80853f4aec76e8291855e0a3e0f6917d0ea9085e15081d50266085c1478dff0bb20a1469a858d06190a3e0fa828f01964aec10e8ec6851f032c7464217854207540998217046a176414280831b3634bc0e893890da242aa11ac0cb1b59085e10b85850bb208be1579140842f0a8409981f7a57616240658e93046a3b3a046c58d011907d60658ec88273161409c41d58052075411e8ee483ab0a840998029047a3c747b88f6b1baa16140f792bb1ede175490a872907d2062c82f854f1ed104e62ec8f3b07fe487a099d33f026604e20dcc0cb1dc904b624184431f92130c95d812d08b904e6024800682670a849a380290046032c1488f1c81eb371405a8db280534aec0144083855e3ee2014c02902da04cc0418139016e03d40cb80f5045e37440648d8a83673f0416b419782524fa209cc08302720c7c07a858f00520e8c1008de31bd2379c6e88de50d4209840d9829f1bc10636130818c82df1cb439f807a81eb4aec07a802902da04ce2418fc9098e12748e2812d03764dd2096c59100ee1a3c0cb82b9026503d695d8083005204e407a941d02de3f2425a812d27c208020b7c16f1ea903d607a8083027200a48d2816fa2fa04b60f792670dce1e040968fbd1fba403207acfc9096a032473893d301ea080209cc48300260d6c223830907f104061ad848325ca417c080816f2552146c71380ea810700a404180cf027236c41d1823c827300a404180cf074600e406581b91dd1027e368901e81074aec04f8083027237746ef85d50b16120c7e49155088612d40fb8dd08273020c014808f0a8a153c0fa8329283a00a40c5833327c20fcc0f791ef266e47dc39685bd03963fac10b40838106023c2a79357025200a46c8818b051e1c9480a93af2356365a094c5d70bb23812041c029010604a478b832c8253062c919818b019248a409c80f58b1639b2041c0290696023c2a78083205604a40ea408381060bec07a409f8052023c2a9854f063e027ca0e87c10e4a0ce46eb8db103164cf219cc08f013e50742a78553063e00a40fa833306533bb477783291dd10cce13a802883eb3ddc7bc83291ee5027e0478553063e153c014809f1b220a3c0fa8dbb1b6e36e46de833304c2477a0fad0150e4a00a40c5815b047e46ac700409f8aa607d404f832c8667161c2c58f12865b03247e484b527a638a204fc18b027248a42c58fb3013e3ec20fac54f0aa6020c07a902b1e1604a678683f303de04a47fd40f582da150c1288feb09063f2422184b50892499c0fa80f506b63e1a147d3d90f82162c6ff413b819238b2080c48306b605bc24e828f02760402194c3f313450c967bd85d11efd0c8e7bc85d11ee90c862ec85d31c050c7e06b82f8863707b493143198906110c7e491c306b60b9a0fac1f51fe50c5e6b185d51ac903660c9837101b10c3e7ac85d51eb500a61508028861b0abc8b140298052046e7178e8480534aec065834b011e3f2425a8d9b0052046c9e943099856114c21083b2860f4d2c6df42ff847e4822104c2091eb10bf62eb85d31c01085e10b85a685f7175c2ec8fae85f30be42e885cf1f090be67c085d51f05085e1dd821683770d6c0dd41979f92403494981970cf50bde78c835b19dd0bd62eb85d91e990bb622982ec8423084486142ef87a2100a173c48307850b8e1e882e285bb4a041ee41198952046216bc58d240d0b462858c36859f0f4420d42c98b2250c2161c3c907cd033e0a980ce85730a2c3af42a98b16161c7a5429d89060a72153c4bb056643f2150c483024d0a7e241854f053b4b94206905e8537163c87b408d85461f02012c025011a0d72067c0cf014a08f6065802282eb359c1378cfc828334fc1358e3c819f0294011817502820a6c05a80a5019e0a6c05a817f04d605ca067c0cf02fe09bc063836b031632e401086dd0e3a1d9c7fe8159066a0cdc0e583bb0bc208f214dc0a50046031c0c584cf1c8905060528141004505d60ba80a500460a5e0638e4482eb029401180b5028207ac80d81d1018e05d214acd6904de33fa0bace3f1a7e05d4241826b1972110c71e8449012504be7e484c309064e140974141828206da148c0a50513033c011428187020d72133cd6d04de340a12fc18b1fa9094691991c6847b4104723422d8f7208b47e8417584de34fa0a0c175014a008c05a823d0416032c0638e4504d634fc0e884cf070606240a08cb882eb094405281750045094611e80a50046094406580c704be099c06380cb1c89099e10a836d1971097e06380cb016a09bc69f82b91c890946052820b004509266b591fb1ed9) (ReplayFast.packedGroup 6 0x3efc25e4091a2ba150a041c00d0b260f4417082ed069101de8d191e080cf164c0238199058e0ed2020c2e5082d00de224918c80671764914402f83ba4ca40d6925a805b07440e3402583d2488200ac483002a00b4012840107360d7408c8442804b009403a8025041500b6017801509064aec0168032805f120c00a8401073a04ec1cd402587460094198804100cd00961d180252576120c01b802f283a01dc8aa82f9264a020c003801300463f2c3c1846b246e3f341dd83e906f2108203bc03700ed020e2418015012e10842298442805f00dc01780252576120c86b91552266035c2c780cb01223b1c0418ece81231ee47de823b246a0892047c1eb0365010600a8483257600bc0b683a3006700947e4844315ee470c1ae813718b2403407d8033144609ca01bc35b2576009401b8e951eb23d6c1538f54806f0d6c86b402f80820cc403b801504de010415084830746110c2248447096a4aec01281e7063a0c5c100402d89064d0c9a28015006e001c017802d0a62026c075403789064d0c9a28015012e026407580370a6101061d1802500820c6403340778746019e01284831f92110c16891c280830d6c00b82a123260bda012c0150906110c0978449267e01dc95d808f012201d40508041019e06e401280f31f36346c033809281e700542418077267e110c224808f012204bc050804100ea033c0dc802501e6032c0e08aa51a0103ce7cc8f9d04863462020c483267e024403b808f002a4aec0938443089204bc0508f391e7e3cec79e85cf25aa1da49a0804119e9028603a80cb1ea102460478015012202848f380250b1e03cc24184430892111c25a807725760c7407e82010b9e35fc64f82431b0503f66c08d7d04863272079c4830886112422384b5024e4aec18e820101e63582050c091011e03f40208077019e163c2418015088604bc2248447096a4aec9ba91c509520804077835d04b60fa49b087811f7a04142e78f0b014233aa082cf0f1e12057c67440fd8b1e120c2218449024e01dc95d8041040203f42e78f451dba33ec84182451c7103f699f84830046049c0638e3681e7173c6b140918122023c00a8483088604bc2248447096a049c03b92bb01e603f42c7802526ea1c648e2835d01de0fa412d93610f021e0c7de81050f763e2c8848d10820b343c7c4815f1f1903f624180152576049c221812f011e111c25a8f2b1e5e3cb42c485cf26ea3fcc38c810481e703cc0678ee081e73b4c7958f2f1e5a3ca42c49209048a38c2048c08f002a120c221812f024e01dc95d821723ce0094048858f0906110c2248447096a4aec100831d225d02468c9858f01963ab40798ccf031a3a9a020c0150906110c097812725764dd497780fd070a03ac1ae8135012209cc1468040804b00542418443025e002c0039375070a0092047c0150906110c22384c3011e151422a917114fa0d7421b8431283d085e99f823c83ef15c42d541ef8026001a0f3c2a91e7616147a041df8b1e16347b841d9878207449e741d5a71e1a4c07c41bb8446496a0d3c1ad053100a62e78d06802b00a400a848324da4aec0d38dab1b5a36746d38fc9096a0abc87e41a7802a039a0b2c5cf1bb504ee1ae84c503b1005695d81a7054204ec00a8483028a06ec7518ea11d0a3a740f4858d04421ca490a8fc504b6060c1f481cb01de0d7414c81650962079a0ddc1bb03aa3b1c0968ece83ab50cc10e901527123b220ddce911d260a4474641a7a576032c2b7813b0542032c0d381e921e2032c09d846a834f3c8479382b3051d04ee99f80288273363c6ea411f84663dba080c5d50bae3dc2014c029027e00a407ac0cb00e9037678e80c91c65036e2c685891f4101762eb80dc802b005408f8015020200a402e80db01ea37d400a92bb1be617546f78dc51be216143e0901506b632ac91a8dd480bb005408f81390052017409d4139802a047c09c41018a9e040209cc139019e0054241835b020245542a2844308ae114c51282e7065e1084216842928c904ee95d8f048273005408f813900524aec79f80db81b6005209cc01500ba047e1b982c304ee3f2206ec5cf1ed9036e2ab810080bb008c02e80db0052047a06dc5d50b0a0a7a03fc2b301b501760118029084e06ec00a40558492390200ac02900aa017403f80151ba901fe02e8055005201fc00a8f6a80ff01fc02a80158002005203fc05d257600a47b78ee5053a153c2ab8f6900fe3c740c58f7103de1614874405d80aa000402e80dd002b023c2a283b709821314241849d238a050c53c801507f60a0206ec029016b0324731405d80aa4aec000802900ba02d46d98dbb14f636f404783b70272366205ac05d00aa4aec00080b514f6065c06e800114f64aec09d8e05011e16142a787b71bf23fe40c593af1b2d04ee000813b011e0edc25a90fd0562063a09dc00114f608d206ec0dd25760a846e640dd81ba0004150808f076e04e46cd40dd800229ec1508dce816b00a46c7405d80aa02d406e81a7069604ec04780cb00b904ee0008a7b0bae09843a0813a834f069c95d82a11db9069e0d380010542023c1db81391ce5069e0008a7b05423b7a06ed2bb00523c142eb829d0aae479476b40b581ba02d40f792bb026617642c287410e5209840c580cb011e153c7604133819613c206ec05501ba0a8409992bb0002))))) (q (q (q (ReplayFast.packedGroup 6 0x7640fb80df040217642c682af2282061c66a420199b63b240978589028a061a0fbc0c903ee386c1578e150452117c8aa8e0c83ef03240a48e0c806f50fc8728037066d0766065819303b2032470b823f0ba607dc0648e1b0b1a0abc8a08e1483ef0d2c2ca84c924da4634160929b08be03e422485510d0643942f783550e7a1f920ecc0c91c1a032416a823f0292386c2c6815b079a34e20eac58d2341071e0e991f48367032c11d41a987e23f320c9c01502c70504093415ba34207448024141802a094a09ec015024f081474b41218b220fcc0f682310396159c97e873b07761f2410d941e822f004457a40df8582155406f40e38aaa0b02046c15d0c6a1c74224876f22d500ae010802b04fa0202035c447024e1112010c08d002a058c010858f1eca3b8c0ad83a300d633fc14a826f0046038c7a781250b9e3d8c051844903b238fa071c0151dc60bcc0a08f6280d7008400a81631eca3b8c0ad808d074601ac2e78f6301c63d3c09580a31ebe40cc011844908aa38fc06081930fea076426381cb260a35a2071c2d902b501ae046801502c600842c7815b024204ac7af402180d609bc010816302b602341d1803d0046083c0718d6f1eaa07440958f7306d6045c72240e384de083c1f780e31ace046409580a3027a35b2071c3ef0a82083c09580e30b9e3d640d48f7681c7083c1f7812b02e60f043bf826301c5053e2e78f7c823335cc2e78d7080d70234010816302b60e8c01e806b0256008c08c804b018212d414b83ef26c2053c3c085cf0ede071a0a7c01526c21e043b781431a0e099c0a68cfc828740cc1a94119823234147aa8d6f1ee60f040e89080823304640e881431a06080467e414387de04dc88c8f528233325409b8d6680d700f4046802102c6056c1d1806b0b9e15bc011406ba3b201ac0e882d91a0e3dec1f7812b22323dd2035cd6f02e235c2010c08d004209bc0b1815b041e163c09585430ed2053c0a1806a804300840b1808d02b600f409580c102320752010c163011a056c01e91d90b1e0b6409581d500423f5415b931482b7058c00a81b302b63d9c2ea8f6482b7058c0d9808d05f207dc0ad826f05e64f8410585d51eee3d641008d7284173de46ba8f5b04030f04131415b82c6056a0fbc16303664fac04683a303be15440fb826f00be4f841f782010baa35cc1178f58840335d41178f5a83ef058c0d9815b85f202341d193e102b607dc2ea8d09026e3d620fbcd0b026e3d6a090c0151dc61f04392819302423f546b491d902c203647a740219ada008464a414f9ee635bc0a78f5483ab3dcc0108d04836702340b181b3002a3d8400a8f651ece0a9c74b41b3811a0e8c0b181b3004612ec03582968367058c04683a308d6008a0d4c36b1fdd05f60648e5a811b02341448163811a08f20adc22708b62bd42a8816303524a6415e86990c0217e416d824b067a07da046d32b011905067b08f651c7e35a42e7820a81db16240ea408d8366176c18f803d0b26011c00a80eb01da02347b28f7d1f0a3d64750858525aa074c15987c11a121b44004802d1ae502360758047002a02342a883b7096a1304262806708e6110c2248141002a163412e8ff902b6057490481d11c863d4c13380b91ebd056e2ed8245093243f472241419efe3d9c7ad8f790b124d3a046c0eb0b26011c00a82010b1a0054023859301d608040a08f610732023412490fc82831f0436887b71ff2150c0ad82451c160acc0168141001234fa0adc04700f205740ad81d1030605f40f192211d2a074c07f4141848a176c0238b3703a60502100cf7f1ece3d6c2c492d527120a8c0e9820081db03b40fac0c901963862076c03d0366176c18f804701da15441db84c1098a019c2398443089207d42c680c905fe032c70941f583ea032417f8e6a81db03b409942538192032c70740ed847e16343db8ff902b6060c0be81e301d907d62c481f4849312d49858d68836700f42c98047002a03ac12481b3063e3d5c74f82531f063d8c7e5854303a60acc7e78d07005a00246b8424983660922129c5890b1a3ec2124c0cb05a906ce2c98047036603da075c04705e203aa121c10104863dba11ac14508d6175411a4243820217647d342358ade3a82119c58f0b123daa117c2a3078226ca110c31502f508761678743143105de0e88176842f16247aa40db8b1e036a105c245262901be1f7806e8403342c0048d7483cf074485541d58b1a3dfa0b1c55102c5071e684939f1eb1070613681f3062106f686d87cf0751045e08b83c1057d06e61b5858723c241cc03541b5878240620d1c099034506ce1db84c1098a057c033409186da02420d1d1cb259a0b8c203840e831b1dd43c3876b06a1061e1b6917281ab0f049d8402b890a09c406a802b01e5057e22a935e8297044408781b4828712d4060413b86d60852095c551009903f6242933501aa04ac18580fc826f0db410a40c18b22111c22280c103a901be35085d5097601ba097c485266a4c4c95e812a824f117c129407387ea01ca01ec2650079046625a806a820b164c07b40fda142068a07dd3b50ee2043c0a540f38aaa09c424292e080df0acc03740eb81320f448e581bd05c6101c0a183a106820e341ac844281af174418440a187ea061a04dc3f525d902661e88411078a10148e5407786d601dc3a34097a03e) (ReplayFast.packedGroup 6 0xfbc80c81bd21be0d9404d8d08848f09742258764847f03246648cbf03ca330a061c0c9018508f611180db030d08ee64680c9192908c668580c91991088e111822f836608b665c80c71999088e11180378b1a08b401b80c71d4508b62c681328447088c0488001008e08a688380e6844708b406480cb012207a40238d86843b3e447ad85d11ead086e6ba8d31004a352a06cc36d01b2506419a4219863e07640f6807284233d8c2e88f668417341c2e88d0a840b469c68240fd81fa4892014c0291a1108067be85cf1ef507ee1e0836b20ee44447f841c78ed23fac0e341f781663d420f6c3c10599078e0df801a82df05bc1f791f083c3285c0b7417d82fa3d820efd107231d07561f88466838f0f048b487ca816705bc39e8feb016501a688380bf00d106de2c481b6838316240f5822c837f1b4480a807a82974054368814b097906de7e587b91f9e3ef403d41ab844606fa039cfa500e503162a680c4834734040f08d6a832f062421e4173a02a12f20b2c16f07de1cf47f583a920e20d4a0acd1071ba5053685580748297447c891413b802a071a019c58d0065037e86b80de823f04d40e0405d80ba047a01cc0a5007104b617a93e682530c849fd4121a41a000a088c02b000500860108002821f054c00140c58b0e0312083c2af0931040e1f88ff281fb405400d40f787e2048a071c0150132164c0d183d100020d24201840705d901be2c7858d1a39017e50c84070439006e3b58246800700f4001801b00be038c07b80810036038c02f8ddf0326000c07b8dd51bba008c0378dd881ef03f46ef858d032e3f2c7e78d9d0b1a0acc01681f681cf039c6ce40e3847a059402f801b000604a49b687c10da2002406580f680bf040c00d819300be374408380e31baa3764095813b1bad041e00d81030326017c07d8dd506964a4402685511bae37646ee8dd10372173c0a68dda8207040c11e40f9888e111407c84492785040e02f82c10aaa03ee26480c081ef34ac0ea8dac813b163c72040378b1a392a00dc0370006064c1a580f7025a4a440fe8023018e041c12c80fb0aa206aca1e809d060a078c0fd82190af615f41b28393221a4ed42248111021e040c5fa84e90036110a07dc23306964a4407d8f731ed23de40f6921a820f08cc0c9834b252204ac0838f731ed2077c090812f1eea173c7bb410786d644341a984490ee211140838e4081f70dac88684490886111422f84b51fca04bc07d412d81ee00dc00180170326164c004878f02b203b40b68173029604b20b9c0ed1d3a3dfc6b782b3025e07449f0906c82970dac1fa8fd3029605962aa81048297052c0a2415982564634936844908be0dd474d81c31ee5055e0db8e9a82870a5c74e412d82ae35b207bc03700be037a04dc5bd260100de11e81930006050c06580c9013600dc70a409b8b26175c07b85551c3100de004801702da00dc04d812d08be07449368d4682af074404d414380be435a04dc56702ae440439d873906d61f247fc809b02ba056413f821081bf05cc74a405f8006050c06f805f05e6376c9fd85cf14423772089c1651bb9017e0a180df0006003402f82e103260d2c0898dd51bb24a449e88feb00463f341078dde83ef002469841d99ae217446ba40df8326000c0ec8143069607dc06f802283ef0b8402f800d0225037e06382f31c8e04bc06f41df8d9e39020ecc1d90286000c0c9800d0046083c0ef80c7231639020ecc00300be064c006834b038f0b84089418f8196063a0d4cd9502b905de2c7918a82b7032c143414383260d2c001800d00be0b8411e8113829202643d1838f07a2087418984ed0d3a0bbc19582dc821747fc71e40918b26024207dc24322e501ce7b685d11ee1013e2ec8e6e806f0fd440292d4800700dc0c9816d00063674666802300e63a540868ea31d3a1a6c027810480e73a740ad8d9c8007039c0018037032601cc08980fb03be042c0bb8f550102050a0bbc0c707ea070c22f8443276638f2085cd0b02163fac040921d1a1103ee08980c71972391409580fa8227031c720858f0425042e68081a91a1501ce0978193006e000c06380990216044c039836d0296050e076814282970fd40e191a3221901ce1628f5b1eb201cc7aa4143a7c2061a085d43f24da463422f8449021638f2001c00301cd023609b8f7a8007000c01b8193018e391406381c308be111c25a8e4102960c6a001c0e7006e064c1a58003018e050c9a380451c7a02342c991cf26160f642868e4b0b1a0acc30f8e432462029a0a1c193006e000c089814302ee164c0e3878f1ade074404681d91ef216343eb41d9a5064e3486741c7858a3d6c6b3808d0b1a458a0bbc34b24da463422f8449025640cc0bb907907d207fa0bbcf5302ee359a0a1c5930f1e03ee0f683f5069640cc07d8142838707b41fa822906ae043c37440a78386169a001c193006e044c06380031a7e029c0e881571c89056e1a5814908a2068a0abc3f503da055c2b340df8b9e392206cc583030d023609782f8806f064c1a580df0196008c650808d006e36b42ec858d0132164c6cf878f01b2369201bcca1287e13246d293091b0e367c9eb9069006d023665080231b5208fc2e9808d1b5a16340ad8d2b0b260f340228d9f038e369a046cda9047e13240a4930b1b3e462469581d10119037e11e81930196)) (q (ReplayFast.packedGroup 6 0x26c0b6802f0126035c032800f01b6016c2ec823f010a027c0e08e66813f0dac7e9915f07e2364a04ed1e70125026e00d809300ca003c71f8e431c7a02ec00d8e4481270054002801b1c7e34fc01d809309ae285471e81cb07820e0c72240938036027471f8d3f1c8602fc0fd8e3c810b396415791e71b16027c042405b9cb2397c73580bb1cd9006e00a809b0126032402d809b00ca3d44994818300363da40d88d011ed647a439691e70e7a4a449cf401ba3ce006c0b98dd48137032404d40d78b221a3c961932903ba03442d2824d035503462c8868f2652077498385a5035a1732059c5910d1e474499481dd0376169204dc163013602cc02d409b82c6016c04d80d104de163c06c40d1a3ce03442c780d702ae03f40f480e681a305b47a982b519fa07546e840b3a84202cc02d91e72652060c94880d1041a06340b98dd881a3329c0688d0481b3003c073814b0109035e68180f7194d02ce04d80de810b0fc43ba8787010a413204dc06500b5024e0648f5c80b7032405f805b1ad23d747a780931ece026c1e0802f0b1e038487c409b8a82016c05f8d691eba3d3c0498f67005e00ec00580b10146112418e84b526924b74181808f83ae093c04740938782162c1668f650baa45b202dc133019200ec00580d700b6024c1e081e10135024e01d800b0125016e06b802f0166016c05184490efe031c1f78e9c80b702cc01d800b01ae0f04076802f00b60362076c1e127c1036606c8f7303ca3de206cc36b042a026a059c03b001602cc6b740d7817e3d546b3803b0016035a05fc0b7005d02c60d7917e8137031c74e406f80da3762027c27d1b1100be01785f30076002c002804f1c8e39142c481bf0f8201bc2e88e4a809f00bc2f9803b013606f401785f30076031c00280ed040e013a04dc00b09ae04ea03dc58d1d4501be72385cf23ae392201ac035200d01a60638206809f002c88387b91f963ef47e780c700f601ba01ac453078a0f4c0cc92d1074202c4205402f805e03d409f402f809e163c04d800f006a4ca40c1826f00d24ca496181af04aa0b7c0ad9329036200ba01ac04f002a163c04d800f006a4b0c9948183035e06c412a82df017e09bc0ac802f0b1e03140ef93390f6e0dac6c481311bb503166e882c5012d02fe9619329035e095416f81b1001e02fc017c02f23a102fe00a821d064a0c8c10880bb86d605ba01ac0150069013e04d816d009e4b0c99481dd0b2247448ca8293230209542b580ba809f026c06292c326520a4c12a82df030601940ee80150b1e032402780bf0196150c6618e531d6a1da406c40c5a652060c032858f018a1f0408c901523d2391208cc0c7017e3a7206acd0b19fe079468240c5802a082c192821d041a0842027c5d3009d026e04d8005027d026e00a809b0076001400580c501aa049c06bc16503c20f040fb40d58136031406a80050b22163c06b8201023204947aa4119841e00ea06bc0bd1ee503560028f610136031401d80050b1e083c0fd8f54818b00ec00580050b2235a40628d6d1ade06dc05e8118818b002c6b7816502de0dac6b3409b8076001406a80d7027a026c00581b68137001472280050076031406a80d70b1e031c1178ea30782026c11c413d8b1e04f206bc4d702ad0356062803b000a163c06b80d5027b086410e40d58b1e04f471f80d51c7904f609e8f6303023d3a09ec0d5045d035e005814302ca3d9c7b180d71d2d031601d800b000a0764049c1b71add017e0498d7480a30f4402f834924b20142061c3db03ae014204dc44b0ba243e2047c2bd03ae069a002c0150009016e50a81b100b50016002808f0bae07d48eb809a811f00ec005823a80b702f42cc92e6800b005401d8005041e001401d800b0192032c70d8e0f0b1a016c14191071b0d016e002803b0016016c03a4005802a435c002803b00160324065825301860314047807524da117c3a38e12818700ec00282530196032450a81cb018503162c48e148187002c047807504fa49b46c3845f02a23852037c27d1b4d001606180df0076002c0648253000a06dc7364005819200ec00582af00de0314002800b1f72398c13e8d92818b16341e081b72762399a037c2af0b1a00ec9188a14807700ec11681b30077005401d813d029204f403781270026031409f406f807601bc86b8149047908fe99c8d8c847b01bc86b80130477032406580751c1e023e0598e14807701bc01d80df01c6004c13e403b807601bc04780df027e049c062c1650285023e037801301bd00ee037803b21ae032c06480751c1e016e0b28e148077032403780131c9e393472c8e5300b6023c01d82d704c2394439d80c51cad08e672380c71d3d08be0638e94827b037c037c06f027a0054037825284471214120406f80de08ba0f6ccb9018e0ab2037c06f01861072086cd751ad6024e0f28d6e80df0db403785410126043411185410bae03240658e1903da01d2049c09300dd088e03584b51fe204fa099c0c700e9024e1b6809b00d604cc0638e4b0ba217547238e49249612140a18239089207ac0498e428267081c0a2924b090a050c11c844903d6024c169409b8bb204ca037c22f00de026c1118233030d088e19881bd89924c4c060409b830e16242c7810d016901be111823d047601bc11f8d0b197234041e093b11a06091c6838d0503d6) (q (ReplayFast.packedGroup 6 0x1b601287b680d300940e240679e46032471b406381d6038a02fc025030d01661758203214900c60128542805b009483140038b22000c81b868f01a2023c0cf802f02420c9c018802d0441015e049808e80ab063c07340538aaa0162025c013000e0194024403f802a4de4038803f00da014c09c403f80a6012c00a805700be01540319291004a000c01f8123194e4a5c6eb406380ae175c46e405f9be6175c6ea405580ae015402f85d71bb205c46e8405f9bce05c46fe405780ae012a02cc0af01e5015e3b6800280ab0bf40894053809616540a4929b01f5012e03d8306806f009403b402f833e50e2012c02f006e07fc1f4918d0892052400a80250b12012c9cd817c8097469410b403384d200ca022c28b28e900ee79380c91c750096012807b006d00960128111004a00bc01d8589040900ee022819f011e4804005803b02f600c401b4045833e002c0b4927d0be650dc021c12104a900be2c7802e80774afc019c26d03ad00be1198589016900b654a80ac804b16242c78f3b0b1a3d2c00a814909923ccc7958447088a117c22483751e86087c060401783160624692401180661634004c01502c6004402780171f963f3c067816d004a00bc01d804501220024016403b9f963f3c067821b03a206948948dd8805f0094008804f002e3f2c7e780cf00f2011c048802f009609bc07f94151a0900be008804f004a005c023809100f200bc0e88056805f3f140a14025809e005c7e58fcf019e00bc01d86cf1ee2009403a403b80de3752017c011009e005c0678187005e01e406780050046031c0218fcb1f9e033c83690ab211e00ec7b8404383a2043200bc017009e0044021804500120152021c043000a008c06380e7022a3902021c0170022013c029804304de0156067814303da06248f4872d0b26074a029c0cf000a008c063826f00364fb2017c26f01aa340200bc02f009e033c72585d51c92005c20e82bb0d9a062c242808b1c8500be0278011002e107406381d1019e051492581470892055c1b5941a805b0aac68592211999005e027801100aa00bc029802d0396005c0228593239e0f64985861f0a1a029c0ab4053802e0114048826f0459005e7e58fcf019e005c01681d1043500b63db8ff9225206a200bc053002e033c03c87b71ff23f2c7e7805703a200b40ae810708d9015e69f80c701fd015602780cf00d2392c2e88e46805f004402780570f6e3fe42a18769000a05b412b802f00aa39047b691ff24be02e4122818306ca3404a2492911ed607f40fc81eb174501560088057009e00bc3dc800500460454073826f00aa06241b686dc80ab013c06780d4805f1edc7fc8055005e1ee47de8fcb1f9e150c7f586eb0e7a07a489483f1020649ec8c3901f226a12f439881cf039a021c26884fd06d20d9c17482791852309c3b0402f8f6e3fe42a186e300b200bc01d4059819e017a02bc04f019e01cc1038057022a04a418f826f0035015e02780cf0432004201dc7b71ff23f2c7e785431fd61b8c0e88fd51fea0f0402b8059075600b48a1815d030a0fac055810909aa0b2c386811c805f07441e0805901a60572008c00502da004401e802f056a00ec03180cf058a3f42031c005007a033c18780631ea6062c062403b805e001401e80cf007500be0338089000a00f4017811705e635a40cb8cfe8113019c002803d005e022413a8f5f03d205844db81d11ad24a3c8938cfe8113033c7b385d10baa3d8c3be8f6480cf022404c80050112004401e8067005e0f341e8827502ae42140294089800a00f401780890426045c17981a2811300440178067000a00f404481e902da095c0fc81fd25222e8a044c1e92252055439440678022019c002803d019e038a033c02f000a004401e80cf00ce07a4002803d019e05b412b8073064a0fc40f281f903fa392c7c182451745019e22d82130202492c7b7402f81ce0046017801101be026498491550a16116c002803d019e132c113824b22f2139c2fc86010c8a00d63bc81c8802300bc002801104123b847ab87c10e4a00d40ba8189021500d60028ee123f638f2008c02f01120a0c0278067002200d2033c005014a019a044c02f000a013c067831f011209bc011817f03a2097c0ab90850776150c83686e3056611e2044c04f04d6033c033c31f00a71f04392805303a2450c1154053800a3254029899e805f00bc06f8283078a492c1ea845300cd00be017807b819e013e002803c805f00bc01dcf511e9e3d6c0f28f54805f09ac002803d004605fc92584852626470c28880f104b602240a1401ba4964c4c1ea91c2800b006c2f98015000a01ec71f802f0076023c005801b013a392404d8e0b0016392c72280a1009d0276017801b013238f40318e4503c6390a03dc02f00f6006c01d808f01371324049d34906064b72047c00b0162023a03dc01b0076002c04980c704fa051403d8228812f041426493490c4649b2049c01b0126018c01d800b02c6055c0f181428127006c017809901bd021668485d51a15016e94a8f768037006c02d80f51c81016e00a805b01260774994802f010a47442b582c8810b006c02d80850126077450a93290306019406d809b23ce17640e082af012e364a04dce5f1cb239b41068cc8810b006c04981dd00b62854994818300ca38fc71e8cb9041a391202dc01b013a) (ReplayFast.packedGroup 5 0x1400e932b24da00fc000845f1d0a3c840e18092803b001406e800119de3c8409b80928033164402690570d1e007c10f809701664c4c00c81db006619ec818944506020072019c68f0d5e185c0eb824d0bf5007e05184550d1e01842c8804d20ae00548b8930701f6030421f8019003e1564512859100fa0f1a00fd037006603bc0ca801e80eb067c00840038016001c0cf876d0022000a026c03d0102033c03a8111009a492c98991d7089212d404e80dc809b02040678111011201840af80c122e2132402680dc8113044403a8081019e02248b280fb01b90226067806b00cd020608880cf232d01d603a803c80ef0004004404d81461124347804d002a156406085c5096a26841dd807680eb033c0888075268e42240114075819e009a039c26f1abd01ae2e985cf1e490116004803b0ba2019a008c16724ee05a4019817b00220254022403988ae114c1ea86b3065e047c0614035833e066c0ce801323a20fe460f817902d604d4074401183e207cc15e400f8aaa4a8a000c00f0282004400280c90196382401c803503424a5ca1f93a3000203cc65990d7028a024201cc0cb0192003c0a0803921ae0dac01b85d900d6132470d40398282032c064800f002200147048013029200e413e8e1b1c32361c34d8e14801f050400880050192032c03a8e09010238642eb800f00e6037c05b8e1701123fac04791b51c29023e1dd91c106ca457c70a40739c2601d400a8073011e0f048f38d38801f05040658075019200440028e0903424a5c9d1800f1966435c69c836d036a385201cc08104fa04ba008c0cb0046032401e81111c1200e470d82af002200d42c980bd1c3209847f48e1481270054052408f806a058c03a8d8707e2023a036c06d20b901a605080dc80a3004c0284039800a00e201ac15701960892016cf5f1ec635a47b28f4f1eba03942e783c1005900865108020803316a42d2843324c9005e00b915508fe11cc8bc83db065d005e8aa845b06824c2484e877d002e0e2400c84e725a617e401a8600802f1df404c80170ca6089a00bc01708b6492c05b8020802f0b6400b80151e6e026406e81711e95005e0028017019e00f200bc77d012601a405382f31992005c69487271a15029e034845b227e08c2049c069000a0bcc6764069809e00240c4809280b301a485580cd00b102960048f1a80db3fe403640258292018a004c02500110246012809081430094367409f804a45ca04ec0250639026e0128ff081270094128408f804a3f4a045c0251fa9022601291f8810f0094836407b804a476a03cc0250ffd01de0128fe280e700949d84071804a1f02037c0250f79)))) (q (q (ReplayFast.packedGroup 4 0x1c418386d104de357c0f380228013000400a8013002e000c0498045001200940348306802b00940098003002e0014000800901ba33bc0338c6d18d600ec022826b002a3c946af81d104f6022c03680870da206441528058800f004c00340158006018c00d4013800a054c015810e800b001400a80f30006005c00281110026068402881ef00ca09640248011033a00e40544015800a005c00f803c800f00040494005809e0052001c005007a000c00280210292008c0679088800b001c00280158002046a003c591206e000c00981490096001c01a80108007013400c80150006007e0cf932900165134017927d003e010a00ac04d000a005426484b5004e006406f800101ba3c7c790809306d60fbc04d93611abe1e04137876f189600fa00ac04d004e164482b801526261562013c01901be164402680050256087ca10943b046e00a4033806b00de1efc07c80311fd6001425a84c901ba1f2c013402980320134a10821f0256037c00280a300ae03ec22484b501ba0274013401f801601d200cc0190992007c060401d99de017c0494019803e006406f8591009a005400e9037000200b4014805d00be3402016cf651ebe3d8c01680e5280201ea014c03300c200a468281b91a05018609b814f00bd00ce0468d06803f037c2c8804d2536) (ReplayFast.packedGroup 3 0x1409b81110006002400782348013000c0798242800b001406f400780ee00140a9811100023c6400380710da2000c01d801d1e423a1403f90ab060e07440394007800e054c0888001000604b41118044800f00140a9811100023c640018f1f06d6001c0968f210012357c0e89101060e003439f8769038e43ac19b80dd077611242c98040801b0744001803b21563a12004c00502a604440008003000e04b47908f191e3e0dac9258449066e1d9c3b78c4b060e09bc677939b07d20fbc8e780dc800f00140a9811100023c7c01b8f18800b004c00180770076005c03385d1000a002404180dd000e00340a9800102ee)) (q (ReplayFast.packedGroup 2 0x1c404386d10ace0154a1b908f22ca05347b8400d8222002490081cb033e02bc2aa800b289a4a5c002800300b60dac880801100a900260018009001a03cc042400d80060024685800d1a020fbc14d8ccc801b000c0048d0b0222164c0078d090d361a8402a8047199a0acc03c84b515350026002836d013e) (q (ReplayFast.packedGroup 1 0x444004800500a64f82002c111000a0024005805f1a09002e0019201039601c47bf86d121563a72004c0050222000c004819f2402002c99481cb001a) (ReplayFast.packedGroup 0 0x1930002001c027811b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31288 : (runProg 6 (evenMask 217) (s31288,get4 s31288 0) p31288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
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
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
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
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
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
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h67 h74 h75 h77 h85 h89 h105 h114 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s31288 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3870,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1203 32),Z4859,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2016,Z5772,Z2016,Z2016⟩,⟨(R (R Z2997 u114 114) u121 121),Z7170,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z320,Z4162,Z320,Z320⟩,⟨(R u32 Z1425 32),Z5014,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2229 105),Z6547,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨(R Z3157 u121 121),(R Z7409 u77 77),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R Z617 u74 74),Z4430,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1601 96),Z5273,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2407 48),(R Z6831 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3436,(R Z7542 u119 119),Z3436,Z3436⟩⟩,⟨⟨(R Z988 u67 67),Z4726,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1851,Z5464,Z1851,Z1851⟩,⟨(R Z2680 u114 114),(R Z7031 u119 119),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3663,(R Z7730 u89 89),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3886,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1244 96),Z4912,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),Z6029,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3035,(R Z7205 u74 74),Z3035,Z3035⟩⟩,⟨⟨(R Z349 u67 67),Z4230,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1466,Z5067,Z1466,Z1466⟩,⟨(R u112 Z2269 112),(R Z6733 u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3222,(R (R Z7442 u77 77) u89 89),Z3222,Z3222⟩⟩,⟨⟨Z697,Z4498,Z697,Z697⟩,⟨(R u32 Z1642 32),Z5339,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2457 48),Z6871,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3493,(R (R Z7584 u89 89) u119 119),Z3493,Z3493⟩⟩,⟨⟨Z1019,Z4747,Z1019,Z1019⟩,⟨Z1870,Z5512,Z1870,Z1870⟩,⟨(R u118 Z2780 118),(R Z7073 u77 77),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3719,(R Z7814 u119 119),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4034,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1317,Z4941,Z1317,Z1317⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R Z6221 u74 74),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z3088,(R (R Z7240 u74 74) u89 89),Z3088,Z3088⟩⟩,⟨⟨Z403,Z4294,Z403,Z403⟩,⟨(R u32 Z1520 32),Z5113,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u105 Z2326 105),(R Z6758 u74 74),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7477 u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4562,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5378,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u49 Z2499 49),(R Z6907 u74 74),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3525,Z7611,Z3525,Z3525⟩⟩,⟨⟨Z1041,Z4789,Z1041,Z1041⟩,⟨Z1931,Z5571,Z1931,Z1931⟩,⟨Z2865,Z7097,Z2865,Z2865⟩,Z3774⟩⟩,⟨⟨⟨Z281,Z4098,Z281,Z281⟩,⟨Z1375,Z4968,Z1375,Z1375⟩,⟨Z2197,(R Z6357 u89 89),Z2197,Z2197⟩,⟨Z3118,(R Z7266 u74 74),Z3118,Z3118⟩⟩,⟨⟨(R u75 Z544 75),Z4366,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1559 96),Z5179,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),Z6796,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3359,(R Z7512 u89 89),Z3359,Z3359⟩⟩,⟨⟨Z926,Z4642,Z926,Z926⟩,⟨(R (R Z1815 u67 67) u97 97),Z5413,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2647,Z6968,Z2647,Z2647⟩,⟨Z3619,(R (R Z7701 u89 89) u119 119),Z3619,Z3619⟩⟩,⟨⟨(R Z1142 u85 85),Z4814,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u118 Z1967 118),Z5637,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2956,Z7131,Z2956,Z2956⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1212 32),Z4866,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2025,Z5800,Z2025,Z2025⟩,⟨Z3009,(R (R Z7189 u74 74) u77 77),Z3009,Z3009⟩⟩,⟨⟨Z328,Z4182,Z328,Z328⟩,⟨(R u32 Z1432 32),Z5020,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2234 75),(R Z6613 u119 119),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3181,(R Z7414 u77 77),Z3181,Z3181⟩⟩,⟨⟨(R u9 Z624 9),Z4446,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1605 96),Z5308,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2411 48),(R Z6837 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3452,Z7554,Z3452,Z3452⟩⟩,⟨⟨Z992,Z4735,Z992,Z992⟩,⟨Z1856,Z5473,Z1856,Z1856⟩,⟨(R u49 (R u21 Z2694 21) 49),(R (R Z7042 u74 74) u89 89),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3672,Z7756,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z180,Z3986,Z180,Z180⟩,⟨(R u9 Z1257 9),Z4917,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u112 Z2058 112),(R Z6059 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3047 u121 121),(R (R Z7211 u74 74) u119 119),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z377,Z4246,Z377,Z377⟩,⟨(R u21 Z1480 21),Z5079,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2279 112),Z6739,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3235,(R (R Z7449 u77 77) u119 119),Z3235,Z3235⟩⟩,⟨⟨(R Z721 u77 77),Z4514,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1648 96),Z5346,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2464 48),Z6883,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3500,Z7591,Z3500,Z3500⟩⟩,⟨⟨Z1024,Z4755,Z1024,Z1024⟩,⟨(R (R Z1894 u5 5) u33 33),Z5522,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z7079 u77 77),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,⟨Z3758,(R Z7837 u119 119),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4050,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1330,Z4946,Z1330,Z1330⟩,⟨Z2136,(R (R Z6307 u77 77) u89 89),Z2136,Z2136⟩,⟨Z3099,(R (R Z7246 u74 74) u89 89),Z3099,Z3099⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4310,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u32 Z1530 32),Z5136,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u105 Z2338 105),(R Z6763 u74 74),(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7485 u77 77) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4578,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1763 u97 97) u114 114),Z5383,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u113 Z2517 113),(R Z6933 u77 77),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3566,(R Z7628 u119 119),Z3566,Z3566⟩⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z4793,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z1951,Z5591,Z1951,Z1951⟩,⟨(R u118 Z2882 118),(R Z7103 u119 119),(R u118 Z2882 118),(R u118 Z2882 118)⟩,Z3820⟩⟩,⟨⟨⟨Z289,Z4114,Z289,Z289⟩,⟨(R u75 Z1394 75),Z4972,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R (R Z2212 u11 11) u41 41),Z6377,(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3127,(R Z7280 u74 74),Z3127,Z3127⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4382,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1573 32),Z5194,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),Z6803,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3385,(R (R Z7518 u89 89) u119 119),Z3385,Z3385⟩⟩,⟨⟨(R Z933 u114 114),Z4666,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1820,Z5424,Z1820,Z1820⟩,⟨Z2659,(R Z6983 u89 89),Z2659,Z2659⟩,⟨Z3639,(R Z7706 u89 89),Z3639,Z3639⟩⟩,⟨⟨(R u21 Z1160 21),Z4822,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1977,Z5679,Z1977,Z1977⟩,⟨Z2965,Z7136,Z2965,Z2965⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1221 32),Z4887,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2029 u119 119),Z5848,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z3021 u51 51),(R (R Z7194 u74 74) u77 77),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z335,Z4198,Z335,Z335⟩,⟨(R u96 Z1446 96),Z5052,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),Z6717,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3191,(R Z7421 u77 77),Z3191,Z3191⟩⟩,⟨⟨(R u9 Z631 9),Z4462,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1624,Z5320,Z1624,Z1624⟩,⟨(R u112 Z2431 112),Z6846,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3460,(R Z7562 u119 119),Z3460,Z3460⟩⟩,⟨⟨Z1003,Z4739,Z1003,Z1003⟩,⟨Z1860,Z5477,Z1860,Z1860⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z7047 u74 74),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3684,Z7767,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z184,Z4002,Z184,Z184⟩,⟨(R u9 Z1270 9),Z4926,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u112 Z2067 112),Z6131,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3054,(R Z7217 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z383,Z4262,Z383,Z383⟩,⟨Z1485,Z5086,Z1485,Z1485⟩,⟨(R u112 Z2286 112),Z6745,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3256,(R Z7453 u77 77),Z3256,Z3256⟩⟩,⟨⟨Z748,Z4530,Z748,Z748⟩,⟨Z1712,Z5356,Z1712,Z1712⟩,⟨(R u48 Z2471 48),(R Z6890 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3509,Z7599,Z3509,Z3509⟩⟩,⟨⟨Z1031,Z4768,Z1031,Z1031⟩,⟨(R Z1918 u97 97),Z5547,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2795,(R Z7084 u89 89),Z2795,Z2795⟩,⟨Z3762,(R Z7850 u119 119),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z263,Z4066,Z263,Z263⟩,⟨(R (R Z1354 u74 74) u89 89),Z4953,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2162,(R Z6315 u77 77),Z2162,Z2162⟩,⟨Z3104,(R Z7251 u74 74),Z3104,Z3104⟩⟩,⟨⟨(R u9 Z463 9),Z4326,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u32 Z1535 32),Z5155,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2350 48),(R Z6784 u77 77),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3328,(R Z7490 u89 89),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4606,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5390,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2605 113),(R Z6940 u77 77),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3579,(R Z7689 u89 89),Z3579,Z3579⟩⟩,⟨⟨(R u21 Z1101 21),Z4800,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u118 Z1956 118),Z5608,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u49 Z2898 49),(R Z7118 u89 89),(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3825⟩⟩,⟨⟨⟨Z296,Z4130,Z296,Z296⟩,⟨(R u75 Z1406 75),Z4981,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u105 Z2218 105),Z6411,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3141,(R Z7292 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4398,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1577 32),Z5206,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2388 112),Z6808,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3394,Z7525,Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4682,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1834,Z5433,Z1834,Z1834⟩,⟨Z2671,(R Z6989 u89 89),Z2671,Z2671⟩,⟨Z3645,(R Z7711 u89 89),Z3645,Z3645⟩⟩,⟨⟨Z1180,Z4829,Z1180,Z1180⟩,⟨Z1990,Z5692,Z1990,Z1990⟩,⟨Z2984,(R Z7148 u119 119),Z2984,Z2984⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨Z158,Z3882,Z158,Z158⟩,⟨(R u96 Z1236 96),Z4906,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),Z5975,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3031,(R (R Z7200 u74 74) u77 77),Z3031,Z3031⟩⟩,⟨⟨Z342,Z4214,Z342,Z342⟩,⟨(R u96 Z1456 96),Z5059,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),Z6722,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u118 Z3202 118),(R (R Z7436 u77 77) u89 89),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z688,Z4482,Z688,Z688⟩,⟨(R u32 Z1637 32),Z5330,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2435 112),Z6860,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3467,(R Z7578 u89 89),Z3467,Z3467⟩⟩,⟨⟨Z1015,Z4743,Z1015,Z1015⟩,⟨Z1866,Z5489,Z1866,Z1866⟩,⟨(R u118 Z2764 118),(R Z7068 u77 77),(R u118 Z2764 118),(R u118 Z2764 118)⟩,⟨Z3712,Z7805,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4018,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1309,Z4932,Z1309,Z1309⟩,⟨(R u112 Z2074 112),(R (R Z6190 u74 74) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3080,(R Z7225 u74 74),Z3080,Z3080⟩⟩,⟨⟨Z391,Z4278,Z391,Z391⟩,⟨(R (R Z1514 u85 85) u89 89),Z5095,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2310,(R (R Z6753 u74 74) u89 89),Z2310,Z2310⟩,⟨(R Z3262 u119 119),(R Z7459 u77 77),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z770,Z4546,Z770,Z770⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5373,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2477 112),(R (R Z6902 u74 74) u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3517,Z7606,Z3517,Z3517⟩⟩,⟨⟨Z1037,Z4773,Z1037,Z1037⟩,⟨(R Z1923 u97 97),Z5558,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2810 u51 51),Z7092,(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3767⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4082,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1358 u74 74) u89 89),Z4959,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u105 Z2168 105),(R Z6345 u77 77),(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨Z3111,(R Z7256 u74 74),Z3111,Z3111⟩⟩,⟨⟨Z471,Z4346,Z471,Z471⟩,⟨(R u96 Z1549 96),Z5165,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2360 48),(R Z6791 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3339,Z7495,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4626,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1796,Z5398,Z1796,Z1796⟩,⟨(R Z2626 u119 119),(R Z6945 u77 77),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3615,(R Z7695 u89 89),Z3615,Z3615⟩⟩,⟨⟨(R u118 Z1137 118),Z4806,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1960 118),Z5616,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u49 Z2911 49),(R (R Z7124 u89 89) u119 119),(R u49 Z2911 49),(R u49 Z2911 49)⟩,Z3829⟩⟩,⟨⟨⟨Z300,Z4146,Z300,Z300⟩,⟨(R u32 Z1418 32),Z5002,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u75 Z2225 75),(R Z6501 u89 89),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3152 u121 121),(R Z7402 u77 77),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z591,Z4414,Z591,Z591⟩,⟨(R u32 Z1581 32),Z5214,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2401,(R Z6814 u119 119),Z2401,Z2401⟩,⟨Z3405,Z7531,Z3405,Z3405⟩⟩,⟨⟨Z971,Z4702,Z971,Z971⟩,⟨Z1846,Z5444,Z1846,Z1846⟩,⟨(R Z2675 u114 114),Z7014,(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3656,(R Z7722 u89 89),Z3656,Z3656⟩⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z4839,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2002,Z5754,Z2002,Z2002⟩,⟨(R (R Z2993 u114 114) u121 121),Z7161,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3871,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1206 32),Z4861,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2018,Z5773,Z2018,Z2018⟩,⟨Z2999,Z7171,Z2999,Z2999⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4166,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),Z5015,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 (R u75 Z2230 75) 105),(R Z6553 u119 119),(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,⟨Z3158,(R Z7410 u77 77),Z3158,Z3158⟩⟩,⟨⟨(R u9 Z619 9),Z4434,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1602 96),Z5275,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2408 48),(R Z6833 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3437,Z7543,Z3437,Z3437⟩⟩,⟨⟨Z989,Z4730,Z989,Z989⟩,⟨Z1852,Z5466,Z1852,Z1852⟩,⟨Z2681,(R Z7032 u119 119),Z2681,Z2681⟩,⟨Z3665,(R Z7731 u89 89),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3974,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1245 96),Z4913,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),(R Z6035 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3042,(R Z7206 u74 74),Z3042,Z3042⟩⟩,⟨⟨(R Z351 u67 67),Z4234,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u21 Z1471 21),Z5069,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u112 Z2273 112),Z6734,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3226,(R (R Z7443 u77 77) u89 89),Z3226,Z3226⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4502,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1643 96),Z5342,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2458 48),Z6872,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3495,(R Z7585 u89 89),Z3495,Z3495⟩⟩,⟨⟨Z1021,Z4749,Z1021,Z1021⟩,⟨Z1871,Z5513,Z1871,Z1871⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z7074 u77 77),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,⟨Z3733,Z7815,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4038,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1324,Z4942,Z1324,Z1324⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R Z6223 u74 74),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨Z3092,(R (R Z7242 u74 74) u89 89),Z3092,Z3092⟩⟩,⟨⟨Z404,Z4298,Z404,Z404⟩,⟨(R u32 Z1521 32),Z5117,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u105 Z2327 105),(R (R Z6760 u74 74) u119 119),(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7478 u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4566,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1760 u97 97),Z5380,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R Z6913 u74 74) u119 119),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3528,(R Z7619 u119 119),Z3528,Z3528⟩⟩,⟨⟨(R u21 Z1044 21),Z4790,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1937,Z5582,Z1937,Z1937⟩,⟨(R Z2866 u54 54),Z7098,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3793⟩⟩,⟨⟨⟨Z282,Z4102,Z282,Z282⟩,⟨Z1382,Z4969,Z1382,Z1382⟩,⟨Z2206,Z6361,Z2206,Z2206⟩,⟨Z3120,(R (R Z7268 u74 74) u119 119),Z3120,Z3120⟩⟩,⟨⟨(R u75 Z545 75),Z4370,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1560 96),Z5188,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2375 112),Z6797,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3378,(R Z7513 u89 89),Z3378,Z3378⟩⟩,⟨⟨Z930,Z4646,Z930,Z930⟩,⟨(R (R Z1817 u67 67) u97 97),Z5417,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2648,Z6969,Z2648,Z2648⟩,⟨Z3620,(R Z7702 u89 89),Z3620,Z3620⟩⟩,⟨⟨Z1148,Z4816,Z1148,Z1148⟩,⟨(R u118 Z1969 118),Z5663,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2958,(R Z7133 u119 119),Z2958,Z2958⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1215 32),Z4867,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2026 u119 119),Z5801,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3012,(R (R (R Z7191 u74 74) u77 77) u89 89),Z3012,Z3012⟩⟩,⟨⟨Z329,Z4186,Z329,Z329⟩,⟨(R u96 Z1440 96),Z5028,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2242,Z6617,Z2242,Z2242⟩,⟨(R Z3182 u54 54),(R Z7417 u77 77),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u9 Z625 9),Z4450,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1606 96),Z5314,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2428 112),(R Z6838 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3454,Z7555,Z3454,Z3454⟩⟩,⟨⟨Z993,Z4736,Z993,Z993⟩,⟨Z1857,Z5474,Z1857,Z1857⟩,⟨(R u49 Z2698 49),(R Z7043 u74 74),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3675,Z7757,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z181,Z3990,Z181,Z181⟩,⟨(R u9 Z1264 9),Z4922,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u112 Z2061 112),Z6061,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3049 u121 121),(R Z7212 u74 74),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z378,Z4250,Z378,Z378⟩,⟨(R u21 Z1481 21),Z5080,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2280 112),Z6740,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3236,(R Z7450 u77 77),Z3236,Z3236⟩⟩,⟨⟨(R Z723 u74 74),Z4518,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1649 96),Z5351,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2465 48),(R Z6886 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3501,(R Z7593 u119 119),Z3501,Z3501⟩⟩,⟨⟨Z1025,Z4761,Z1025,Z1025⟩,⟨(R (R Z1896 u5 5) u33 33),Z5523,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z7080 u77 77),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,⟨Z3759,(R Z7838 u119 119),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z247,Z4054,Z247,Z247⟩,⟨Z1333,Z4948,Z1333,Z1333⟩,⟨Z2156,(R (R Z6308 u77 77) u89 89),Z2156,Z2156⟩,⟨Z3100,(R (R Z7247 u74 74) u89 89),Z3100,Z3100⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4314,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1531 32),Z5140,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2345 u77 77),(R Z6780 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3320,(R Z7486 u77 77),Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4582,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,Z5384,Z1765,Z1765⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),(R (R Z6935 u77 77) u89 89),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121)⟩,⟨Z3569,(R Z7629 u119 119),Z3569,Z3569⟩⟩,⟨⟨Z1095,Z4795,Z1095,Z1095⟩,⟨(R u118 Z1953 118),Z5592,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2885,Z7104,Z2885,Z2885⟩,Z3821⟩⟩,⟨⟨⟨Z293,Z4118,Z293,Z293⟩,⟨(R u75 Z1396 75),Z4975,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R (R Z2213 u11 11) u41 41),(R Z6405 u89 89),(R (R Z2213 u11 11) u41 41),(R (R Z2213 u11 11) u41 41)⟩,⟨Z3131,(R Z7282 u74 74),Z3131,Z3131⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4386,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1574 32),Z5198,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),Z6804,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3388,(R Z7519 u89 89),Z3388,Z3388⟩⟩,⟨⟨(R Z934 u114 114),Z4670,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1821,Z5430,Z1821,Z1821⟩,⟨Z2661,(R Z6984 u89 89),Z2661,Z2661⟩,⟨Z3641,(R (R Z7708 u89 89) u119 119),Z3641,Z3641⟩⟩,⟨⟨(R u21 Z1161 21),Z4825,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1978,Z5685,Z1978,Z1978⟩,⟨(R Z2968 u50 50),(R Z7141 u119 119),(R Z2968 u50 50),(R Z2968 u50 50)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1229 96),Z4899,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2030,Z5871,Z2030,Z2030⟩,⟨(R Z3023 u51 51),(R (R Z7196 u74 74) u77 77),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z336,Z4202,Z336,Z336⟩,⟨(R u96 Z1450 96),Z5056,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),Z6718,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u118 Z3192 118),(R Z7422 u77 77),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z634,Z4466,Z634,Z634⟩,⟨(R u32 Z1630 32),Z5321,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2432 112),Z6850,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3462,(R Z7563 u119 119),Z3462,Z3462⟩⟩,⟨⟨Z1005,Z4740,Z1005,Z1005⟩,⟨Z1863,Z5480,Z1863,Z1863⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z7049 u74 74) u119 119),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3707,(R Z7783 u119 119),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z185,Z4006,Z185,Z185⟩,⟨(R u9 Z1273 9),Z4928,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u112 Z2070 112),(R Z6153 u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3075,(R Z7219 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z385,Z4266,Z385,Z385⟩,⟨(R u21 Z1486 21),Z5088,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2287 112),(R (R Z6749 u74 74) u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3258 u119 119),(R Z7455 u77 77),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z749 u11 11),Z4534,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1723,Z5359,Z1723,Z1723⟩,⟨(R u112 Z2472 112),Z6895,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3510,(R Z7601 u119 119),Z3510,Z3510⟩⟩,⟨⟨Z1034,Z4769,Z1034,Z1034⟩,⟨(R Z1919 u97 97),Z5549,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2796,Z7087,Z2796,Z2796⟩,⟨Z3763,(R Z7851 u119 119),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z267,Z4070,Z267,Z267⟩,⟨(R Z1355 u89 89),Z4956,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u105 Z2164 105),(R Z6317 u77 77),(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3105,(R (R Z7253 u74 74) u119 119),Z3105,Z3105⟩⟩,⟨⟨(R u9 Z465 9),Z4330,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1546 96),Z5158,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2351 48),(R Z6787 u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3333,Z7491,Z3333,Z3333⟩⟩,⟨⟨Z883,Z4610,Z883,Z883⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5393,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2615 113),(R (R Z6942 u77 77) u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3591,(R Z7691 u89 89),Z3591,Z3591⟩⟩,⟨⟨Z1112,Z4801,Z1112,Z1112⟩,⟨Z1957,Z5609,Z1957,Z1957⟩,⟨(R u49 Z2902 49),(R Z7119 u89 89),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3826⟩⟩,⟨⟨⟨Z297,Z4134,Z297,Z297⟩,⟨(R Z1408 u89 89),Z4982,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u105 (R u75 Z2219 75) 105),Z6425,(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,⟨Z3145,(R Z7398 u77 77),Z3145,Z3145⟩⟩,⟨⟨Z565,Z4402,Z565,Z565⟩,⟨(R u32 Z1578 32),Z5211,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),Z6809,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3395,(R Z7527 u119 119),Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4686,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1840,Z5434,Z1840,Z1840⟩,⟨Z2672,(R Z6990 u89 89),Z2672,Z2672⟩,⟨Z3649,(R (R Z7719 u89 89) u119 119),Z3649,Z3649⟩⟩,⟨⟨Z1191,Z4831,Z1191,Z1191⟩,⟨Z1993,Z5703,Z1993,Z1993⟩,⟨Z2985,Z7150,Z2985,Z2985⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨Z159,Z3883,Z159,Z159⟩,⟨(R u96 Z1238 96),Z4907,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z5977,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3032,(R (R Z7201 u74 74) u77 77),Z3032,Z3032⟩⟩,⟨⟨Z346,Z4218,Z346,Z346⟩,⟨(R u96 Z1457 96),Z5063,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),Z6725,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u118 Z3204 118),(R (R Z7438 u77 77) u89 89),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z692,Z4486,Z692,Z692⟩,⟨(R u32 Z1638 32),Z5331,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2436 112),Z6861,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3488,(R Z7579 u89 89),Z3488,Z3488⟩⟩,⟨⟨Z1016,Z4744,Z1016,Z1016⟩,⟨Z1867,Z5493,Z1867,Z1867⟩,⟨(R u118 Z2774 118),(R Z7069 u77 77),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3713,Z7806,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4022,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1312,Z4934,Z1312,Z1312⟩,⟨(R u112 Z2076 112),(R (R Z6192 u74 74) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3081,(R Z7226 u74 74),Z3081,Z3081⟩⟩,⟨⟨Z392,Z4282,Z392,Z392⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5108,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2315,(R Z6754 u74 74),Z2315,Z2315⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7460 u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z774 u77 77),Z4550,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1749,Z5374,Z1749,Z1749⟩,⟨(R u112 Z2478 112),(R Z6903 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3519,(R Z7608 u119 119),Z3519,Z3519⟩⟩,⟨⟨Z1038,Z4775,Z1038,Z1038⟩,⟨Z1924,Z5564,Z1924,Z1924⟩,⟨(R Z2813 u51 51),Z7093,(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3769⟩⟩,⟨⟨⟨Z275,Z4086,Z275,Z275⟩,⟨Z1360,Z4960,Z1360,Z1360⟩,⟨(R u105 Z2170 105),(R Z6347 u77 77),(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨Z3112,(R (R Z7261 u74 74) u119 119),Z3112,Z3112⟩⟩,⟨⟨Z472,Z4354,Z472,Z472⟩,⟨(R u96 Z1556 96),Z5168,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2361 48),(R Z6792 u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3351,(R Z7497 u119 119),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4630,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1797,Z5399,Z1797,Z1797⟩,⟨Z2628,(R Z6948 u89 89),Z2628,Z2628⟩,⟨Z3616,(R Z7696 u89 89),Z3616,Z3616⟩⟩,⟨⟨(R u118 Z1139 118),Z4807,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1962 118),Z5618,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2946,(R Z7125 u89 89),Z2946,Z2946⟩,Z3830⟩⟩,⟨⟨⟨Z308,Z4150,Z308,Z308⟩,⟨(R u32 Z1419 32),Z5004,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 Z2226 105),(R Z6521 u89 89),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R Z3153 u121 121),(R Z7405 u77 77),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u75 Z599 75),Z4418,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1582 32),Z5216,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2403 48),Z6816,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3432,Z7533,Z3432,Z3432⟩⟩,⟨⟨(R Z983 u67 67),Z4710,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨Z1847,Z5445,Z1847,Z1847⟩,⟨(R Z2676 u114 114),(R Z7023 u119 119),(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3658,(R (R Z7727 u89 89) u119 119),Z3658,Z3658⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z4840,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2004,Z5760,Z2004,Z2004⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7167 u119 119),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3872,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1209 32),Z4862,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2021,Z5778,Z2021,Z2021⟩,⟨Z3005,Z7172,Z3005,Z3005⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4170,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1430 32),Z5017,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 (R u75 Z2231 75) 105),(R Z6555 u119 119),(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,⟨(R Z3179 u54 54),(R (R Z7412 u77 77) u89 89),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z621,Z4438,Z621,Z621⟩,⟨(R u96 Z1603 96),Z5277,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2409 48),(R (R Z6835 u89 89) u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3439,Z7544,Z3439,Z3439⟩⟩,⟨⟨Z990,Z4733,Z990,Z990⟩,⟨Z1853,Z5467,Z1853,Z1853⟩,⟨(R u49 Z2692 49),Z7034,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3668,(R Z7732 u89 89),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z178,Z3978,Z178,Z178⟩,⟨(R u96 Z1247 96),Z4915,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),(R Z6041 u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3044,(R Z7207 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R Z352 u67 67),Z4238,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u21 Z1475 21),Z5070,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u112 Z2274 112),Z6735,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3232,(R Z7444 u77 77),Z3232,Z3232⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4506,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1644 96),Z5343,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2459 48),Z6873,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3496,(R Z7586 u89 89),Z3496,Z3496⟩⟩,⟨⟨Z1022,Z4750,Z1022,Z1022⟩,⟨Z1873,Z5514,Z1873,Z1873⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z7076 u77 77),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,⟨Z3741,Z7816,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4042,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1327,Z4943,Z1327,Z1327⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R Z6293 u77 77),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨Z3093,(R (R (R Z7244 u74 74) u89 89) u119 119),Z3093,Z3093⟩⟩,⟨⟨Z405,Z4302,Z405,Z405⟩,⟨(R u32 Z1522 32),Z5118,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u105 Z2332 105),(R Z6761 u74 74),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7483 u77 77) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4570,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1761 u97 97) u114 114),Z5381,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u113 Z2511 113),(R Z6914 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3561,Z7621,Z3561,Z3561⟩⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z4791,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R Z1948 u54 54),Z5588,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2878 118),Z7099,(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z3794⟩⟩,⟨⟨⟨Z287,Z4106,Z287,Z287⟩,⟨(R Z1383 u11 11),Z4970,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R Z2210 u41 41),Z6363,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3121,(R Z7271 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R u75 Z548 75),Z4374,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1561 96),Z5189,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2376 112),Z6800,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3380,(R Z7514 u89 89),Z3380,Z3380⟩⟩,⟨⟨(R Z931 u114 114),Z4658,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1818,Z5421,Z1818,Z1818⟩,⟨(R (R Z2651 u50 50) u51 51),Z6970,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3632,(R Z7703 u89 89),Z3632,Z3632⟩⟩,⟨⟨(R u21 Z1151 21),Z4817,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u118 Z1970 118),Z5671,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2959,Z7134,Z2959,Z2959⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1218 32),Z4881,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2027 u119 119),Z5819,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3015,(R (R Z7192 u74 74) u77 77),Z3015,Z3015⟩⟩,⟨⟨Z330,Z4190,Z330,Z330⟩,⟨(R u96 Z1444 96),Z5032,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),(R Z6714 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3184 u54 54),(R (R Z7419 u77 77) u119 119),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z628,Z4454,Z628,Z628⟩,⟨(R u96 Z1607 96),Z5317,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2429 112),Z6842,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3455,Z7556,Z3455,Z3455⟩⟩,⟨⟨Z999,Z4737,Z999,Z999⟩,⟨Z1858,Z5475,Z1858,Z1858⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z7044 u74 74),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3680,(R Z7763 u119 119),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z182,Z3994,Z182,Z182⟩,⟨(R u9 Z1266 9),Z4923,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u112 Z2064 112),Z6063,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3051 u121 121),(R Z7214 u74 74),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z379,Z4254,Z379,Z379⟩,⟨(R u21 Z1483 21),Z5081,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2281 112),Z6742,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3249,(R Z7451 u77 77),Z3249,Z3249⟩⟩,⟨⟨Z724,Z4522,Z724,Z724⟩,⟨(R u96 Z1652 96),Z5353,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2467 48),Z6887,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3505,Z7594,Z3505,Z3505⟩⟩,⟨⟨Z1027,Z4764,Z1027,Z1027⟩,⟨(R (R Z1897 u5 5) u33 33),Z5525,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2789,(R Z7081 u77 77),Z2789,Z2789⟩,⟨Z3760,(R Z7839 u119 119),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z261,Z4058,Z261,Z261⟩,⟨Z1348,Z4950,Z1348,Z1348⟩,⟨(R Z2157 u41 41),(R Z6309 u77 77),(R Z2157 u41 41),(R Z2157 u41 41)⟩,⟨Z3101,(R Z7248 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R (R (R u9 Z429 9) u11 11) u41 41),Z4318,(R (R (R u9 Z429 9) u11 11) u41 41),(R (R (R u9 Z429 9) u11 11) u41 41)⟩,⟨(R u32 Z1532 32),Z5150,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2348,(R (R Z6782 u77 77) u89 89),Z2348,Z2348⟩,⟨Z3322,(R Z7487 u77 77),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4586,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1770,Z5385,Z1770,Z1770⟩,⟨(R u113 Z2603 113),(R Z6936 u77 77),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3572,Z7632,Z3572,Z3572⟩⟩,⟨⟨(R u21 Z1096 21),Z4798,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1954,Z5597,Z1954,Z1954⟩,⟨(R Z2891 u119 119),Z7105,(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3823⟩⟩,⟨⟨⟨Z294,Z4122,Z294,Z294⟩,⟨(R u75 Z1403 75),Z4977,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R Z2214 u11 11),(R Z6407 u89 89),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3134,(R (R Z7289 u74 74) u119 119),Z3134,Z3134⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4390,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1575 32),Z5201,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),Z6805,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3392,(R Z7520 u89 89),Z3392,Z3392⟩⟩,⟨⟨Z936,Z4674,Z936,Z936⟩,⟨Z1822,Z5431,Z1822,Z1822⟩,⟨Z2662,(R Z6986 u89 89),Z2662,Z2662⟩,⟨Z3642,(R Z7709 u89 89),Z3642,Z3642⟩⟩,⟨⟨(R u21 Z1164 21),Z4826,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1988,Z5689,Z1988,Z1988⟩,⟨(R Z2970 u50 50),Z7143,(R Z2970 u50 50),(R Z2970 u50 50)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3880,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u96 Z1232 96),Z4904,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2032 48),Z5955,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3025 u51 51),(R (R (R Z7198 u74 74) u77 77) u119 119),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z340,Z4206,Z340,Z340⟩,⟨(R u96 Z1451 96),Z5057,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2253 48),(R Z6720 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u118 Z3193 118),(R (R Z7434 u77 77) u89 89),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u9 Z637 9),Z4470,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1634 32),Z5326,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2433 112),(R Z6852 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3463,Z7565,Z3463,Z3463⟩⟩,⟨⟨Z1010,Z4741,Z1010,Z1010⟩,⟨Z1864,Z5481,Z1864,Z1864⟩,⟨(R u113 Z2724 113),(R Z7050 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3708,(R Z7792 u119 119),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z186,Z4010,Z186,Z186⟩,⟨(R Z1276 u17 17),Z4929,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u112 Z2071 112),(R (R Z6174 u74 74) u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3077,(R Z7221 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z386,Z4270,Z386,Z386⟩,⟨Z1489,Z5089,Z1489,Z1489⟩,⟨Z2295,(R Z6750 u74 74),Z2295,Z2295⟩,⟨Z3260,(R (R Z7457 u77 77) u119 119),Z3260,Z3260⟩⟩,⟨⟨(R u75 Z767 75),Z4538,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5361,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),(R Z6897 u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3514,Z7603,Z3514,Z3514⟩⟩,⟨⟨Z1035,Z4770,Z1035,Z1035⟩,⟨(R Z1920 u97 97),Z5550,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2797,Z7089,Z2797,Z2797⟩,⟨Z3764,Z7852,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4074,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R (R Z1356 u74 74) u89 89),Z4957,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u105 Z2165 105),(R (R Z6333 u77 77) u119 119),(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z3106,(R Z7254 u74 74),Z3106,Z3106⟩⟩,⟨⟨(R u9 Z466 9),Z4334,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1547 96),Z5163,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2352 48),(R (R Z6789 u77 77) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3335,Z7492,Z3335,Z3335⟩⟩,⟨⟨Z894,Z4614,Z894,Z894⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5395,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2616 113),(R Z6943 u77 77),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3613,(R (R Z7693 u89 89) u119 119),Z3613,Z3613⟩⟩,⟨⟨(R Z1121 u54 54),Z4803,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 Z1958 118),Z5610,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u49 Z2904 49),(R Z7120 u89 89),(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z3827⟩⟩,⟨⟨⟨Z298,Z4138,Z298,Z298⟩,⟨Z1413,Z4984,Z1413,Z1413⟩,⟨Z2223,(R Z6497 u89 89),Z2223,Z2223⟩,⟨Z3147,(R (R Z7400 u77 77) u89 89),Z3147,Z3147⟩⟩,⟨⟨(R Z588 u11 11),Z4406,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1579 32),Z5212,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2390 112),Z6810,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3397,Z7529,Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4690,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1843,Z5436,Z1843,Z1843⟩,⟨Z2673,(R Z6991 u89 89),Z2673,Z2673⟩,⟨Z3651,(R Z7720 u89 89),Z3651,Z3651⟩⟩,⟨⟨(R Z1195 u85 85),Z4832,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1996,Z5727,Z1996,Z1996⟩,⟨Z2988,Z7151,Z2988,Z2988⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨Z160,Z3884,Z160,Z160⟩,⟨(R u96 Z1241 96),Z4910,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),Z5991,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3033,(R Z7202 u74 74),Z3033,Z3033⟩⟩,⟨⟨(R Z347 u67 67),Z4222,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1458 96),Z5065,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),Z6728,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3207,(R (R (R Z7440 u77 77) u89 89) u119 119),Z3207,Z3207⟩⟩,⟨⟨Z694,Z4490,Z694,Z694⟩,⟨(R u32 Z1639 32),Z5333,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2437 112),Z6862,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3489,(R Z7580 u89 89),Z3489,Z3489⟩⟩,⟨⟨Z1017,Z4745,Z1017,Z1017⟩,⟨Z1868,Z5498,Z1868,Z1868⟩,⟨(R u118 Z2775 118),(R (R Z7071 u77 77) u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3715,(R Z7812 u119 119),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4026,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1315,Z4935,Z1315,Z1315⟩,⟨Z2079,(R Z6197 u74 74),Z2079,Z2079⟩,⟨Z3082,(R (R Z7238 u74 74) u89 89),Z3082,Z3082⟩⟩,⟨⟨Z398,Z4286,Z398,Z398⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5110,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R Z2316 u41 41),(R Z6755 u74 74),(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7467 u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z777,Z4554,Z777,Z777⟩,⟨Z1751,Z5375,Z1751,Z1751⟩,⟨(R u112 Z2481 112),(R Z6904 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3521,Z7609,Z3521,Z3521⟩⟩,⟨⟨Z1039,Z4785,Z1039,Z1039⟩,⟨Z1925,Z5568,Z1925,Z1925⟩,⟨Z2840,Z7094,Z2840,Z2840⟩,Z3771⟩⟩,⟨⟨⟨Z276,Z4090,Z276,Z276⟩,⟨Z1362,Z4961,Z1362,Z1362⟩,⟨(R Z2188 u74 74),Z6349,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3115,(R Z7262 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z475,Z4358,Z475,Z475⟩,⟨(R u96 Z1557 96),Z5174,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2362 48),Z6793,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3352,Z7499,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4634,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5401,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2645,Z6956,Z2645,Z2645⟩,⟨Z3617,(R Z7697 u89 89),Z3617,Z3617⟩⟩,⟨⟨(R u118 Z1140 118),Z4812,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1963,Z5620,Z1963,Z1963⟩,⟨Z2950,(R Z7126 u89 89),Z2950,Z2950⟩,Z3831⟩⟩,⟨⟨⟨Z309,Z4154,Z309,Z309⟩,⟨(R u32 Z1420 32),Z5006,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 Z2227 105),(R Z6529 u89 89),(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨(R Z3154 u121 121),(R (R Z7407 u77 77) u119 119),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u75 Z600 75),Z4422,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1599 96),Z5238,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),(R Z6829 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3433,Z7536,Z3433,Z3433⟩⟩,⟨⟨(R Z985 u67 67),Z4718,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z1848,Z5447,Z1848,Z1848⟩,⟨(R Z2677 u114 114),Z7024,(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3660,(R (R Z7728 u89 89) u119 119),Z3660,Z3660⟩⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z4842,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2007,Z5766,Z2007,Z2007⟩,⟨(R Z2995 u121 121),(R Z7168 u119 119),(R Z2995 u121 121),(R Z2995 u121 121)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),Z3873,(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97)⟩,⟨(R u32 Z1210 32),Z4864,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2024 u119 119),Z5784,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3006,(R (R Z7188 u74 74) u77 77),Z3006,Z3006⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4178,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1431 32),Z5019,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2233 75),Z6569,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R Z3180 u54 54),(R Z7413 u77 77),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z622,Z4442,Z622,Z622⟩,⟨(R u96 Z1604 96),Z5294,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2410 48),(R Z6836 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3451,(R Z7553 u119 119),Z3451,Z3451⟩⟩,⟨⟨Z991,Z4734,Z991,Z991⟩,⟨Z1854,Z5472,Z1854,Z1854⟩,⟨(R u49 Z2693 49),(R (R Z7038 u74 74) u77 77),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3670,(R Z7755 u119 119),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z179,Z3982,Z179,Z179⟩,⟨Z1255,Z4916,Z1255,Z1255⟩,⟨(R u48 Z2050 48),(R Z6057 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3046 u121 121),(R Z7209 u74 74),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z354,Z4242,Z354,Z354⟩,⟨(R u21 Z1477 21),Z5072,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2275 112),(R Z6737 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3234,(R Z7447 u77 77),Z3234,Z3234⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4510,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1645 96),Z5345,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2460 48),(R Z6878 u119 119),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3498,(R Z7587 u89 89),Z3498,Z3498⟩⟩,⟨⟨Z1023,Z4751,Z1023,Z1023⟩,⟨Z1874,Z5520,Z1874,Z1874⟩,⟨(R u118 (R Z2783 u114 114) 118),(R (R Z7078 u77 77) u119 119),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,⟨Z3756,Z7817,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4046,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1329,Z4945,Z1329,Z1329⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R Z6306 u77 77) u89 89),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨Z3094,(R (R Z7245 u74 74) u89 89),Z3094,Z3094⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4306,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1523 32),Z5134,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u105 Z2333 105),(R Z6762 u74 74),(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7484 u77 77) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4574,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1762 u97 97) u114 114),Z5382,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u113 Z2514 113),(R Z6916 u74 74),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3564,(R Z7627 u119 119),Z3564,Z3564⟩⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4792,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R Z1950 u54 54),Z5589,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2879 118),Z7101,(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3799⟩⟩,⟨⟨⟨Z288,Z4110,Z288,Z288⟩,⟨(R Z1385 u11 11),Z4971,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R (R Z2211 u11 11) u41 41),Z6365,(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,⟨Z3124,(R (R Z7279 u74 74) u119 119),Z3124,Z3124⟩⟩,⟨⟨(R u75 Z557 75),Z4378,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1572,Z5192,Z1572,Z1572⟩,⟨(R u112 Z2377 112),(R Z6802 u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3384,(R Z7516 u89 89),Z3384,Z3384⟩⟩,⟨⟨(R Z932 u114 114),Z4662,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1819,Z5422,Z1819,Z1819⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6982 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3633,(R Z7704 u89 89),Z3633,Z3633⟩⟩,⟨⟨(R u21 Z1159 21),Z4819,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1972,Z5673,Z1972,Z1972⟩,⟨Z2962,Z7135,Z2962,Z2962⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3877,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1219 32),Z4885,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2028 u119 119),Z5833,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3018,(R (R Z7193 u74 74) u77 77),Z3018,Z3018⟩⟩,⟨⟨Z334,Z4194,Z334,Z334⟩,⟨(R u96 Z1445 96),Z5043,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2247 48),(R Z6716 u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u118 Z3189 118),(R Z7420 u77 77),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u9 Z630 9),Z4458,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1608 96),Z5318,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2430 112),Z6845,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3456,(R Z7561 u119 119),Z3456,Z3456⟩⟩,⟨⟨Z1001,Z4738,Z1001,Z1001⟩,⟨Z1859,Z5476,Z1859,Z1859⟩,⟨(R u49 (R u21 Z2700 21) 49),(R Z7045 u74 74),(R u49 (R u21 Z2700 21) 49),(R u49 (R u21 Z2700 21) 49)⟩,⟨Z3683,(R Z7764 u119 119),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z183,Z3998,Z183,Z183⟩,⟨Z1267,Z4924,Z1267,Z1267⟩,⟨(R u112 Z2065 112),(R Z6111 u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3052,(R (R Z7216 u74 74) u89 89),Z3052,Z3052⟩⟩,⟨⟨Z380,Z4258,Z380,Z380⟩,⟨(R u21 Z1484 21),Z5082,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2285 112),(R Z6744 u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3250,(R Z7452 u77 77),Z3250,Z3250⟩⟩,⟨⟨(R Z747 u11 11),Z4526,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1658 96),Z5354,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2469 48),Z6888,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3506,Z7595,Z3506,Z3506⟩⟩,⟨⟨Z1029,Z4766,Z1029,Z1029⟩,⟨Z1899,Z5544,Z1899,Z1899⟩,⟨Z2791,Z7082,Z2791,Z2791⟩,⟨Z3761,Z7842,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z262,Z4062,Z262,Z262⟩,⟨Z1351,Z4951,Z1351,Z1351⟩,⟨(R Z2159 u41 41),(R Z6313 u77 77),(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3103,(R Z7249 u74 74),Z3103,Z3103⟩⟩,⟨⟨(R u9 Z462 9),Z4322,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨(R u32 Z1533 32),Z5153,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2349 48),(R Z6783 u77 77),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3326,(R Z7488 u77 77),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4590,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5389,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2604 113),(R Z6937 u77 77),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3578,(R Z7688 u89 89),Z3578,Z3578⟩⟩,⟨⟨(R u21 Z1100 21),Z4799,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1955,Z5607,Z1955,Z1955⟩,⟨(R u49 Z2895 49),Z7106,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3824⟩⟩,⟨⟨⟨Z295,Z4126,Z295,Z295⟩,⟨(R u75 Z1405 75),Z4980,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u105 Z2217 105),Z6409,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3135,(R Z7291 u74 74),Z3135,Z3135⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4394,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1576 32),Z5204,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2387 112),(R Z6807 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3393,(R Z7521 u89 89),Z3393,Z3393⟩⟩,⟨⟨Z941,Z4678,Z941,Z941⟩,⟨Z1828,Z5432,Z1828,Z1828⟩,⟨Z2663,(R (R Z6988 u89 89) u119 119),Z2663,Z2663⟩,⟨Z3644,(R Z7710 u89 89),Z3644,Z3644⟩⟩,⟨⟨Z1167,Z4828,Z1167,Z1167⟩,⟨Z1989,Z5691,Z1989,Z1989⟩,⟨(R Z2971 u50 50),Z7146,(R Z2971 u50 50),(R Z2971 u50 50)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R u96 Z1235 96),Z4905,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),Z5973,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3030,(R (R Z7199 u74 74) u77 77),Z3030,Z3030⟩⟩,⟨⟨Z341,Z4210,Z341,Z341⟩,⟨(R u96 Z1452 96),Z5058,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),Z6721,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u118 Z3201 118),(R (R Z7435 u77 77) u89 89),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z676,Z4474,Z676,Z676⟩,⟨(R u32 Z1636 32),Z5328,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2434 112),Z6857,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3465,Z7566,Z3465,Z3465⟩⟩,⟨⟨Z1014,Z4742,Z1014,Z1014⟩,⟨Z1865,Z5488,Z1865,Z1865⟩,⟨(R u118 Z2762 118),(R Z7051 u74 74),(R u118 Z2762 118),(R u118 Z2762 118)⟩,⟨Z3710,(R Z7804 u119 119),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z187,Z4014,Z187,Z187⟩,⟨Z1307,Z4930,Z1307,Z1307⟩,⟨(R u112 Z2073 112),(R (R Z6176 u74 74) u77 77),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3078,(R Z7224 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z389,Z4274,Z389,Z389⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5092,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2303,(R Z6751 u74 74),Z2303,Z2303⟩,⟨(R Z3261 u119 119),(R Z7458 u77 77),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u75 Z768 75),Z4542,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5362,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z6899,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3515,Z7604,Z3515,Z3515⟩⟩,⟨⟨Z1036,Z4771,Z1036,Z1036⟩,⟨(R Z1922 u97 97),Z5552,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2807,(R Z7091 u119 119),Z2807,Z2807⟩,Z3765⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4078,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1357 u74 74) u89 89),Z4958,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u105 Z2167 105),(R (R Z6335 u77 77) u119 119),(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3109,(R Z7255 u74 74),Z3109,Z3109⟩⟩,⟨⟨(R u9 Z469 9),Z4338,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1548 96),Z5164,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2359 48),(R Z6790 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3337,Z7493,Z3337,Z3337⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4622,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5397,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2617 113),(R Z6944 u77 77),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3614,(R Z7694 u89 89),Z3614,Z3614⟩⟩,⟨⟨(R u118 Z1134 118),Z4804,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1959,Z5611,Z1959,Z1959⟩,⟨(R u49 Z2908 49),(R Z7122 u89 89),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3828⟩⟩,⟨⟨⟨Z299,Z4142,Z299,Z299⟩,⟨(R u32 Z1414 32),Z4998,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2224 75),(R Z6499 u89 89),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3151,(R Z7401 u77 77),Z3151,Z3151⟩⟩,⟨⟨(R Z590 u11 11),Z4410,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1580 32),Z5213,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2399,Z6812,Z2399,Z2399⟩,⟨Z3399,Z7530,Z3399,Z3399⟩⟩,⟨⟨Z967,Z4698,Z967,Z967⟩,⟨Z1845,Z5442,Z1845,Z1845⟩,⟨Z2674,(R Z7005 u119 119),Z2674,Z2674⟩,⟨Z3654,(R Z7721 u89 89),Z3654,Z3654⟩⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z4837,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2001,Z5731,Z2001,Z2001⟩,⟨Z2991,(R Z7159 u119 119),Z2991,Z2991⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨Z161,Z3885,Z161,Z161⟩,⟨(R u96 Z1242 96),Z4911,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),Z6005,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3034,(R (R Z7204 u74 74) u89 89),Z3034,Z3034⟩⟩,⟨⟨(R Z348 u67 67),Z4226,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1463,Z5066,Z1463,Z1463⟩,⟨(R u48 Z2261 48),Z6729,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3211,(R (R Z7441 u77 77) u89 89),Z3211,Z3211⟩⟩,⟨⟨Z695,Z4494,Z695,Z695⟩,⟨(R u32 Z1640 32),Z5338,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2456 48),(R Z6870 u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3491,(R Z7582 u89 89),Z3491,Z3491⟩⟩,⟨⟨Z1018,Z4746,Z1018,Z1018⟩,⟨Z1869,Z5511,Z1869,Z1869⟩,⟨(R u118 Z2776 118),(R Z7072 u77 77),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3716,(R Z7813 u119 119),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4030,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1316,Z4937,Z1316,Z1316⟩,⟨(R u105 Z2110 105),(R Z6209 u74 74),(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3087,(R (R Z7239 u74 74) u89 89),Z3087,Z3087⟩⟩,⟨⟨Z401,Z4290,Z401,Z401⟩,⟨Z1519,Z5111,Z1519,Z1519⟩,⟨(R Z2318 u41 41),(R Z6756 u74 74),(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7475 u77 77) u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4558,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1756,Z5376,Z1756,Z1756⟩,⟨(R u112 Z2487 112),(R (R Z6906 u74 74) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3524,Z7610,Z3524,Z3524⟩⟩,⟨⟨Z1040,Z4786,Z1040,Z1040⟩,⟨Z1929,Z5570,Z1929,Z1929⟩,⟨(R Z2864 u54 54),(R Z7096 u89 89),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3773⟩⟩,⟨⟨⟨Z277,Z4094,Z277,Z277⟩,⟨Z1371,Z4965,Z1371,Z1371⟩,⟨Z2189,Z6351,Z2189,Z2189⟩,⟨Z3117,(R Z7264 u74 74),Z3117,Z3117⟩⟩,⟨⟨Z478,Z4362,Z478,Z478⟩,⟨(R u96 Z1558 96),Z5176,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2363 48),(R Z6795 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3357,Z7500,Z3357,Z3357⟩⟩,⟨⟨Z920,Z4638,Z920,Z920⟩,⟨(R (R Z1814 u67 67) u97 97),Z5402,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2646,(R Z6960 u89 89),Z2646,Z2646⟩,⟨Z3618,(R Z7699 u89 89),Z3618,Z3618⟩⟩,⟨⟨(R u118 Z1141 118),Z4813,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1966 118),Z5624,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2953,(R Z7127 u89 89),Z2953,Z2953⟩,Z3832⟩⟩,⟨⟨⟨Z310,Z4158,Z310,Z310⟩,⟨(R u32 Z1424 32),Z5012,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u105 (R u75 Z2228 75) 105),Z6535,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,⟨(R Z3156 u121 121),(R Z7408 u77 77),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u75 Z601 75),Z4426,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1600 96),Z5248,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2406 48),(R Z6830 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3434,Z7537,Z3434,Z3434⟩⟩,⟨⟨(R Z986 u67 67),Z4722,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨Z1850,Z5453,Z1850,Z1850⟩,⟨(R Z2678 u114 114),Z7025,(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3661,(R (R Z7729 u89 89) u119 119),Z3661,Z3661⟩⟩,⟨⟨Z1201,Z4848,Z1201,Z1201⟩,⟨Z2010,Z5770,Z2010,Z2010⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7169 u119 119),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z3869⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31288 ok31288)
