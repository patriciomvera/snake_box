import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s13136 : Store4 := (node (node (node (node (node (lf 40134926016521) (lf 44535523139655) (lf 3227941) (lf 137447141163022)) (node (lf 12215238823) (lf 5973401685) (lf 3285391) (lf 9224416963235979001894)) (node (lf 134153036562613) (lf 136904835670185) (lf 882780298318823432) (lf 1062964968028782642)) (node (lf 2105521) (lf 1144050661371822262) (lf 3355787276) (lf 1108013059601662026))) (node (node (lf 1187857) (lf 14027448521) (lf 3326259) (lf 1108015258624950286)) (node (lf 32438747504683) (lf 138003676356819) (lf 3383707) (lf 1062957271447273514)) (node (lf 12416639157) (lf 68726792478765) (lf 9127149576) (lf 1126035154961088562)) (node (lf 118211393167559) (lf 9372081034554964132026) (lf 135247849472012) (lf 135254024044626))) (node (node (lf 1261056277933719577) (lf 133605092925651) (lf 3162439) (lf 137447141163044)) (node (lf 15839232173) (lf 6376087583) (lf 8657453068) (lf 1044950569250865194)) (node (lf 4094074925) (lf 1153054011328954544) (lf 1062924286098489352) (lf 127556503011396)) (node (lf 128107132035271) (lf 2105599) (lf 1126008766681628684) (lf 128107132035271))) (node (node (lf 1319071) (lf 14564368581) (lf 3473761) (lf 891803990382428198)) (node (lf 11879653521) (lf 1810641) (lf 127552006717490) (lf 107757106135090)) (node (lf 12819292335) (lf 16577880275) (lf 129749619949580) (lf 115462009143366)) (node (lf 1486246157188972619) (lf 3293453) (lf 115454224138254) (lf 1486246157188972619)))) (node (node (node (lf 110512261243017) (lf 122059751022790) (lf 3162407) (lf 13153894414)) (node (lf 22542605918217) (lf 14564384981) (lf 3482023) (lf 107756703334442)) (node (lf 65424633258023) (lf 136355079848104) (lf 1098953083653832712) (lf 1126015363751493682)) (node (lf 178125984563269) (lf 66528440393833) (lf 115454224187404) (lf 1126029657402867786))) (node (node (lf 114361021759633) (lf 16174948557) (lf 3350935) (lf 891803990382395428)) (node (lf 1417261) (lf 6241869901) (lf 7600878308063751618604) (lf 1126007667169984554)) (node (lf 12416622761) (lf 13429788193594314407980) (lf 882780298319118344) (lf 108864805060676)) (node (lf 14362984647) (lf 114852675792889672658288700) (lf 945863679390810124) (lf 9224480037820018114642))) (node (node (lf 14698143901) (lf 133055538446547) (lf 3342663) (lf 13288128548)) (node (lf 25841409253391) (lf 14967070935) (lf 2105358) (lf 1108000964973576234)) (node (lf 12685107373) (lf 7852679251) (lf 8707809033486695284744) (lf 9224434994127162933316)) (node (lf 114912455598217) (lf 3219847) (lf 1044950569250865164) (lf 114912455598217))) (node (node (lf 29140078370853) (lf 1761367) (lf 3162467) (lf 1125991174495354918)) (node (lf 3959857203) (lf 1712289) (lf 17248600134) (lf 13153894450)) (node (lf 96718788214909369626001440) (lf 68727329169461) (lf 3355738124) (lf 9076861042636729712710)) (node (lf 59929625469003) (lf 3293455) (lf 107756703268878) (lf 59929625469003)))) (node (node (node (lf 1206988891270283277) (lf 5436465229) (lf 3326247) (lf 127550328750094)) (node (lf 97318121824393) (lf 16711885013) (lf 3211639) (lf 129749620244522)) (node (lf 12819292327) (lf 7315742763) (lf 747672307753074696) (lf 15838576690)) (node (lf 116561924391109) (lf 2056315) (lf 137447141097484) (lf 1126035154961088586))) (node (node (lf 14228357272) (lf 1728595) (lf 3522881) (lf 108856349114404)) (node (lf 24741897609229) (lf 8389369885) (lf 9298086850338686091310) (lf 13288128554)) (node (lf 33539064487979) (lf 1135039063399416012) (lf 1062924286098292744) (lf 13153943620)) (node (lf 57729259987013) (lf 9445872513899808129212) (lf 1107993268392067084) (lf 135256305746036))) (node (node (lf 1279072875734892573) (lf 119311307530437) (lf 3293515) (lf 14093533220)) (node (lf 12752117926) (lf 17114587343) (lf 115454224138273) (lf 1126027458379579434)) (node (lf 16980091053) (lf 7986896947) (lf 9224317867551502254088) (lf 9224471022924181962820)) (node (lf 128107132035209) (lf 3482023) (lf 1108000964973576204) (lf 128107132035209))) (node (node (lf 1368103) (lf 14564384967) (lf 3309923) (lf 7748515307749944885286)) (node (lf 7718002739) (lf 1990891) (lf 17248911468) (lf 13288128562)) (node (lf 1564833) (lf 1135043461982863572) (lf 91262283989004) (lf 1044950569250865226)) (node (lf 100344827939109294114947084) (lf 3473693) (lf 137447141097486) (lf 100344827939109294114947084)))) (node (node (node (lf 1215997190170869775) (lf 7583965261) (lf 3309867) (lf 1126015363751493646)) (node (lf 128104447402121) (lf 67626072694859) (lf 3391869) (lf 891820483057057834)) (node (lf 3825655849) (lf 16846266603) (lf 891787497708011528) (lf 16509747250)) (node (lf 1630279) (lf 69827377979451) (lf 127550328553484) (lf 9076843034835289964626))) (node (node (lf 117659959279768) (lf 6107619411) (lf 3227973) (lf 129749620244516)) (node (lf 59926403915789) (lf 16980353237) (lf 945830697196208136) (lf 127550328750122)) (node (lf 137451705696443) (lf 1974385) (lf 7748515291257270468616) (lf 115461874925636)) (node (lf 114912455614661) (lf 1153061708849987774) (lf 1044943972181000204) (lf 114912455614661))) (node (node (lf 270367) (lf 134704470319301) (lf 3359067) (lf 16375513124)) (node (lf 11879702701) (lf 1827033) (lf 107760797122602) (lf 16375513130)) (node (lf 4228309023) (lf 16577896691) (lf 3355557900) (lf 1098987168514785350)) (node (lf 8560262142083443753096) (lf 3211529) (lf 15838576652) (lf 8560262142083443753096))) (node (node (lf 161631833489447) (lf 14430134471) (lf 3309929) (lf 11140677670)) (node (lf 64324987412517) (lf 66527500509225) (lf 74770146230280) (lf 606258)) (node (lf 2105533) (lf 13798732086666477846614) (lf 1062940778772611084) (lf 1126015363751493706)) (node (lf 129756332400836) (lf 3490079) (lf 127550328553486) (lf 129756332400836))))) (node (node (node (node (lf 1188989885655154697) (lf 52232104534087) (lf 3260709) (lf 107757106135054)) (node (lf 1384489) (lf 5973401673) (lf 3375473) (lf 134151559610406)) (node (lf 1499191) (lf 136355549880520) (lf 74771756859400) (lf 14093533234)) (node (lf 2105505) (lf 1117028513516011702) (lf 107756703268876) (lf 15838576714))) (node (node (lf 9346855575561) (lf 16174948559) (lf 3473717) (lf 16375513102)) (node (lf 1342130966160048171) (lf 14967070931) (lf 3506559) (lf 13153894442)) (node (lf 12416639145) (lf 59930564993069) (lf 1098953083654062088) (lf 891820483325509700)) (node (lf 117661570236615) (lf 9298289549712696230074) (lf 137447141163020) (lf 137453047332946))) (node (node (lf 1253513) (lf 119861130461395) (lf 3211591) (lf 891820483057057828)) (node (lf 1433647) (lf 6376054863) (lf 4966326284) (lf 1062964968028782634)) (node (lf 4094074909) (lf 1990771) (lf 9127411720) (lf 9076843027138708570180)) (node (lf 128107668906183) (lf 2105597) (lf 115454224449548) (lf 128107668906183))) (node (node (lf 1319069) (lf 134705007206597) (lf 3490145) (lf 945847186716180518)) (node (lf 16174686377) (lf 2105565) (lf 1318962) (lf 945863679390810162)) (node (lf 12819292319) (lf 16846315731) (lf 114700) (lf 9076743949046417866822)) (node (lf 1679437) (lf 3326221) (lf 294926) (lf 1679437)))) (node (node (node (lf 92369178460297) (lf 13960339654) (lf 3211559) (lf 1107993268392067086)) (node (lf 57727112241189) (lf 14564384969) (lf 3178869) (lf 4966465578)) (node (lf 65425170161703) (lf 1925227) (lf 1125974681820708872) (lf 1062977062656868402)) (node (lf 178126521434181) (lf 136905775554793) (lf 344076) (lf 16375513162))) (node (node (lf 679987) (lf 14027432081) (lf 3375425) (lf 945847186716147748)) (node (lf 26941055131685) (lf 6241869853) (lf 7600977387255553949740) (lf 108856617779242)) (node (lf 12416524441) (lf 13429734148749316948012) (lf 74771757154312) (lf 9002902928456405270596)) (node (lf 1646665) (lf 114852675792889672121417788) (lf 1062957271447273484) (lf 137454792163436))) (node (node (lf 1794205) (lf 1744981) (lf 3162443) (lf 606244)) (node (lf 34637770743823) (lf 14967070927) (lf 17247322148) (lf 1126015363751493674)) (node (lf 16980091067) (lf 7852679219) (lf 115457848393736) (lf 134153572876356)) (node (lf 128107668906181) (lf 3252619) (lf 1062964968028782604) (lf 128107668906181))) (node (node (lf 160531650773029) (lf 65426781003847) (lf 3195235) (lf 945847186716246054)) (node (lf 7717953587) (lf 9445732885817342951584) (lf 2105418) (lf 1107993268392067122)) (node (lf 1564861) (lf 13724936103172250681396) (lf 115454224138252) (lf 134153707094086)) (node (lf 51132458688525) (lf 3326223) (lf 4966400014) (lf 51132458688525)))) (node (node (node (lf 1207006484530069517) (lf 5436465225) (lf 3162411) (lf 606222)) (node (lf 128104984289447) (lf 16711885001) (lf 3252619) (lf 409642)) (node (lf 135802505322663) (lf 8255266891) (lf 7748380183268449107976) (lf 1108015258624950322)) (node (lf 13691846853) (lf 69827377979507) (lf 107756703334412) (lf 8707908153360427843666))) (node (node (lf 14228553880) (lf 50033618231379) (lf 3547567) (lf 115454224187428)) (node (lf 59926403964965) (lf 14832853205) (lf 9371873826633658515502) (lf 1107994367903711274)) (node (lf 34638576115755) (lf 1135039063399415980) (lf 9127215112) (lf 1126007667170033732)) (node (lf 40136939708425) (lf 2089087) (lf 1126007667169984524) (lf 137455463252086))) (node (node (lf 1548445) (lf 14564368595) (lf 3342667) (lf 1108000964973576228)) (node (lf 7583703087) (lf 14966972575) (lf 115457378631716) (lf 15838576682)) (node (lf 4228341815) (lf 8255332435) (lf 9224434961141814099976) (lf 945864778902487110)) (node (lf 8560262142083443769540) (lf 3514795) (lf 1126015363751493644) (lf 8560262142083443769540))) (node (node (lf 30239724216359) (lf 122609976631495) (lf 3342691) (lf 8707745999584586399782)) (node (lf 11289920815357227335731) (lf 1982698) (lf 17249026170) (lf 115454224449586)) (node (lf 2105535) (lf 1135043461982863540) (lf 882796790993436684) (lf 1062964968028782666)) (node (lf 130306155323589) (lf 3490077) (lf 107756703334414) (lf 130306155323589)))) (node (node (node (lf 1216014782356914191) (lf 7583965257) (lf 3326251) (lf 15570108430)) (node (lf 128105521160329) (lf 12765696389844770185298) (lf 3416479) (lf 107757106135082)) (node (lf 8120639543) (lf 16779149547) (lf 74771757088776) (lf 16778215474)) (node (lf 179225630408775) (lf 139105067229371) (lf 129749620244492) (lf 9224416987425234813010))) (node (node (lf 14362787992) (lf 7718232147) (lf 3260741) (lf 409636)) (node (lf 12617908397) (lf 16980353229) (lf 17247272972) (lf 129749620441130)) (node (lf 4094124085) (lf 13577380161132188794928) (lf 9224254817156718952456) (lf 9002956971651933814852)) (node (lf 119310502125765) (lf 1056895) (lf 13288128524) (lf 119310502125765))) (node (node (lf 270365) (lf 14295916741) (lf 3539291) (lf 16509747236)) (node (lf 11879702697) (lf 1827025) (lf 344097) (lf 16778215466)) (node (lf 8523341879) (lf 16846332147) (lf 107756703039500) (lf 1107994367903744070)) (node (lf 58829174317131) (lf 3293449) (lf 1099008059235991564) (lf 58829174317131))) (node (node (lf 161631833538599) (lf 16577650899) (lf 3178861) (lf 8560235097389424853030)) (node (lf 64325255864357) (lf 1621361844068098088) (lf 945830694041518088) (lf 135247849668658)) (node (lf 1515697) (lf 13798705064518622036022) (lf 11140382732) (lf 1062977062656868426)) (node (lf 129757137731789) (lf 3522847) (lf 129749620244494) (lf 129757137731789))))) (node (node (node (node (lf 1188989886728896521) (lf 43435743043599) (lf 3309861) (lf 945863679390810126)) (node (lf 26940786663461) (lf 8120901719) (lf 3408241) (lf 137450094542886)) (node (lf 65424767508519) (lf 136355549880488) (lf 1062924286097997832) (lf 1098993765584617522)) (node (lf 9445588753034933305504) (lf 1144050661371592886) (lf 108856349114380) (lf 1099008059235991626))) (node (node (lf 82209907429036952849072136) (lf 14027448465) (lf 3359035) (lf 1126034055449444366)) (node (lf 1342130966965354539) (lf 16846119123) (lf 7527046280379342618640) (lf 1098986069003108394)) (node (lf 12416639129) (lf 62129722466349) (lf 1107960283043020808) (lf 7748524331441874059332)) (node (lf 13826064583) (lf 2072701) (lf 891820483057057804) (lf 9076897078030818508882))) (node (node (lf 1777817) (lf 133055269994707) (lf 3227975) (lf 945863679390810148)) (node (lf 26941189349415) (lf 8523604047) (lf 8657649676) (lf 14093533226)) (node (lf 8389107765) (lf 7986913395) (lf 1125974681821200392) (lf 129755526299716)) (node (lf 128106595147913) (lf 2105593) (lf 127550328750092) (lf 128106595147913))) (node (node (lf 1319065) (lf 14832804037) (lf 3514795) (lf 1062940778772643878)) (node (lf 16174686353) (lf 1777825) (lf 2105394) (lf 1044942872669356082)) (node (lf 12819226783) (lf 2007157) (lf 135247849177100) (lf 9224317901636362715206)) (node (lf 59928551710789) (lf 3211535) (lf 1044926379994693646) (lf 59928551710789)))) (node (node (node (lf 109961364504713) (lf 14899871951) (lf 3227943) (lf 1126007667169984526)) (node (lf 57727112224777) (lf 16711885015) (lf 3277173) (lf 115454224252970)) (node (lf 12416639143) (lf 8255283307) (lf 945830694041714696) (lf 15570108466)) (node (lf 178126521466949) (lf 136905641238745) (lf 134148203560972) (lf 16509747274))) (node (node (lf 14295474329) (lf 14027399313) (lf 3473729) (lf 11140382756)) (node (lf 59926672416811) (lf 6241820749) (lf 9298086849239174463532) (lf 945864778902454314)) (node (lf 16711622825) (lf 13429788191944845393964) (lf 945830694041829384) (lf 9076689904751377694788)) (node (lf 44535120453701) (lf 139105067245805) (lf 13153894412) (lf 9224471044914414518380))) (node (node (lf 1794207) (lf 64327135158341) (lf 3195211) (lf 1044950569250865188)) (node (lf 11812593830) (lf 14967038159) (lf 3355738145) (lf 15570108458)) (node (lf 12685058205) (lf 8255365235) (lf 9002956938666584981512) (lf 135253084520516)) (node (lf 119310502109321) (lf 3318163) (lf 14093533196) (lf 119310502109321))) (node (node (lf 160532187643941) (lf 119311441748167) (lf 3228003) (lf 11140481062)) (node (lf 3959873587) (lf 942187) (lf 14094180434) (lf 1126007667169984562)) (node (lf 1564857) (lf 13724918087124272185396) (lf 294924) (lf 137452242026566)) (node (lf 59928551710733) (lf 3457297) (lf 115454224187406) (lf 59928551710733)))) (node (node (node (lf 1207006484530167821) (lf 5436465169) (lf 3195179) (lf 137447141359630)) (node (lf 101716168335497) (lf 14564270233) (lf 3187075) (lf 134148203626538)) (node (lf 16577388711) (lf 8255266859) (lf 74770146476040) (lf 1126029657402867762)) (node (lf 14228717765) (lf 69827377979499) (lf 4966465548) (lf 127557442535506))) (node (node (lf 12215107736) (lf 6107603027) (lf 3178821) (lf 344100)) (node (lf 59927477723179) (lf 14832853197) (lf 74769005395976) (lf 1126008766681628714)) (node (lf 67623924949035) (lf 1080994218401956012) (lf 1107960283043086344) (lf 8560235113882099269700)) (node (lf 57729259986953) (lf 14093889002893577273406) (lf 108856617779212) (lf 9224480056511715786868))) (node (node (lf 1288081174635479071) (lf 121510330785989) (lf 3457357) (lf 15570108452)) (node (lf 7583703081) (lf 106390194915959185433296928) (lf 2105380) (lf 1099008059235991594)) (node (lf 4228341807) (lf 8255332403) (lf 9224470989938833129480) (lf 1062958370958950470)) (node (lf 7969930299079227113608) (lf 3547567) (lf 1062977062656868364) (lf 7969930299079227113608))) (node (node (lf 1324087980348211239) (lf 14967038163) (lf 3178857) (lf 107763280150566)) (node (lf 1482805) (lf 1908841) (lf 74767730311176) (lf 127550328750130)) (node (lf 1548465) (lf 1117027414004367540) (lf 891803990382395404) (lf 14093533258)) (node (lf 130306960629957) (lf 3522845) (lf 4966465550) (lf 130306960629957)))) (node (node (node (lf 1216014783430656015) (lf 7583965201) (lf 3162419) (lf 1126027458379579406)) (node (lf 1044936280432255142) (lf 138003542139091) (lf 3506557) (lf 945863679390810154)) (node (lf 3825541145) (lf 1941613) (lf 945830694041763848) (lf 1108019656671526962)) (node (lf 179226167279687) (lf 9372081034555501134042) (lf 409612) (lf 129756465823826))) (node (node (lf 14362787998) (lf 7718264915) (lf 3293509) (lf 134148203626532)) (node (lf 15839133869) (lf 14832738461) (lf 17247322124) (lf 606250)) (node (lf 4094124077) (lf 13577380161131920359472) (lf 8707754990291166740488) (lf 9076743947946906239044)) (node (lf 128106595147973) (lf 1056893) (lf 1098987168514752524) (lf 128106595147973))) (node (node (lf 270361) (lf 16443416787) (lf 3318163) (lf 16778215460)) (node (lf 11879702673) (lf 2105567) (lf 2105386) (lf 1108019656671526954)) (node (lf 12819325111) (lf 16443662547) (lf 4966170636) (lf 1126008766681661510)) (node (lf 1486246156383649867) (lf 3178765) (lf 1126029657402867724) (lf 1486246156383649867))) (node (node (lf 11678318759) (lf 135804653068487) (lf 3244397) (lf 115459861659686)) (node (lf 64325524299813) (lf 1621357445551554600) (lf 1044909887320064008) (lf 137447141359666)) (node (lf 1515681) (lf 13798732086116386258998) (lf 1098969576328445964) (lf 15570108490)) (node (lf 129757137707204) (lf 3178789) (lf 409614) (lf 129757137707204))))) (node (node (node (node (lf 1188989886728962057) (lf 122059751022790) (lf 3326245) (lf 1062957271447273486)) (node (lf 31338833174565) (lf 5973385289) (lf 3457393) (lf 9076897053841562697766)) (node (lf 34638307680295) (lf 131957033337000) (lf 9126920200) (lf 1108000964973576242)) (node (lf 1613893) (lf 2039929) (lf 4966400012) (lf 1108015258624950346))) (node (node (lf 114359947894920) (lf 14027432137) (lf 3391803) (lf 1126035154961088526)) (node (lf 1342130966965370923) (lf 6241869909) (lf 7527055302971760164908) (lf 1107993268392067114)) (node (lf 16711622839) (lf 68726792233005) (lf 1125974681820938248) (lf 8707755023276515573828)) (node (lf 14362935495) (lf 68727732084845) (lf 107757106135052) (lf 9224471030620763357266))) (node (node (lf 1302685) (lf 133055538430163) (lf 3293511) (lf 13153894436)) (node (lf 34637770743847) (lf 6375989279) (lf 2105356) (lf 1098993765584617514)) (node (lf 8389107741) (lf 8255348851) (lf 8560235080896750436360) (lf 9076861041537218084932)) (node (lf 128107132035269) (lf 2105585) (lf 606220) (lf 128107132035269))) (node (node (lf 1319057) (lf 16443416773) (lf 3539297) (lf 11140415526)) (node (lf 3691421747) (lf 2105553) (lf 945863682545041476) (lf 1062957271447273522)) (node (lf 17114325167) (lf 66528305913909) (lf 137447140868108) (lf 127556637229126)) (node (lf 42336231399437) (lf 3244303) (lf 11140382734) (lf 42336231399437)))) (node (node (node (lf 109962438312073) (lf 14899863750) (lf 3309863) (lf 13288128526)) (node (lf 57727649128457) (lf 14564368585) (lf 3342709) (lf 127550328553514)) (node (lf 135802102669479) (lf 7315742795) (lf 9127100424) (lf 1108013059601662002)) (node (lf 117111747322053) (lf 9445854497302812229816) (lf 135247849406476) (lf 16778215498))) (node (node (lf 12080873624) (lf 16174948497) (lf 3506497) (lf 3355787300)) (node (lf 33538124898341) (lf 8389369941) (lf 9371873825534146887724) (lf 1044943972181000234)) (node (lf 1531963) (lf 139104127639757) (lf 1044909887320375304) (lf 9224263857341322543172)) (node (lf 48933166964805) (lf 9445872513900345000124) (lf 1098986069003108364) (lf 9224480052113669275756))) (node (node (lf 119859250970780) (lf 12544308438262711230546) (lf 3244363) (lf 1062964968028782628)) (node (lf 12752126127) (lf 17114587351) (lf 8657453092) (lf 1108013059601661994)) (node (lf 16980091061) (lf 7986896979) (lf 9076743914961557405704) (lf 137452107808836)) (node (lf 128106595131529) (lf 3350935) (lf 1098993765584617484) (lf 128106595131529))) (node (node (lf 160532187676709) (lf 14564384979) (lf 3260771) (lf 7305793449980110340134)) (node (lf 7717969971) (lf 23757471850) (lf 17248698450) (lf 1062958370958917682)) (node (lf 1564849) (lf 13724936101522781667380) (lf 134148203511820) (lf 9076897071433748742214)) (node (lf 59928551661581) (lf 3473689) (lf 344078) (lf 59928551661581)))) (node (node (node (lf 43433863553039) (lf 5436448841) (lf 3244331) (lf 14093533198)) (node (lf 128105521160359) (lf 1794139) (lf 3219847) (lf 137447141163050)) (node (lf 1107989974287311014) (lf 7181262891) (lf 882780298319052808) (lf 16375513138)) (node (lf 14228750533) (lf 69827377979483) (lf 115454224252940) (lf 9003056058540317540434))) (node (node (lf 14362591384) (lf 7718215763) (lf 3195205) (lf 107756703334436)) (node (lf 59926403964941) (lf 14832804045) (lf 945830694041690120) (lf 115454224449578)) (node (lf 11585104751533025091634) (lf 1135037413930401964) (lf 1125974681821003784) (lf 8707809066472044118084)) (node (lf 57729259970569) (lf 1153061709118423230) (lf 945864778902454284) (lf 57729259970569))) (node (node (lf 1826975) (lf 14832804051) (lf 3539285) (lf 15838576676)) (node (lf 7583703057) (lf 1827037) (lf 17248337958) (lf 1126029657402867754)) (node (lf 4228341791) (lf 7718199347) (lf 2818686988) (lf 13288161350)) (node (lf 8560262142083443769480) (lf 3178761) (lf 15570108428) (lf 8560262142083443769480))) (node (node (lf 161631296618535) (lf 135804116164807) (lf 3211625) (lf 7748524314949199642662)) (node (lf 33538661834789) (lf 62129453998121) (lf 74769609359368) (lf 129749620441138)) (node (lf 1548449) (lf 2023543) (lf 945847186716147724) (lf 1098993765584617546)) (node (lf 120960239378628) (lf 3408159) (lf 115454224252942) (lf 120960239378628)))) (node (node (node (lf 1216014783430770703) (lf 14027448525) (lf 3227955) (lf 1099008059235991566)) (node (lf 1044936280432255112) (lf 14832853203) (lf 3359103) (lf 1044942872669356074)) (node (lf 8120639513) (lf 68726792478797) (lf 1044909887320309768) (lf 1126034055449444402)) (node (lf 179226167328839) (lf 9372081034555501002938) (lf 134148203626508) (lf 134154512400466))) (node (node (lf 1253401) (lf 120410953392339) (lf 3342661) (lf 135247849472036)) (node (lf 129754989985965) (lf 6376087639) (lf 3355713548) (lf 137447141359658)) (node (lf 8389107771) (lf 1153054011597390000) (lf 945830694042025992) (lf 9224317900536851087428)) (node (lf 110514274869385) (lf 1056881) (lf 1107994367903711244) (lf 110514274869385))) (node (node (lf 270353) (lf 134704738771141) (lf 3375457) (lf 882796790993469478)) (node (lf 16174686383) (lf 1810649) (lf 127550328553505) (lf 1126034055449444394)) (node (lf 17114325179) (lf 16846348531) (lf 115454223958028) (lf 8707809067571555745862)) (node (lf 1486246157188956235) (lf 3244301) (lf 16375513100) (lf 1486246157188956235))) (node (node (lf 12215189671) (lf 16577650887) (lf 3342701) (lf 127554489745446)) (node (lf 11363716799950966136882) (lf 1621361843598065704) (lf 1098953083653816328) (lf 1044950569250865202)) (node (lf 1450145) (lf 136905775308983) (lf 1125991174495322124) (lf 1099005860212703306)) (node (lf 1695823) (lf 3195173) (lf 134148203626510) (lf 1695823))))))
set_option maxRecDepth 524288 in
private def p13136 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x114410981dd03fe10f402e826904d608cc0d48728842701740f681e50b59017602e83bc84070f3c051413f837a0692063c3a105e20e7a02ec05d09be192413588430886067c10285e280bb08c41c880b310861f0c22184910f8a102c05180a50192031c06284df0d76133c17a860f033a067c0d5821304060f54195832d067a04fc241849f084a017409b810906f91aee05984df0f861f1405180c904d6183a270c08900d5137e17784510462133c0de81a503fe0f540ee44cf863a0e4403a44cd843e064a251c29703c11286064807a85b70b6c1be449b837a069a24cc24b032d12160f287ba81ab03541d484990909125e07c806e892b1f0c06487c50145124e04487e4846b063411a81de891b032405143d387a60172245c043001d12261c4836c890308143ec81dc88fb07b423bc023002511d622c802b0c75116642a87e30f861f140598458885310a40d2423383ca063411981de88e31f143f1845888db0f8420c4469810201fc061808308d111ae0ff81a488d3028c233c7e900d51196202841908b1118e0f284618fba077222fc43908160cb222ec3cf08b301ac22ac0a30867020c061807c87a70f4c2514431816e07b4196442983fe07721fdc1dd03560f560f18192877f07b40ee43bd805619b21ddc205033d016602c83d4876b0efc1fd43ab877a0eaa02ec3bb0769010602e804087530ef41d4433b877e0cea1fac43307e90fe623283f8884310a421043e388520f8a1f0c45d07c10f6e22e83da885f122422a44278936109a215c4a108b1105e240848c8817124c23e43df89260f7a1fec49708ed0f6624b83d8878b125424543b9892a11d2177c47105dd0b5623082d4876f117c16a4169885e05a202ac05900a9009602f80248763019c41a43af844e1ffa013c067004d00a6033802886830f1c1a0433f878e0cfa1c7c31703bd03561df80d484170f041dc413b878a0e3a085c3c1076d04161e183b0816b0f0c1d740ad82d20b54231843080eb01d4388813b015a02cc23340ad899a133c177846d0926105c05180a7015a02d4422810b020a082a09dc63b01660bbc235846d08d2125c24984950816105c1fe80a502760b6e039806a827702cc06380c505b601e426f84e1010e01bc09d820b82d204dc212842a80eb042435d87a900561e4c1058075014203a44234075811601d23d4c02b0c9d1aee08486bb05de11ac24b840b005601ec06485e08d7702cc177846d08d2124c24a841707fa0294074806e85b7022c03c420f86260c5418686ba84170bbc235846d092e124c205841700f21fe404585e082df05bc105872106ae1ea2105c35306aa1c1a0b7c34f06a20d3438440d1841e0b6c10540cd819a05bc068485988860ffa42bc80300d5215623482ee90a70a5c3f0444d889a07821f6c441092a0fb240bc8170335212640a818887d710a41f543e787ce01ea1f4c45d07d10dee1c4837a89d3212427448518f7e1fe226bc4d701921372427c19f08861052426c0b30149212e205849707fe01ba424c20509d5211e037880385de200c1fe47db900a0632277c08b00d512ce01584ee8963111c0cf446f88de0bba1ccc7e700f10e5e18b83c3078212cc2588399072e1f6a422c7e700f511ce23982ee908711ac177484184d2067a41fc2e705c607ec41c84aa907b06c40c4483b898e02dc2784839898e07b427847cb85de1f2c0cd4837844e0ad4175433d877e0cf241ac22d00510fee069833a8757051c1d543d580aa0a6c1ea83fa90670d7412e82469063031c216482f837a0c0a40dc81b031520b6133819490570d64179482984f200da413c1bf0325116e24e83f388ca0fca21ac35d0f810fb621a818c80a3016c02843d187a20fb21eac3d508b5209605d83328923125c248402f808e00ba411c0430075202e405818a9043099c0cb481f901601b240ec7cb05dd1eee17787bb03b9206e405806a890f0f442434819833a205e0c588158f9e110224cc49b0931204e3df80a49023063421f880f880e01ba406c7f500f1202e202843d88ba10f2404c35d05e5201e0c4880585de10d4401c49508d120061b1813887af12541eb47bd84f206a2104c2cb0f7a08223ffc18f056e07da3dec2b3056a065a233c2ef0f7a028a104c22105d606ec104431b86360bca231c3d508cd0f4e1e9846305a9127e250849e8ffb0d7c17947fb86320bca3f2c2ef0fca01da1f3c01f081a124c1f3442589421092216c3bf067a05a4243848908591f2612d824688f7125423d418385ce060c0c08028888f117422343cb87961f223fcc0c9014d1fde03687f58fc6102220dc04300610f3e1e7841a8fe70c5c3edc1e10fb6029a3f8c44d033510461e7841087cb125c1f247ef84f200f23f6c205061e1f863f082ee889f124c2274407879e101a3f5c06f0fd31f8c209407580ea1f9e17787e58816125c23547e3892a0ff21eec49507b90f361e681de8f771eec22747e188e21f7e22881e08fbb1f440c447db8832114622e8450879b114417783cd08e11f660cf844d888611323ebc1e50fab077c3e9c18d0fa3112c3e7c49508690f2620a83c9081601da3e6c1e503191f2e2358443892e110a3e4c41701491f1e17787bd014d1f1624984168f8711b417747c184f209223dfc2ef0f7b105c3ddc49308d91ee603d87b7882a0bde24b840a81ab086c06a82f70679) (ReplayFast.packedGroup 6 0x199633280b90ae11d063e7883c8e530d2c1aa87a68cd70d2c33543d183660f421c0c3a507011aee37f83550f351196059846488e31c44188869287a311c41e8463d86ae0d3c375460f8366066a302c5f70be30d5430c44f386a60d5c30044f186920d5c31e44ef86920d5c2ff446b835611aa0a6c101029a00c2275c4df0c2a0c542f544bb822a12ea205c3db080910060158616870301bc196840b0801059e0b38380887710ec30944e9822a01fa272c43f031911be04c800e88770c5c2f7427184d2214c12441c3838609c40d341e1862e0782193c1b310310c8e0e281a6864309fc0d3431f811603e403640c781f20c9c063818d087e10ec2038417064201ba063c323063e031a193c46f08e61f6c20b840706de0c9c03744df86260c5c2f844dd826a1222267c1350149122605987eb099d1216187848486d70d141b542e7868a122202dc30f00b5087618782e681af087406b43a985620ea21d5c31703b90a3615883aa824f0a340934225844a00a20f8c2ad03e10e6e08a80808297052c1cd80b487f30fe402a44d785ee03b403d433b86c209ec12440d781ae0cea186c38b06050a8618682a087e70fcc02844d580c2018c0274409816201aa131c2210811097e12f82630305133e188884c8443069c11081a882e70bb40b9432186420dba05dc15101b202ea1d1c31906b60eb41d1426f837e069a0edc18903b6066a129c25304de090a264c1bd060d123e030806510510dce1c5837285430e9c1a382a08753051c1d4447987160c22170c12500fd06de0db8389031611e417f40c1838a069205ec0bd02ea0302116c00f00160a2c1168182851f0a3c14481a685af0b5c170820c88f310f423c446d82220202204c1d9034d0b262fe86f9040a1bc2104c2c904110fc60f3818885a30adc0c141fd84fe00ea0fcc1fd05c207e2085c2d102150f460d98188873f026403e4209851608221bfc39f08110cf615d80b485d706c417e819b088e11e2173c1e503b9049e1bf812685c709ec1b0824485bb0a2c14a803a853b02dc0d0846d0145025e04b810f00fd005e00b829c84db005c1364209802e20da0c2c0170411060e00b82ea8303005c0c24173867a01ba063c36f101e123a05fc81f0315005e27580c7030620e40c082e705ba05cc10680cf0992031c17382e303f6133c2758017017d0f361e883f085330a641e644cb826a1f1a25dc0b308d1129e05b8074894b079c3dd42a185420cb20bcc25d048902fe063818102f202fc25d883e802f06040bc80c7017e137441d84a5002e129a103c205040d12f60f18206897712f426580b7097512f605980b90979133e06384f0898f0f1442a44b3826a029a258c08b00ed12be1a282ee80eb0c5c03a44ad811601ac3fa807680eb01d40ee40c7818e06040b980ce893f06c43e5437987120de21bdc34506f5119e23380a4878f20140c543c38fbe10621e0c27f0351031e17382dd041a031c27287bd09650e5e18b87ba8727210c1fe82fe840f1fc40ee40c789d6132426384e909ba0c5c17382dd040e0f0c1e0818102f20f1c279839709ae135405d80b1018e12b41c984ae878f0f1c1e1818102f20c64412448383c61eea23ac0b110ad11660d8845888e320540cd44599092066a013c029004e0384007443181be0cfa066c0cd019e036c03f415586c6055217dc38905f510b61f18452885309a4125824485b70a9416d43a183ca0e8219cc2a506710dae1c4836a884b07b40f2857286571f0c177844f088e0caa1fdc20503b90f7e021800c87ab088c0d2420388961f3c3e641a1816e004a03ac20308a501760e7819480b7016c0d0864900ea01720d0c05b03410a7613c87bd034e08840d382db03860a72136c363048e0914136829c879709e424d405b88b2016a093c1270275017602d805d08b21942195c20506550cf61e5840086570fec0cd405b8656016c19e864900eb0bbc22380750bc50cae02d832a877b1f0c177844f087a0e860ef8369852e0da21bbc25b03290da6123824b03190cf602d81a186561f0c22787bd03fe078414b814503420b6a02cc2c100b10ce613c82da865701743284215837a064a0aac2a5048d051613c81a6818b095c123405b872202cc062805a81ab06ac21440c583ca1f0c1778855089e102c21e87e303be0cb41958189031a01bc03582a7028a0da406a4075840a1fb41d0819e80b7200c02e8075042a02cc1bb833d0f860f7c3e2844f081602940518155018a016c19c85ac874309a41d0433981660d8c1d981e303be0cac14b8339048e063c1288259060e0c0c096c12d02750ece12d8196867b017410a867506c6096c3e1844f048e0a5c1c781e3032d0a8623d8854842b02cc3e187c5014619f4064861680eb01d442a87e3067a021e15282a080b702cc0f68015002610c403581dd0656016c0a382150116021c21642a186c61f2214ec29d05420baa1d0c29705b50e7e3f184e086fb19c40648604867b02cc33a84ef0e8101d602e831d072201d433e42db86c6092211ac7c305de113c21e8234846706ac0d2421385de0814258410d812e043403f412f84460cfa02ec47500b9031e3e1847110a901761de805d0f861f1406380a3016e15b2063c0c90bc501761de80b310860bbc3e18855092211443e2840b0fc6028c052812f0426077c1968297074a031c1d982db05de)) (q (ReplayFast.packedGroup 6 0xf0e102878287530d4402d42eb862e0baa167c2cf0a0d0e3642c806a870b051c1d482b107e50d06064867e859f02242f3415f859e057a180c38d068109ce13981138546060a085c32104fe04541cd84e9007a0c040b2810a821f044c087818086070d8412441a180ce07b4011844b07ba06820b8c0c907921232085c3c104fe05c40858384852306f418182910785071e0de81c6876b066c40b844307690cbe05c847c82a302cc05140e581ca054215dc0890116147a082c2bb065e04122bec57d0aee123c2bf439d86a621521adc35b06320e72139c249048e09cc168c2550305071e0d381a5038e0b4201ac0430069120e13782e90349047e187811e884f08142418196859709dc159c249051f09140d4822105960acc1478182826f109c09b4579852604ea168c2cd05a1068e191805d104e030414482b7059a071c0c14185837a09dc1b081a30786061412444ed868a016a271c20503350e4e1a283890725135605880a2899b0d441a587a48817102c00244cb81ce12c407587f682eb03bc075817481cf022c03cc84310aa0bdc3f180e700f1131e011829d83da0a72230c1e708c1048601981210299116e1ff845a83b30d542654045834e087c01b804503b10b7616e8262895b040c365446d88da04440b2803481cf039c03644a783de1f6a063c34b018d121e0448486829b05340194487821205d222ac24b02a90fbe05884ce809b013410f43d986aa0d2c3da4175901a01b2080c0b11025014e0ba817b0201011e02180310066014c0238101024200d217ec24b08a90a161028484836b00ac3ba411f83ca081a06bc02b0ca1010604681b500da0ffc22183d907fa0674003800505fa0bfc142811f0082035c24383ee893b00ac39c429f86aa0d2c3a840c5853e03121b6c4c706d9125e13d82790eb5123e12e8154866b07b4150416b82d605d406743318596083205dc33101760cd2240c2ed090105e61ae817888f7072c0ca438d871a060a23bc27904850a661a9829888df01ec3db80a280eb02cc03a445b80da03ac421445990661b7222ac80b00dd113601586c684cb09940cb44418d2203e436a4439816215e2218c0a507f3104c3f1849687e70fcc24e428d851a01421dfc25b00190e3e1b0811504f600f40268248870710fc20384390f8a11520c2c2cb056609440c1818509990e060588496867f02c403743258f7a1f0413c81c30596088414f8182843f010c01b4095812202540c041c7843e071c0c942e9859a064c10f82d085cb0d7412c800c841f0d8c3fd42098702083c23d830f0d7d0036122800d04110b4600682d084c30034130425f801a097a116c00d0459005e006801684db00341364185801a06120c1c00d0305060600681808483010c237423f84ea0a8c12441d580de1f2c23b41d386321ff20bfc44d08b505f60f3838e82ef114c1d5417186be0e0a033c30f077d0196044806c801b00342714063816205ca030c3250ff10036006823f07f1003603083f900ca05f401a8171006e09ec08b817f001a033c03e400d80c20fe40338065091e018c0be803502e200dc13d811703a600340bf809f00ca01841fc80370862090426a817702e204e43fd848f00c605f401a827b022e074c17482e502fe0cfc18188330275074e172806705d201940e981d480c7018c1fc443182ee05c426a8801048d018e031806504b600c2211c25b05c50fe601584ec878706f40ca43b983da032425340a3862e028a1b3c48d064b1edc25042eb8786028a163c0c9095908fe030806300ca00dc11f803083a7002c04c81d280ef032403b426184c209940c1422f83ce1f5206dc07f01b60202115c22b03ed037606e80ce805308bc014414182c6207a08dc27b05b503fe04581b108b20bac163819b102e086422084490fc60ee4208806d05fe01e403b814102360d9c07380ff064a108a1dac23710850c9624383b4858f116419282ea82d30b1c1fc81688573088c2184151845e0d02014c0e5005102d619a833102a20ae405a4209841206520efc1e703bd08260cb8209048d0f56166820c85a306540c9828905a107060e083d506052016059858a8e530324349429d86220a7222dc45b0f0517fe2ff880486f30d141bc438186220e0222dc30f08b50eb61ab872887430c3c1d0439d875a0e7201fc0f5007e00ca41fc09900fd038e06081c501c50dce1ac8372907704242504757862e1d5a41cc35907160dc241bc8370eba0c5c35a4837862a0c4c355483586261c6a414c3170d25209618b86c4903f048c08b47ab86b61fea3c4c1e70af11b2e041807889bb137435b83130d95137618a83170ef111ee3c183130f550e0618a83170f110c3607c84dc825f03d41c040e387160c3418480e3025d0ca623d8328901f0d3c38c437586b20e2c1ba47b3849a1c5a300c6cb06aa1a322ffc35106aa1eca105c601068e17fa0afc15f04151c1e38383450e09201638c834d0e351f5e18787d68fff0d3c37d4457862e115c23247f58166028a101c20304391fc60f2830f01a91136187844c88af079406a43f587ea115a3f6c06f0fbf101406ac43d08a203540c4445b862e1b4a146c45b05191f661a7805a889b0c4435e442f840a11341dd42d5885e0b523e5c3e108091ea605c880e8f4f022c20447418e822152112c0e104490ec600583b1001d115605884550811) (q (ReplayFast.packedGroup 6 0x1044015845b0b8600bc1b182a50f8216d204dc2cd016200ac3b882db091e09ec3bf809b0f0102760198021072202742e380c100ab081402a8317019203bc07687c681830084019809d0b8e00ac06085a90b4a0b6c2478277041e16bc2d884ed0b55030618b80c90042030400b831700a613ec04480f5016e059c2e540f58ff60d0c24940c18b6e0b6c247827b0b7a16fc1a5827c813b00cc0648021072202c4015809d062e028c20a841908260f9417b83e1087a11443f1883b00ea030410283fb00f6078400f81eb020e0162060c0c105b6005c071c27b0e59030639e872506be0f043fd81ff07721cda04ec02101620d9c18581b5091e1ff43c5878d013703e4425883a80a703040e283df044a122a019c58b004200ac35e802109b600cc02984d90d3e1a7404582db091e09e413d82690d4a1a6435380f90139014e0f38053040a03fc1e886c10a3e055412580f680a7079c36282db02aa123c125818d087e101c13c86af063e1daa019c6a303ce038c102803305b60554134824b07da0eea019c1e707a2008428e804301ee092c01980f5029a014c04d83b081eb1eac36180b9090a03d4096c3510d9103de0c684e5102e10dc20881ab0886210407040e38d620ce436240e1891612b441140758162079c0be806f002a06340c482a701f203dc028828707ea093a010c5fd042a008434982b5058d008603a82150dea1a3c38580c906e602cc20987e300d61384041852f0086002c2cc8021053901d610a86f901c2066416485fd07221ca407186930e220dcc0598075082a11bc17581e907ca056400f40e38d2606ec38840e18bfa1be410a80e110521bc4071812f025a068c180412f825e0dcc0598413079e1f8c27082c30a5a14a41b1813685870dcc20c80c103fe1fc41dc8592825f005c38040e3802e1a32070c82906b61bc434980e10746038c1ac82c3025e0e321d1c71105120e4e1a4871685870b0c388438d811214c21adc69305f71c643ec8710842b085437c42598fa60eaa10ac2150bf908a6349831703e21c6210ac2150451057e1d1815f06b508a61078702842b1a4c3d5871706920ef42ce41f183e20d3c40e41bb81920a2417d823b109d06e60d58392830b0c5c053412d86c606140dc825904a204b40dd8229042903fe0458205036203fc1c684e287ef079c27243e784f2087a1eec34f06921c721dec31701621252188c0b306210e66078846686230c441b3c36701de12521acc5f30a521b9c0448358872b0c44239438b80561bc21bfc0b101120dfc03b428981660a221b9c0c905f50dc6045835986220b0a180c7010a5a022416142e98622129a166c0b1058d0ae613c817885230d4413ec10905d105660ac805882570814139409f8256027a139c267105a065c0d584bc84db091c22784a284bf0c4c09a825f020603cc20e841f0fc61f1403684330965097e189807f0102020c061806d0fd212ca0a7c80306e10416415882104ce053c0828838844708dc0c5412f816603d60f2830f025e092c22f8811074a03d41b941bf84ea090a096c4c9105e0a4409641bd81f2121a0dcc1b904d9009e01383de832309cc079418183ce0ef20b3c06b0fe210120adc083091504fe07c8064821f02240848398812f02241cc409387160d6424d813f0382025c13e8093021e097c0a7413f827e126c16681bd00fa132418480df0572088c180825f03ea0642087c10f0302059c040412385420e9c0f1849906dd03860de8320813b01b41ff84030fc6110c1fe8491082e056a007c1bf001d00d640183dc801f0f7c245800f01c2048c04e400f801e00d20b1c21f0086208c0b1811702f60ec2147c35d051e10d2116c25704590e0e13c82b286f706ac1e342cb86c20b2a1bac24b052e11da0e6c115107d047e0d8811e832707340c942898622125209ec13d05110b5630d877d040a1d9a15bc13506aa112a15ac0b30162166a139c069073105c6058817083770954139418f856a089c0c781bb0226090a15ac2b5056e090a168c25b04850a2614482d0816f02dc2e580b10c9d02de05b828d0ad50b0e0598170837306e40ca41938392060a0abc1f3027b07240c9413788a60e5202ac317019211bc250806107ce04f4207815708a207841d582c10552015402c83f7005604da158c35706f50ab618a8382851b02e40598588850302c4203845c825f0dd409788388003106420983e1087a1f8c0098189000201aa135c58d0ade02cc2ed421185620a320f8c26b077506de04681b683b7022c06487e482530d1c18a8854805f10fc22481b10336067441e81db03160b0c10881f1055a0a0416a400f80860f7c00780e1013a04a4017447d84962062232c3150626161a22fc30f0f9a079422f444b862a2142204c315021204d403043f384b6109a1ecc0b30622215a1e9c43309a90ed606184d48743079c3ef8408872b10fc1d0438981722012174c7e709410b860d282e9034d04ae09582e086f70d241a9871e82db05b404f437986960d443b7426f84ee09ba1b8c0f906d500f608a803c86d7023403642ff83620ed20ecc31503b10a66189829885f70c443fa42e7837e120a162c35107b10abe1ab84cc84370c44232415b868a0dec173838905f60dac1bc82ff04360abc0ad8287033e2154162839507a5053e1c5835906e2053c1ba43dd817213821e4c02b0d89) (ReplayFast.packedGroup 6 0xc5c11281c503d6079c13e82990c8208d427887ab0c7208f411b87d6846b079c11a427d8042079c14c871a83d70c5c2b485990042168c1a981db0ab1071637286370b261e9c01087e3073a1bb20c5c071009e1604112868903ce0a6431780210d2d013e173804e81ab079c18b80d4809f07ac0e280710cda002403882110b3a07fc1a7804f0315084618b80170c6e164c10a827683d701c434941c5802e1c0c038c02b00e1068e1c2801480e303b400b8774801f068c038800e81db0b9c01580ec80c303c4077806081db0a3c00b821103d60a4413e829d0ca2005c03a816f0d760eb40e28479010603b214ec0170ca20c5c00b87a301cf0d540734291802e06ea147c02b04f3005c362421183d6084413c802b002e1cfc038801706fa0762143c35506ae1cfa108c1eb00e2005c015821084f300ac00b869c83d707ac119c02b04f107fe0f3831705de0e5c21e81ff04660fc213cc0170cf909be05880a483d700ac00481ea8443005c13185ca83d70884137813984f204e400b8824827304e40f5827d802e173209cc0170272162213cc0170e7109de2398475079e0f4a004c32109d2045400481fc84df005c328426b802e1914329856b06a204e2027c01702de1eac027418b831618fa06ac0ed01aa020c20c83b500f9098e00b85d30b9e0c64415425f8f561cea127c30f0e2108e6187879c844b005c3814221802e08841a887028443005c3d0402f809e00ba10ac63d0e7a0d4437142118ce20084322420d81ae18ea101c4250f1107de232859083d30c5c18a86fc831f063c35c41a9852e077a05dc0bb067a0cca0c5c4570e25057e16d82a502bd04961a683510df902fe05f81a8806f04943c74017806e005a0b6c3150201033618a81e8802f005c37c80170c26005c06683390f1e19e4165878d08121af2092c3150d79033600b83390c96005c13c81a7035208840d583310486092c398818b0d7a1e3c15685c680ff036c03f816d019902fe1108124802f0b2c19c82b9006e011400b84df017e18220f0c1ff0356078200bc339059600dc00b88350dd217fc05f401783ee00dc00b874d0e9e102435141f784f205e40c48045017d068618b83130d51063e18986d083130c5c18986da82bb0d441aa862682970c3c18987ae82931c5c1a3871a828f1a541a38696828b0d541a58624822f0c3c1898714808b0b1408b4017802e011209cc1e710aa1f3c3dd846b0311040609a8100824b098c16c820c808b1ef413c8221041a0b4c01b8044822f045c1a383450e41045e38e834d0e3d02fe177843d028a1ef40d581ff03160dd43f0402d86a20d2c343401785ea005c01640458442011202bc1470421013e1ab83dc806f09e40c781a6805b049408b83cb0c6a09e41c181a9034e088414782f105ae083419881ab00ae11dc3f780370496044401683af009e052c09c816b029201f419b80830db6057405f881b071211020aec6a50b061a8405c8334824b0854092815d04f2069c0d4818f05660bc40ff828f04420b5c198820d08ee015c12587ef006e044401681f7009e052c09c8149066e191c101865682bb09e40d3818f02ba06820c7c279031e0eca0d0c279035209e4110820d05b2015c1f3826282bb09e415982f1051e0b2c16281a903fe069c0d582210646126c16b8331041a11dc02b824b0fde00dc088802d075e013c0a5813902d6052403e83370106057411281a10c19089618b845708c217720d0c53b0b6606843a4415d82ba1d2c186874482bb0c5c12f8461103603e41354125842a045c2f2868106aa04d418b83410f8d045e192836104f208843de8331041a11dc02b87ef006e0494016811702ba013a111c135016210c210ac14503561ef438681ff04f20c5c24d86e908c216720f5c0ed0f7e0f4a0f4c28108e507863ee83aa83770084328419f811605d618b807882cf0c5c3664159886e088c421414d811611d2097c3170d45041e05881e7102103fe044807982ea01e207bc02b0d5903b618b83a081c31b1404ec02b0d25026e42184d70f8d015642187e1088608e40cf4033895e111c307402f855e1c1a013c26903560382010c02f004e008401580870c2d009e0178021072200cc04d80550056009c043809c804f00ac18880870ee6009c29f837f0b85009e0e7804302ae009a04dc02f004200ac04386c4806700bc010809b01da00cc19c802b01ee03fc0e98795016e0b1a07fc799059a174207bc0c906a220ec20687c501ee0c5c26a81db0672172207bc339013b1dc416685c28067027401580f706be0efc019409d81920d4441d840d0f8a00ac04e831709aa076c2dc40ed838e00ac07680f706be1fec18883bf0ebd03de043876281db027418b8290813b021c3a9409b805e008404e80f7013603b408380ff02ea022c15d86c104de1b3a083c35101ff021c360882501cd03de01780210056071c076c0870d590276010802b0d560ce435b402f805e182404e8021005e184c01580ed06a203dc2af811b0ac903de05880f581e203ac0b940ed805603062b18075862e11cc17783e3080e10f42288074813b00bc2f7409b80560082019c02b0ec100be0108033013a00bc04d83170192175c04584ca8137032416684d50056105420c841305ee0f8421e84510fc620ec03a874302361cd2017c0c90136169c26284c30b8a022c1b884b105ee)))) (q (q (ReplayFast.packedGroup 6 0xc5c421844301b6183c0854057862e0fcc0004041808203ac07880630bbd010611880870e9601d42ef40338002004410280050db20d2c02b838f0082016403f80330d4e12942c74033840a00cc351407f8a2e129427b40598626068429381b30c1e02340fb40418002001400886d901f20d2c02b83f306260c3c10485270766096c02081f503e606540c781cb030600fe151803e80af0b6c0aa82690496148404383270d45008e1c78044802300143c580f90d7a00443c7807f0b8d00460aa824b010e083c39880c70f0500162008001000a00ac0da86c50e72081418b811d0b990016000813300560014008834b026d00760e985d08037007400d80cb00b100461a580f90a7e170c058802300fe035c03781e3080a100c203819707c2105c125801106de0e5402b400580561ddc0028137862e0caa099c44d00020d2c01586b7104a0caa086c2050f15042e27f804f0aa9036e3a8829f02da16ba03fc31500fd035e05881d481ab1ba437c82050366118a046c81507e1020618582f1017d002618a83ee800b0d5c1a5879e800300040b480010c76005c06b8001800a1bc40028001106e1db435880090b7501fe1f780b10fd5019e033842d065d01ae18a8222809f0c54004c3550201001e14a81d6800b020400b87030102001c002859d06a60332003c0810d25001600080810e35000606d863b0002036c3784001800a1eac1b2801701b60004035800700121c0437184570de5002609883910012013c37380d50b35013e085814e80131bdc370804f0b29001e06d80170e06001406d806b000201fc004800680ff1eac388800f0a661c34046880f07b101ae0e3801701b61c0c00082e7000a01fc3d580db0df2045417d400581b6000409b8005002e17dc277831704ee1562002c01701b61c0c007806b000e071c035800f000901ae09b80db000201ac0998017005e0c5c10880d50b3e09340e1810d027607041bd81a707aa0692099c017005e003c18b827702660842035c13701b600040e38017005e003c0af81650a6a1c3c2d0808d0162008c170806b0356102a0b2c31702ca09dc2cc808d03720b820b2c00f062e09dc27c415f802e00bc18b8164826f036c37c41338b32167c2d0813309f1036e04080db0c91038e18c87fd02bd036e040802b01b605dc2db40db8102036c0158001030a04dc3ab876105b60554125811b0e4e0ea407141858e461d4c1078155071e123c3aa824b06f20ba209bc20f0ec1036e0158081010e1d82040c02b002e036a03fc07f010100060008692825b0d5c09640f78f5204da000c18501ee00ac00040f7830a03da003c10b000d061600b86b082ef005c2dd4175862e0d8408d82810496114c0d48246814b06cc16d80a502a9049609286fb024a0d543c84169803219220b2c2770b3d053e3ec84570dd504e611c8774826709340db412f825e1a6a098c8290df104a618b8730823b0a040f3817682370a041fb4111896e12e41db40ff843a114410d40018d1a000435b40ed8ef2000438440dd8eca1de42a881b308c1036e0008774818720d40f4868a806f062401b408f86ae0d4c38d407d86ae0d4c34b405b875a1c241a38704803318ec00c8635041a046c32d83510c96016c10786568033197400c807d0c6a083431d85e30c96081406180db0cb6023c01e862c811f04d4064808f0fe5036e2f1865d06aa01f43238019093e195431a8409001618b2061c6470a1e06cc325820703ce15b205fc1b3012b210c221819d08520f1a01ec27b073613a401e816501290296134847c8017010c41f8099073e044406e800a8123010c1cd84e9012211b4067409582d6025204fc81d0c1d024e172825b008d023e14b833a80fb18ec10686350c96178c172865906960c5c1f9407182520e9c194403f84ea0b4200cc65d062a18d2003c32104fe045416e40038056000600b80010c6615ac00181c70c8a079c0038653038a0c82003c0170002001c001c003002e0004319864d03760a72001c017000218ac001810b0ca6001e1a8856b038e19140ff86328007005c000862b01da001c0018653000b045427480db013e07f2001c01701da0004286856b0bc2008c17081ab0c9a18cc26884d306a20c5c177847307b60fa41e78003000a0474041808f00fa030c0c2801d003204c40998168800f005c00080ed0c660c5c135827f017d00060768007007e0c5c0008071033e03fc00b81c70a8d01c600b85130aee02c40e3867b011a119c0788474800300fc0038071000202240ba4001862e005c338857703ce02c400080a501d21fb2038c0ed002e068c29c835500ea13ea01fc007002e198c00b802109ba03b407f851c800f005c13c831700e2001c1a18355069600fc09c831d03161fec1d680930d76023411080b1073104e600b80f5816e03d201fc34b06aa005c01f818b04c6035412f8286807f0c5c00b80b708d200fc06a8115042900fe00b85a908ae172a003c07104f204e40e3831704ee005c2e4808d05c221540a781ab07ae1f8c2e7800706d6099c01f407184f20c5c076801703c20d541a5835100e2153c25d854883c303b418b801704ee13ea0d1c513004215420c5c017055e1eac0b74071802e15343d58550801f01c400786f8809f02c4140821b03de11fc1f081a30659003e027800f031507160f083c0831701c4027818b00a6) (q (ReplayFast.packedGroup 6 0x60a002c01702d100060008019001617f40088005007a0044005801d001a008c0ae8029046203042f740298c2a17ac066855c804713ac30685e906aa04042ad401d801617f40088005007a0044107800b000a0034008801d02aa092c21d86130bde046c2b083a90ac9007600e803d0c1500762f486030752083c3034011801617f4200800b803a000400280110046002c107819901860b240148099107e0e7c0b0816b019e05ec06f80d9060a0c1c0d581d100c60d740174029818600a41a185ff005e06c437a859902ea1a3a017c19b102e11241258245048e09a414b842f0b2a0a043454029893e1c3200ec023001a1ba2005c02300020034002801d0dd21c0c1768199059208f411d82ff085e002a00ec0230002003400286e90e06066416481310039002e00586f4804700bc008800500460d441a5803d0bfe038c3d8402380020014017801100b6008c04c883f073e083c0b0816b006e033c0bd80df01b20c1418381d100ce018a011c0230002016c1028005005e0044006804100520bc41b1835d008e092c12b881703560f7c11580e5016900a60b380568047016c0008005005e004400680230052019e1ae8056805308143dd80570fc2210c10981e305e20d8c14b844304d2090c0cd80b5035600a41ef405b800200140178011001a1cc402d8099107e0e7c107816102d600dc067817b01be0364182830703560744031835d0129018e14980bb024e15e41788303018a044a02dc77d0362016c1ae80e3006e025202dc1b1008204342e386bd01f202c417e8046808306c424f881708aa00da017c005005e0d4401580910f4100be0008005036a0814015802f104a127c0058794805f003424e4023825204ba008c0110e220044006800500021ba437c811f00161c32008c011000a008c1a8834b06aa00bc07580f100b6010403185d880b71b5c03185dc805f00bc011835506960d441a18011000a03ac078848900821afc07b859080830a9401e8458805f008c1a88011001a00bc1c78746805f008c1aa834b0022003407580f109121aa424786a4804700040068005004600bc0bf83c3093e0104369811d00161752020c00b0ef500be011819901a207e405e802f040a07941c484aa805f02f40bf85c70332034405c81ef0e8212ac00582d480471d140cc80d103f202f439883890b5a081400dc1ed0955004600680010022006c37187010d1a1bcc10280fe80370044000801b05da08f411d842f0dee010425d868a8037004400680050002006c3718701050a1bca00dc01b08e20664164801c803711c400d86e0803b127c37c81f10e320734386401180020034002801106ae0d4407580f10046007424480630b95007635b86c3023e0072011c73709121a7200ec6c1039a1b22008c00d000a000401587390272210c2218775040a138c242849f035609043c9400d801a00442fe400d80220014000801d0686008c0ab802f001a0954128823f030500be02d802f05da0664164827280b700bc3d5805a805f01640e9802e8047007400880050002066416480230df20d0c18d8343001a0b6c134848103c609d409e402385da008c13986f880470e4c381401d80220004098832b0df100460028093080200040da802b03320344008882506560d441aa80eb01e2008c031801d0ba5008e30081d3025900461028139065603bc07580f1002202f42548173022a04b2008c28d016e1b0a002c0050bfa000400882050046001429980670dd2029441a81b30c1e205c04f844504960d0c1364067800200140118067002214cc374806d106a06cc102807480db1eac0d9820500d901d6307844302b21c0a036c8170f661c0a033c02300020014008824f0a660354388405f811e1c0a02dc6f306a61bf202cc2b100b5008e00080050046004402c87ab106a04aa02cc001000a0044011824f0255015629683530a6d01063ff86f28047001400080230022081402083b3077e078c1a188350f7501060438023800a1c0c01180010022001410282b1106a0152011c0010022001401181d3005e010409b868c8083008c0e98001002200141144023800200441028005004614b438080670b2d008e002800100220e4c127801b840a0152008c6f9000b006c008800500020104200835d091e137c02c8609017e0d441aa802280b3123c26f835d0a02142c1aa818109e9010600282e50081006e002801b00830044200403386ae17c2008c00500020044020803280af08141388212808305e44198269052e10bc185880880670014008801b80020b94247803306aa1cc400d854280671ccc2a2838f024a006e0408808802300041e481b500560c5c1028199003600cc0208355062e0042020c73f01ba174a019c001000a0f2401981b48037000400283c9036a00ac3d58033072203d418b82050f7611cc17782130fc20fac22382bf0552138c14d801b0506085c215805f02220edc30784e680670c5c095401185de111c2a5860f0e71001600286130c4600442f74023871e189a008c317069603e442a87e300de02c42b14005800200440028033004603e41a58317040a215442187bb0fc2084c3f183c50886078c14b826900de01b42718243049202a405880b3010606ac12582f106da0dbc1c382f9074a0c2419b85d48047004401980050082008c0008005002200cc020820500ae) (ReplayFast.packedGroup 6 0x64000800b004a146c01b80430072009e016804704ea08b2005c00b006e00fa012c0770112020c031804d089e10f401283f10356122c0f380710079009627b801d0aad007e00180488037101c1e7833f01d20202001c01f000215ec0128001003e00142f38679040a02c401381550006006c125804104b1009e0278684803719e40018067017a07e400d8672804b005c068401f803e009406480050052188c03b806501f201cc203842100de02840794025803e0324002801100ee022401b850b009e13d200fc027004a00ec013801f003200fc00384f70a2e0144084852506c201e428d4025804a03c407787b900b900ee0138011007600dc01c8045004900ee01b80270022002c02880550206020c0218823007608b40234027803e000400280270a2215c42f38679040a00dc023824b04b6017c32f403784ba20cc025841a804f009c001848f0cf2016c34183f90145009e0ec8684803f01ec000802700da15c401b865f003e19e201bc1b3006e19e2013c07b0002018403380a50cf2000c3398573098e009a033c0670cf101ee046800480c307640304069802e18a42ba83810d060b941ae866f006219e2030c06100ba105417b80010d0a01ec077806880c304d403080010d090186078802480b3001c321403b84ea00ea007c34d001d015e15b800c806b0184006402d80b2058a012c07d0019008e01180170c51000e008800100060004008866c800719e40128003072200ac2bb857d06c60d2c02b85e6800719e4015867d00060c641b180350f5600b403c867480bf079c0c687d100bd00960128001046500960008024806f079c01b40258c52000c337802b0cee055433c824b0cc200940838574804b03e404740038002021c04280070cf2000c00080070cd9000e0018024810b001c0008085011f1eac3414085800219e4043808f010a179a047c3490cd5019e2f3836304b61f241228269052e019a046c08900ed01b61a583550d06123c334401f80da179a006c01f0019007600f801c810b007c1954057803e015a040c01f04dd018600f806080ff007c117407d803e026a03cc01f030101de00f807880eb007c04b4071803e0fea036c01f07e501a600f87c680cf007c2174065803e11ca031c01f0f85017e00f81dc80bb007c053405b8cca02cc21c40599046050410f4055803e1f92028c01f1089013600f82ee806f007c40340298052009e00080110bcd004e0098660803f000401b801f004d00de0988037003201260008666804f0c5c33c4025805619da00fc011006d0066010801907220a3c00940158c860084397400f862a003c2398109026a0f3c2108191099d004e31880210d69003e18a800d800a004c00a8473080e0034007808900ca11d40248558801f003c00b801e802b00941a980050042003400b800f00aa022400a81710b450096112800c8027001c002800d0b2617cc0b88089001e14a2006c6f1004e0064009800c803f14b427c82350a55004e00c80210026017a00ac4f30c09004e00c80130042097417185fe8027009c00c8015001b00342ca80b1092a17d2006c00d00261672006c84305ee1f0c3e282ef08a20fa422380c9092a081400684e307f61fe4250807709aa02bc055801f05520b040d781ad02a6046426084bf0159005600c80210291004e42a87e305de11441f080b108ea12940f38013002a077c270806f010a080401282ab02860f3402840498192125403487e4807f14541aa852680730cec13d804c806b0d84179403183ce0da40be4027800e1ba200ec84305ee0bbc2238213004e138a003c00700230084002400b828e0d541a586de800f0164172825b002e00741d981f3032a00d4005800703ae048401882530516012401c400b80b200741d9801103e600fc005403580b2096c00e81950022064c15181be803b00d402c801d00c500d602c825b006a07240ca403580b2096c1d981fb057a106a003c017000e0dda00ec00500b2096c17283bf0686108c02e805b0412007401a406384b6005c0cb8195044e075c16f81fa80b7001400b805b00c6019c37783f30bf5019e0028067084e14f4087876880cf0014310861f037a1412031c313022e052c2a981bd0f59016e37b87850a8206f43c3405981c2001403884dd00da016441688210356078c031805b0d760d54045859702e217da02dc06700e9016602c807d00ea016c3cb806b0b9101f63cd814d0ba5018e03187790eca081c30c40758bee076c37f407180da0014038882103c600dc047807500fe0cac03e407180da001402c803700ea01c4015807d0bf901d601586f5029a1652038c317065600ac2fc814d0ab101b6002803700da071c23983cf00e216ec3b680090de101c603a81cf00e101fe03f814d0aba0a642b3407f8c220a6430e407d83b6032424a87e5016202242dc82e709f901c60ad807080eb01c404485430656141a038c473082211d403b8562806b21543f18071017200d4037851501f2148a038c5810b1a04fc27b406d80b204140b7401d88e60f3c42a83c50fc60bd4059828909c2142428584b50a0601c4150801d02a2086406980fd01f620c2033c2b70c2d018e00b80ec80b70c540734041830e080a01ec001059d00be03e8600805305141054023800218aa00ec34702450016002820c802307d4132400d840a1f82005c26108f6))) (q (ReplayFast.packedGroup 3 0x5c2dd807f0eb201ac3ae40078002002c0018017001e004c00385750cde006c0438453087e0022003c007002a013c2d24013802e08c402c8022801f0014000800b0006005c00985750b7e008400785c0802700040058003002e006c229843f003205540048013002e0d740bc8031092e003c3ae40098d0a002420987e300d1006600b825d00270de4032400b8006005c318858500161a64000866100260d5400c86b3021201dc03a80830a3200dc02180268033005c171833b04960a5c03f86aa8017005c00380010cc1000e0028003003e006403b8089004a001c00585170bd2007434d4025803e01dc04480830006) (q (ReplayFast.packedGroup 2 0x2e008800080130024000c0010015001e002809d000617b4001800100160084346802f00ee022c04486c10a3a014c003801d0d6d002e336802b000619f2003c38b0ec2000e0038003001300343494007800219b4001c005000e108c0058003002e0b8c19d824b04ba0a5c15280090b4a1cac035872e8013) (ReplayFast.packedGroup 1 0x1c00080090006002c0028065006a00ca002c0090016001400380030002003400d85d300ae157a006c02b0011)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13136 : (runProg 6 (evenMask 217) (s13136,get4 s13136 0) p13136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h66 h67 h69 h74 h75 h77 h82 h85 h89 h114 h115 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u70 := (R u77 (R u69 (R u65 Z225 65) 69) 77)
  have u71 := (R u77 (R u69 (R u65 Z231 65) 69) 77)
  have u101 := (R u77 (R u69 (R u65 Z238 65) 69) 77)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s13136 := ⟨⟨⟨⟨⟨Z160,Z1978,Z3491,(R (R Z7127 u71 71) u89 89)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u48 Z2243 48),Z3823,Z7622⟩,⟨(R (R Z1355 u82 82) u89 89),Z2674,(R Z6738 u71 71),(R Z7713 u89 89)⟩,⟨(R u96 Z1656 96),(R Z3047 u115 115),(R (R (R Z6971 u70 70) u85 85) u89 89),(R Z7806 u101 101)⟩⟩,⟨⟨Z353,(R u112 Z2061 112),Z3561,(R Z7165 u71 71)⟩,⟨Z1044,Z2333,Z3881,(R Z7647 u85 85)⟩,⟨(R u96 Z1440 96),Z2743,(R (R (R Z6825 u55 55) u85 85) u119 119),(R Z7732 u89 89)⟩,⟨Z1796,Z3155,(R (R Z6990 u70 70) u89 89),(R (R Z7828 u55 55) u119 119)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z2112,Z3642,(R (R Z7521 u82 82) u89 89)⟩,⟨(R (R (R Z1146 u70 70) u82 82) u85 85),(R u48 Z2405 48),(R (R Z6059 u70 70) u89 89),(R Z7667 u85 85)⟩,⟨(R u32 Z1530 32),(R Z2891 u119 119),(R Z6858 u101 101),(R (R Z7755 u55 55) u119 119)⟩,⟨Z1850,(R u112 (R u96 Z3300 96) 112),(R Z7008 u70 70),Z1850⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R u74 Z2177 74),Z3761,(R Z7569 u85 85)⟩,⟨(R u96 Z1244 96),(R u112 Z2478 112),(R Z6511 u89 89),(R (R Z7689 u89 89) u101 101)⟩,⟨(R u96 Z1603 96),(R u113 Z2933 113),(R (R Z6896 u70 70) u71 71),(R (R Z7778 u55 55) u119 119)⟩,⟨(R (R Z1897 u5 5) u33 33),Z3378,(R (R Z7088 u71 71) u82 82),(R (R Z1897 u5 5) u33 33)⟩⟩⟩,⟨⟨⟨Z187,(R (R Z2025 u71 71) u101 101),Z3498,(R (R (R Z7133 u55 55) u71 71) u119 119)⟩,⟨Z992,(R u112 Z2269 112),Z3830,(R (R Z7633 u85 85) u89 89)⟩,⟨Z1375,(R (R Z2678 u114 114) u115 115),(R Z6745 u71 71),(R Z7717 u89 89)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3054,(R (R Z6975 u70 70) u85 85),(R Z7811 u101 101)⟩⟩,⟨⟨(R (R Z403 u70 70) u71 71),(R u112 Z2070 112),Z3613,(R Z7492 u82 82)⟩,⟨Z1095,(R u48 Z2350 48),Z5446,(R Z7651 u85 85)⟩,⟨(R u96 Z1450 96),(R Z2756 u50 50),(R Z6829 u89 89),(R (R Z7737 u55 55) u119 119)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z3181,(R Z6994 u70 70),Z7832⟩⟩,⟨⟨(R u77 Z648 77),(R (R Z2135 u73 73) u97 97),Z3651,(R (R (R Z7535 u55 55) u82 82) u119 119)⟩,⟨Z1160,(R u112 Z2428 112),(R (R (R Z6156 u55 55) u71 71) u119 119),(R Z7671 u85 85)⟩,⟨(R u96 Z1547 96),(R u49 Z2901 49),Z6864,Z7762⟩,⟨Z1857,Z3320,(R Z7016 u70 70),Z1857⟩⟩,⟨⟨Z894,Z2189,Z3765,(R Z7577 u85 85)⟩,⟨(R u9 Z1260 9),(R u112 Z2485 112),(R (R Z6588 u55 55) u119 119),(R (R (R Z7693 u55 55) u89 89) u119 119)⟩,⟨(R u32 Z1642 32),Z2965,(R (R (R Z6948 u70 70) u82 82) u89 89),Z7789⟩,⟨Z1932,Z3388,(R (R Z7108 u71 71) u85 85),Z1932⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R u48 Z2032 48),Z3506,(R (R Z7146 u71 71) u101 101)⟩,⟨Z1021,(R u112 Z2280 112),Z3852,(R (R Z7638 u85 85) u89 89)⟩,⟨(R u75 Z1403 75),(R u49 Z2688 49),(R Z6806 u85 85),(R (R (R Z7723 u55 55) u89 89) u119 119)⟩,⟨(R (R Z1759 u97 97) u114 114),Z3105,(R (R Z6981 u70 70) u85 85),(R Z7817 u101 101)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z2083,Z3619,(R (R Z7503 u82 82) u85 85)⟩,⟨Z1101,(R u48 Z2364 48),Z5564,(R (R (R Z7656 u55 55) u85 85) u119 119)⟩,⟨Z1471,(R Z2781 u114 114),(R Z6834 u89 89),(R (R (R Z7744 u55 55) u101 101) u119 119)⟩,⟨Z1821,Z3208,(R Z6999 u70 70),(R (R Z7849 u55 55) u119 119)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z2164,Z3668,(R (R (R Z7548 u55 55) u82 82) u119 119)⟩,⟨(R (R (R Z1200 u71 71) u85 85) u119 119),(R u112 Z2435 112),(R Z6373 u82 82),(R Z7677 u85 85)⟩,⟨(R u96 Z1560 96),(R u49 Z2908 49),Z6868,Z7767⟩,⟨Z1863,Z3335,(R Z7020 u70 70),Z1863⟩⟩,⟨⟨Z936,(R u75 Z2224 75),Z3773,Z7590⟩,⟨(R u9 Z1273 9),(R u113 Z2515 113),(R (R Z6676 u55 55) u119 119),(R (R (R Z7701 u55 55) u89 89) u119 119)⟩,⟨(R u96 Z1646 96),(R Z2993 u114 114),(R (R Z6959 u70 70) u85 85),(R Z7797 u101 101)⟩,⟨Z1948,Z3455,(R (R Z7117 u71 71) u85 85),Z1948⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R u48 Z2044 48),Z3524,(R Z7157 u71 71)⟩,⟨Z1025,Z2312,Z3874,(R Z7643 u85 85)⟩,⟨(R u32 Z1418 32),(R u113 Z2712 113),(R Z6820 u85 85),(R (R (R Z7728 u55 55) u89 89) u119 119)⟩,⟨Z1765,Z3109,(R (R Z6986 u70 70) u89 89),Z7821⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),(R u9 Z2096 9),Z3635,(R (R Z7517 u82 82) u89 89)⟩,⟨Z1114,(R u112 Z2386 112),Z6003,(R (R Z7661 u85 85) u101 101)⟩,⟨(R (R Z1514 u85 85) u89 89),Z2840,Z6841,(R (R Z7750 u55 55) u119 119)⟩,⟨Z1845,(R Z3262 u119 119),(R Z7003 u70 70),Z1845⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z2170,Z3733,(R (R (R Z7561 u55 55) u82 82) u119 119)⟩,⟨(R u96 Z1229 96),(R u112 Z2473 112),(R Z6455 u85 85),(R (R (R Z7682 u55 55) u85 85) u119 119)⟩,⟨(R u32 Z1578 32),(R u113 Z2921 113),(R (R (R Z6890 u70 70) u71 71) u89 89),(R Z7773 u101 101)⟩,⟨Z1870,Z3352,(R (R (R Z7027 u55 55) u70 70) u119 119),Z1870⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u75 Z2230 75),Z3799,(R (R (R Z7608 u55 55) u101 101) u119 119)⟩,⟨Z1316,Z2648,(R (R Z6720 u70 70) u89 89),(R (R (R (R Z7708 u55 55) u89 89) u101 101) u119 119)⟩,⟨(R u96 Z1651 96),(R Z3020 u51 51),(R Z6966 u70 70),(R Z7802 u101 101)⟩,⟨(R (R Z1973 u70 70) u101 101),Z3465,(R (R Z7122 u71 71) u89 89),(R (R Z1973 u70 70) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z1988,Z3493,(R (R Z7129 u71 71) u101 101)⟩,⟨Z989,(R u48 Z2247 48),Z3826,(R (R Z7627 u55 55) u119 119)⟩,⟨Z1360,(R (R Z2675 u114 114) u115 115),(R (R Z6740 u71 71) u101 101),(R (R (R Z7714 u55 55) u89 89) u119 119)⟩,⟨(R u96 Z1657 96),(R Z3049 u115 115),(R (R Z6972 u70 70) u85 85),(R (R (R Z7808 u55 55) u101 101) u119 119)⟩⟩,⟨⟨Z354,(R u112 Z2064 112),Z3568,(R (R (R Z7167 u55 55) u71 71) u119 119)⟩,⟨(R (R Z1065 u5 5) u17 17),(R u77 Z2334 77),Z3885,(R (R (R Z7648 u55 55) u85 85) u119 119)⟩,⟨(R u96 Z1444 96),Z2744,(R Z6826 u85 85),(R Z7733 u101 101)⟩,⟨(R (R Z1812 u97 97) u115 115),Z3156,(R (R Z6991 u70 70) u89 89),(R (R Z7829 u55 55) u119 119)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),(R (R Z2131 u73 73) u97 97),Z3644,(R Z7522 u82 82)⟩,⟨Z1148,(R u48 Z2406 48),(R (R Z6069 u70 70) u101 101),(R Z7668 u85 85)⟩,⟨(R u32 Z1531 32),Z2893,(R (R (R Z6859 u55 55) u101 101) u119 119),Z7757⟩,⟨Z1852,(R u112 (R u96 Z3306 96) 112),(R (R Z7009 u70 70) u101 101),Z1852⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z2179,Z3762,(R Z7571 u85 85)⟩,⟨(R u96 Z1245 96),(R u112 Z2479 112),(R (R (R Z6518 u55 55) u89 89) u119 119),(R Z7690 u89 89)⟩,⟨(R u96 Z1604 96),(R u113 Z2936 113),(R (R (R (R Z6897 u55 55) u70 70) u71 71) u119 119),Z7780⟩,⟨Z1924,Z3380,(R (R (R (R Z7091 u55 55) u71 71) u82 82) u119 119),Z1924⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R Z2026 u71 71) u101 101) u119 119),Z3500,(R Z7135 u71 71)⟩,⟨Z993,(R u112 Z2273 112),Z3842,(R (R (R Z7635 u85 85) u89 89) u101 101)⟩,⟨Z1378,Z2681,(R Z6747 u71 71),(R Z7718 u89 89)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3080,(R (R (R (R Z6978 u55 55) u70 70) u85 85) u119 119),(R (R (R Z7812 u55 55) u101 101) u119 119)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),(R u112 Z2071 112),Z3614,(R Z7494 u82 82)⟩,⟨Z1096,(R u48 Z2352 48),Z5473,(R (R Z7652 u85 85) u101 101)⟩,⟨(R u96 Z1456 96),(R Z2757 u50 50),(R (R Z6831 u89 89) u101 101),Z7738⟩,⟨Z1818,Z3182,(R Z6996 u70 70),(R (R Z7845 u55 55) u119 119)⟩⟩,⟨⟨(R u77 (R u69 Z653 69) 77),Z2136,Z3661,(R (R (R (R Z7542 u55 55) u82 82) u101 101) u119 119)⟩,⟨Z1162,(R u112 Z2429 112),(R (R Z6356 u82 82) u85 85),(R Z7672 u85 85)⟩,⟨(R u96 Z1549 96),(R u49 Z2902 49),(R (R Z6865 u55 55) u119 119),(R (R Z7763 u55 55) u119 119)⟩,⟨Z1858,Z3322,(R Z7017 u70 70),Z1858⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z2203,Z3767,(R Z7581 u89 89)⟩,⟨(R u9 Z1264 9),(R u112 Z2487 112),(R (R (R Z6616 u55 55) u101 101) u119 119),(R Z7695 u89 89)⟩,⟨(R u96 Z1643 96),(R Z2968 u50 50),(R (R Z6952 u70 70) u82 82),(R (R Z7791 u55 55) u119 119)⟩,⟨Z1933,Z3390,(R (R (R Z7110 u71 71) u85 85) u101 101),Z1933⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R u48 Z2035 48),Z3517,(R (R (R (R Z7148 u55 55) u71 71) u101 101) u119 119)⟩,⟨Z1022,(R u112 Z2285 112),Z3854,(R (R (R (R Z7639 u55 55) u85 85) u89 89) u119 119)⟩,⟨Z1404,(R u49 Z2698 49),Z6811,(R Z7725 u89 89)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z3106,(R (R Z6982 u70 70) u89 89),Z7818⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z2084,Z3620,(R (R Z7505 u82 82) u85 85)⟩,⟨Z1102,(R u112 Z2375 112),Z5565,(R Z7658 u85 85)⟩,⟨Z1477,(R Z2782 u114 114),(R (R (R Z6835 u55 55) u89 89) u119 119),(R Z7747 u101 101)⟩,⟨Z1822,Z3211,(R Z7000 u70 70),(R (R Z7851 u55 55) u119 119)⟩⟩,⟨⟨(R u77 (R u74 Z703 74) 77),(R u74 Z2166 74),Z3670,(R Z7550 u82 82)⟩,⟨(R u32 Z1210 32),(R u112 Z2436 112),(R Z6375 u82 82),(R (R (R Z7678 u55 55) u85 85) u119 119)⟩,⟨(R u32 Z1573 32),(R u49 Z2910 49),Z6877,(R Z7769 u101 101)⟩,⟨Z1865,Z3337,(R Z7021 u70 70),Z1865⟩⟩,⟨⟨Z941,Z2226,Z3774,Z7592⟩,⟨(R Z1276 u17 17),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R Z6700 u55 55) u119 119),(R (R Z7705 u89 89) u101 101)⟩,⟨(R u96 Z1647 96),(R Z2994 u114 114),(R Z6961 u70 70),(R Z7798 u101 101)⟩,⟨Z1962,Z3456,(R (R Z7118 u71 71) u89 89),Z1962⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R u48 Z2047 48),Z3525,(R (R (R Z7159 u55 55) u71 71) u119 119)⟩,⟨Z1035,(R Z2318 u13 13),Z3875,(R (R Z7644 u85 85) u101 101)⟩,⟨(R u32 Z1420 32),(R (R (R Z2731 u85 85) u101 101) u119 119),(R (R Z6821 u85 85) u101 101),(R (R (R Z7729 u55 55) u89 89) u119 119)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3138,(R (R Z6987 u70 70) u89 89),Z7822⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R u9 Z2099 9),Z3637,(R (R (R (R Z7518 u55 55) u82 82) u89 89) u119 119)⟩,⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R u112 Z2388 112),(R (R Z6048 u70 70) u82 82),(R (R Z7662 u85 85) u101 101)⟩,⟨(R u32 Z1520 32),(R Z2864 u55 55),Z6847,Z7751⟩,⟨Z1846,(R u48 (R u32 Z3274 32) 48),(R (R (R Z7005 u55 55) u70 70) u119 119),Z1846⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R u74 Z2171 74),Z3741,(R (R (R Z7562 u55 55) u82 82) u119 119)⟩,⟨(R u96 Z1232 96),(R u112 Z2474 112),(R (R (R Z6477 u55 55) u85 85) u119 119),(R (R (R Z7684 u55 55) u85 85) u119 119)⟩,⟨(R u32 Z1579 32),(R u113 Z2924 113),(R (R Z6891 u70 70) u71 71),(R Z7774 u101 101)⟩,⟨Z1874,Z3357,(R Z7028 u70 70),Z1874⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u75 Z2231 75),Z3810,Z7612⟩,⟨Z1322,(R (R Z2650 u50 50) u51 51),(R Z6724 u70 70),(R (R Z7710 u89 89) u101 101)⟩,⟨(R u96 Z1652 96),(R Z3023 u51 51),(R (R (R Z6967 u55 55) u70 70) u119 119),(R Z7803 u101 101)⟩,⟨(R (R Z1974 u70 70) u101 101),Z3467,(R (R Z7123 u71 71) u89 89),(R (R Z1974 u70 70) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z1990,Z3495,(R Z7130 u71 71)⟩,⟨Z990,(R u48 Z2248 48),Z3827,(R (R Z7629 u55 55) u119 119)⟩,⟨Z1369,(R (R Z2676 u114 114) u115 115),(R Z6743 u71 71),(R Z7715 u89 89)⟩,⟨(R u96 Z1658 96),(R Z3050 u115 115),(R (R Z6973 u70 70) u85 85),(R Z7809 u101 101)⟩⟩,⟨⟨Z378,(R u112 Z2065 112),Z3589,(R Z7171 u71 71)⟩,⟨(R (R Z1067 u5 5) u17 17),(R u77 Z2340 77),Z4804,(R Z7649 u85 85)⟩,⟨(R u96 Z1445 96),Z2750,(R Z6827 u85 85),Z7734⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z3158,(R Z6992 u70 70),Z7830⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),(R (R Z2133 u73 73) u97 97),Z3645,(R Z7524 u82 82)⟩,⟨Z1149,(R u48 Z2409 48),(R (R Z6071 u70 70) u101 101),(R (R (R Z7669 u55 55) u85 85) u119 119)⟩,⟨(R u32 Z1532 32),(R u49 Z2895 49),(R Z6862 u101 101),(R (R Z7759 u55 55) u119 119)⟩,⟨Z1854,(R u112 (R u96 Z3309 96) 112),(R (R Z7010 u70 70) u101 101),Z1854⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R u74 Z2180 74),Z3763,(R Z7573 u85 85)⟩,⟨(R u96 Z1247 96),(R u112 Z2483 112),(R (R (R Z6520 u55 55) u89 89) u119 119),(R Z7691 u89 89)⟩,⟨(R u96 Z1606 96),Z2946,(R (R Z6899 u70 70) u71 71),Z7781⟩,⟨Z1930,Z3384,(R Z7101 u71 71),Z1930⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R (R Z2027 u71 71) u101 101) u119 119),Z3501,(R Z7136 u71 71)⟩,⟨Z1005,(R u112 Z2274 112),Z3847,(R (R Z7636 u85 85) u89 89)⟩,⟨(R u75 Z1394 75),(R u49 Z2686 49),(R Z6799 u82 82),(R (R (R Z7719 u55 55) u89 89) u119 119)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3092,(R (R Z6979 u70 70) u85 85),(R (R (R Z7813 u55 55) u101 101) u119 119)⟩⟩,⟨⟨(R u74 Z498 74),(R u112 Z2074 112),Z3617,(R (R (R Z7497 u55 55) u82 82) u119 119)⟩,⟨Z1099,(R u48 Z2359 48),Z5486,(R Z7653 u85 85)⟩,⟨(R u96 Z1457 96),(R Z2759 u50 50),(R Z6832 u89 89),Z7739⟩,⟨Z1819,Z3189,(R (R (R Z6997 u55 55) u70 70) u119 119),Z7847⟩⟩,⟨⟨(R u77 (R u69 Z659 69) 77),Z2144,Z3663,(R Z7546 u82 82)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u119 119),(R u112 Z2432 112),(R (R Z6357 u82 82) u89 89),(R (R (R Z7674 u55 55) u85 85) u119 119)⟩,⟨(R u96 Z1557 96),(R u49 Z2904 49),Z6866,(R (R Z7764 u55 55) u119 119)⟩,⟨Z1859,Z3326,(R (R (R Z7018 u55 55) u70 70) u119 119),Z1859⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z2217,Z3769,(R (R (R Z7584 u55 55) u89 89) u119 119)⟩,⟨(R u9 Z1266 9),(R u49 Z2499 49),(R (R Z6638 u55 55) u119 119),(R Z7696 u89 89)⟩,⟨(R u96 Z1644 96),(R Z2970 u50 50),(R (R (R (R Z6955 u55 55) u70 70) u82 82) u119 119),(R (R Z7793 u55 55) u119 119)⟩,⟨Z1934,Z3395,(R (R Z7111 u71 71) u85 85),Z1934⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R u48 Z2039 48),Z3519,(R (R Z7151 u71 71) u101 101)⟩,⟨Z1023,(R u112 Z2286 112),Z3866,(R (R Z7640 u85 85) u89 89)⟩,⟨(R u75 Z1406 75),(R u49 Z2699 49),(R (R Z6818 u85 85) u89 89),(R Z7726 u89 89)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z3107,(R (R (R Z6984 u70 70) u89 89) u101 101),(R (R Z7819 u55 55) u119 119)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R u9 Z2090 9),Z3632,(R (R (R (R Z7508 u55 55) u82 82) u85 85) u119 119)⟩,⟨Z1104,(R u112 Z2376 112),(R Z5957 u71 71),(R Z7659 u85 85)⟩,⟨Z1484,(R Z2783 u114 114),(R Z6837 u89 89),Z7748⟩,⟨Z1828,(R Z3235 u55 55),(R (R Z7001 u70 70) u101 101),Z7852⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z2167,Z3675,(R (R (R Z7553 u55 55) u82 82) u119 119)⟩,⟨(R u32 Z1219 32),(R u48 Z2471 48),(R (R (R Z6388 u55 55) u82 82) u119 119),(R Z7679 u85 85)⟩,⟨(R u32 Z1574 32),(R u49 Z2911 49),Z6882,(R Z7771 u101 101)⟩,⟨Z1866,Z3339,(R Z7022 u70 70),Z1866⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R u75 Z2228 75),Z3793,(R (R Z7593 u55 55) u119 119)⟩,⟨Z1307,Z2628,(R (R Z6713 u70 70) u71 71),(R (R Z7706 u89 89) u101 101)⟩,⟨(R u96 Z1649 96),(R Z2996 u114 114),(R Z6962 u70 70),(R (R (R Z7799 u55 55) u101 101) u119 119)⟩,⟨Z1967,Z3458,(R (R (R Z7120 u71 71) u89 89) u101 101),Z1967⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R u48 Z2050 48),Z3553,(R Z7162 u71 71)⟩,⟨(R Z1037 u82 82),Z2327,Z3878,(R Z7645 u85 85)⟩,⟨(R u32 Z1430 32),Z2734,(R Z6822 u85 85),(R Z7730 u89 89)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3152,(R (R (R (R Z6988 u55 55) u70 70) u89 89) u119 119),(R (R Z7823 u55 55) u119 119)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R u9 Z2102 9),Z3639,(R (R Z7519 u82 82) u89 89)⟩,⟨(R (R (R Z1144 u70 70) u82 82) u85 85),(R u112 Z2389 112),(R (R Z6056 u70 70) u85 85),(R (R (R (R Z7663 u55 55) u85 85) u101 101) u119 119)⟩,⟨(R u32 Z1521 32),(R Z2865 u55 55),Z6851,Z7752⟩,⟨Z1847,(R u48 (R u32 Z3280 32) 48),(R Z7006 u70 70),Z1847⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R u74 Z2172 74),Z3756,(R (R (R Z7563 u55 55) u82 82) u119 119)⟩,⟨(R u96 Z1235 96),(R u112 Z2475 112),(R (R (R Z6480 u55 55) u85 85) u119 119),(R Z7685 u85 85)⟩,⟨(R u96 Z1599 96),(R u113 Z2927 113),(R (R (R Z6893 u70 70) u71 71) u101 101),(R Z7775 u101 101)⟩,⟨(R (R Z1894 u5 5) u33 33),Z3372,(R Z7030 u70 70),(R (R Z1894 u5 5) u33 33)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z2232,Z3813,(R (R Z7614 u55 55) u119 119)⟩,⟨Z1325,(R (R Z2651 u50 50) u51 51),(R Z6725 u70 70),(R (R Z7711 u89 89) u101 101)⟩,⟨(R u96 Z1653 96),(R Z3025 u51 51),(R Z6968 u70 70),(R (R (R Z7804 u55 55) u101 101) u119 119)⟩,⟨(R (R Z1975 u70 70) u101 101),Z3488,(R (R (R (R Z7124 u55 55) u71 71) u89 89) u119 119),(R (R Z1975 u70 70) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R Z2024 u101 101) u119 119),Z3496,(R Z7132 u71 71)⟩,⟨Z991,(R u48 Z2253 48),Z3829,Z7630⟩,⟨Z1371,(R (R Z2677 u114 114) u115 115),(R (R (R Z6744 u55 55) u71 71) u119 119),(R Z7716 u89 89)⟩,⟨Z1712,Z3052,(R (R (R Z6974 u70 70) u85 85) u101 101),(R Z7810 u101 101)⟩⟩,⟨⟨(R (R Z401 u70 70) u71 71),(R u112 Z2067 112),Z3591,(R Z7172 u71 71)⟩,⟨(R (R Z1068 u5 5) u17 17),(R u48 Z2349 48),Z5422,(R Z7650 u85 85)⟩,⟨(R u96 Z1446 96),Z2754,(R Z6828 u85 85),Z7736⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z3163,(R (R Z6993 u70 70) u101 101),Z7831⟩⟩,⟨⟨(R u77 (R u69 Z646 69) 77),(R (R Z2134 u73 73) u97 97),Z3649,(R (R (R Z7527 u55 55) u82 82) u119 119)⟩,⟨Z1159,(R u48 Z2410 48),(R (R (R Z6088 u55 55) u70 70) u119 119),(R Z7670 u85 85)⟩,⟨(R u32 Z1535 32),(R u49 Z2898 49),Z6863,Z7761⟩,⟨Z1856,(R u112 (R u96 Z3310 96) 112),(R (R (R (R Z7012 u55 55) u70 70) u101 101) u119 119),Z1856⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R u74 Z2182 74),Z3764,(R (R (R Z7574 u55 55) u85 85) u119 119)⟩,⟨(R u9 Z1257 9),(R u112 Z2484 112),Z6543,(R Z7692 u89 89)⟩,⟨(R u96 Z1607 96),Z2962,(R (R Z6900 u70 70) u71 71),(R (R Z7783 u55 55) u119 119)⟩,⟨Z1931,Z3385,(R (R (R Z7103 u55 55) u71 71) u119 119),Z1931⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R (R Z2029 u71 71) u101 101) u119 119),Z3505,(R (R (R Z7141 u55 55) u71 71) u119 119)⟩,⟨Z1008,(R u112 Z2279 112),Z3849,(R (R Z7637 u85 85) u89 89)⟩,⟨Z1395,(R u49 Z2687 49),(R (R (R Z6802 u55 55) u82 82) u119 119),(R Z7721 u89 89)⟩,⟨Z1749,Z3101,(R (R Z6980 u70 70) u85 85),(R (R (R Z7814 u55 55) u101 101) u119 119)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R u112 Z2076 112),Z3618,(R (R (R Z7501 u82 82) u85 85) u89 89)⟩,⟨Z1100,(R u48 Z2360 48),Z5487,(R Z7654 u85 85)⟩,⟨Z1466,Z2768,(R Z6833 u89 89),Z7740⟩,⟨Z1820,Z3207,(R Z6998 u70 70),Z7848⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),(R Z2159 u10 10),Z3665,(R Z7547 u82 82)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u119 119),(R u112 Z2433 112),(R (R Z6359 u82 82) u89 89),(R Z7676 u85 85)⟩,⟨(R u96 Z1558 96),(R u49 Z2907 49),Z6867,(R (R Z7765 u55 55) u119 119)⟩,⟨Z1860,Z3328,(R Z7019 u70 70),Z1860⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u75 Z2219 75),Z3771,Z7588⟩,⟨(R u9 Z1270 9),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R Z6640 u55 55) u119 119),(R Z7700 u89 89)⟩,⟨(R u96 Z1645 96),(R Z2971 u50 50),(R (R Z6956 u70 70) u82 82),Z7794⟩,⟨Z1943,Z3436,(R (R (R (R Z7114 u55 55) u71 71) u85 85) u119 119),Z1943⟩⟩⟩,⟨⟨⟨Z310,(R u48 Z2041 48),Z3521,(R (R (R Z7154 u55 55) u71 71) u119 119)⟩,⟨Z1024,Z2295,Z3868,(R (R Z7642 u85 85) u89 89)⟩,⟨(R Z1408 u89 89),(R u49 Z2700 49),(R Z6819 u85 85),(R (R (R Z7727 u55 55) u89 89) u119 119)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z3108,(R (R Z6985 u70 70) u89 89),Z7820⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R u9 Z2093 9),Z3633,(R (R Z7512 u82 82) u89 89)⟩,⟨Z1105,(R u112 Z2385 112),Z6001,(R (R Z7660 u85 85) u101 101)⟩,⟨(R Z1489 u13 13),(R Z2785 u114 114),(R Z6838 u89 89),Z7749⟩,⟨Z1834,(R Z3261 u119 119),(R Z7002 u70 70),Z1834⟩⟩,⟨⟨(R u77 (R u75 Z763 75) 77),(R u74 Z2169 74),Z3715,(R (R (R Z7557 u55 55) u82 82) u119 119)⟩,⟨(R u32 Z1221 32),(R u112 Z2472 112),(R (R Z6436 u55 55) u119 119),(R Z7681 u85 85)⟩,⟨(R u32 Z1575 32),(R u49 Z2913 49),(R (R (R Z6889 u70 70) u71 71) u85 85),(R (R (R Z7772 u55 55) u101 101) u119 119)⟩,⟨Z1869,Z3351,(R (R (R Z7023 u55 55) u70 70) u119 119),Z1869⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z2229,Z3794,Z7598⟩,⟨Z1312,Z2647,(R (R Z6719 u70 70) u85 85),(R (R Z7707 u89 89) u101 101)⟩,⟨(R u96 Z1650 96),Z2999,(R Z6964 u70 70),(R Z7800 u101 101)⟩,⟨(R (R Z1972 u70 70) u101 101),Z3462,(R (R Z7121 u71 71) u89 89),(R (R Z1972 u70 70) u101 101)⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R u112 Z2058 112),Z3557,(R Z7164 u71 71)⟩,⟨(R Z1041 u82 82),(R u77 Z2328 77),Z3880,(R Z7646 u85 85)⟩,⟨(R u32 Z1432 32),Z2742,(R Z6823 u85 85),(R Z7731 u89 89)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z3154,(R (R Z6989 u70 70) u89 89),(R (R Z7827 u55 55) u119 119)⟩⟩,⟨⟨Z565,Z2110,Z3641,(R (R Z7520 u82 82) u89 89)⟩,⟨(R (R Z1145 u70 70) u85 85),(R u48 Z2402 48),(R (R Z6057 u70 70) u89 89),(R (R Z7666 u85 85) u101 101)⟩,⟨(R u32 Z1523 32),(R Z2890 u119 119),(R Z6856 u101 101),Z7753⟩,⟨Z1848,(R u48 (R u32 Z3284 32) 48),(R Z7007 u70 70),Z1848⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z2176,Z3758,(R Z7568 u85 85)⟩,⟨(R u96 Z1236 96),(R u112 Z2477 112),(R Z6509 u89 89),(R Z7686 u85 85)⟩,⟨(R u96 Z1602 96),(R u113 Z2930 113),(R (R Z6894 u70 70) u71 71),Z7777⟩,⟨(R (R Z1896 u5 5) u33 33),Z3375,(R (R (R Z7031 u55 55) u70 70) u119 119),(R (R Z1896 u5 5) u33 33)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u75 Z2235 75),Z3817,(R (R Z7619 u55 55) u119 119)⟩,⟨(R Z1330 u10 10),(R (R Z2652 u50 50) u51 51),(R Z6728 u70 70),(R Z7712 u89 89)⟩,⟨(R u96 Z1655 96),Z3035,(R Z6970 u70 70),(R Z7805 u101 101)⟩,⟨Z1977,Z3489,(R (R Z7125 u71 71) u89 89),Z1977⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13136 ok13136)
