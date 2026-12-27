import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s24099 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 1135039055815114787) (lf 2113570) (lf 2113570)) (node (lf 1450033) (lf 9371900865823608832078) (lf 1450033) (lf 1450033)) (lf 5436416017) (lf 69827243630651)) (node (node (lf 96217938927759) (lf 7895963151853741735960) (lf 96217938927759) (lf 96217938927759)) (node (lf 135801968418967) (lf 137448349712396) (lf 135801968418967) (lf 135801968418967)) (lf 1108007568553951382) (lf 3449251)) (node (node (lf 7896026202252887867526) (lf 6862999529118679597084) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228309023) (lf 91269800181786) (lf 4228309023) (lf 4228309023)) (lf 14832803997) (lf 3440955)) (node (node (lf 1351717) (lf 7822257249148155150376) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 134153572876356) (lf 120410416455883) (lf 120410416455883)) (lf 69826438324303) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 7379400270195359711248) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653521) (lf 78074452492296) (lf 11879653521) (lf 11879653521)) (lf 185823505580115) (lf 68727732084845)) (node (node (lf 10035389073414974177288) (lf 8855256894083166552088) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16711622839) (lf 97866064740366) (lf 16711622839) (lf 16711622839)) (lf 14564368585) (lf 3277077)) (node (node (lf 50029859676187) (lf 9298086840443081441308) (lf 50029859676187) (lf 50029859676187)) (node (lf 466993) (lf 9076743924857162055706) (lf 466993) (lf 466993)) (lf 14967070927) (lf 3211591)) (node (node (lf 100617059377319) (lf 9371909852132142661672) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912724082885) (lf 1933420) (lf 114912724082885) (lf 114912724082885)) (lf 1657386792661942320) (lf 3416479))) (node (node (node (lf 9597722763) (lf 7600959357463881646096) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 130851011411976) (lf 1482805) (lf 1482805)) (lf 5973385285) (lf 1139548161054572732)) (node (node (lf 12013723795) (lf 9298113859841822457880) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393267) (lf 7231817313704694988822) (lf 138001394393267) (lf 138001394393267)) (lf 138003542139091) (lf 3440925)) (node (node (lf 8043618172539944263818) (lf 7600833264370896437278) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 116561924391109) (lf 107763280150566) (lf 116561924391109) (lf 116561924391109)) (lf 1810641) (lf 3277139)) (node (node (lf 828759099802173604) (lf 9371756731943835041836) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8707854109071898132676) (lf 8781532982476628590642) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 138555110105300) (lf 900799095143424016))) (node (node (node (lf 774704907479523466) (lf 7895909108658213191704) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1499191) (lf 6567716507153875517452) (lf 1499191) (lf 1499191)) (lf 65426915254295) (lf 1148555360443678910)) (node (node (lf 47830836387863) (lf 6420223628153316507676) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107381) (lf 7453286328980669349910) (lf 12685107381) (lf 12685107381)) (lf 9224362949183415074970) (lf 3260711)) (node (node (lf 10551960982613777399830) (lf 9371873817837565493278) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 119310502109321) (lf 130853024677926) (lf 119310502109321) (lf 119310502109321)) (lf 62129722712109) (lf 3195235)) (node (node (lf 1062952877965025420) (lf 8043618184630142189620) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 131405532717199) (lf 9224444001326417690692) (lf 131405532717199) (lf 131405532717199)) (lf 16577650871) (lf 1080959575597105187)))) (node (node (node (node (lf 9799024774) (lf 5829855753602429288464) (lf 9799024774) (lf 9799024774)) (node (lf 7583703087) (lf 8855401042256591503444) (lf 7583703087) (lf 7583703087)) (lf 16174948559) (lf 13946297033705294348346)) (node (node (lf 113811198828687) (lf 6641602569237720039448) (lf 113811198828687) (lf 113811198828687)) (node (lf 9076653869361651925142) (lf 9224443970540092112908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8120901719) (lf 3178761)) (node (node (lf 1677910025) (lf 9297978754052024352796) (lf 1677910025) (lf 1677910025)) (node (lf 8523341855) (lf 111061009776666) (lf 8523341855) (lf 8523341855)) (lf 1826911) (lf 3375425)) (node (node (lf 1315079681447600162) (lf 8855337967672552390696) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 119860593524939) (lf 1654858) (lf 119860593524939) (lf 119860593524939)) (lf 13503584176538449985582) (lf 3424633))) (node (node (node (lf 1188989886728962057) (lf 9297861653864642740240) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 32439284441139) (lf 82472499068936) (lf 32439284441139) (lf 32439284441139)) (lf 120410819158163) (lf 14020088513050138345532)) (node (node (lf 79724190736521) (lf 7600959361861928157208) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416524441) (lf 1163278) (lf 12416524441) (lf 12416524441)) (lf 14564270233) (lf 3293463)) (node (node (lf 1270064576834273307) (lf 9371900838335818137628) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1564849) (lf 9076870025646728658970) (lf 1564849) (lf 1564849)) (lf 17114587351) (lf 3424585)) (node (node (lf 1384489) (lf 6641611587432091074604) (lf 1384489) (lf 1384489)) (node (lf 130305886871749) (lf 2048122) (lf 130305886871749) (lf 130305886871749)) (lf 132507191877809) (lf 3539325))) (node (node (node (lf 13624270987) (lf 9298059812248247402512) (lf 13624270987) (lf 13624270987)) (node (lf 7852171315) (lf 97865662087176) (lf 7852171315) (lf 7852171315)) (lf 121510330785989) (lf 69827243729007)) (node (node (lf 14161436819) (lf 9371909843336049639448) (lf 14161436819) (lf 14161436819)) (node (lf 138001528610971) (lf 91269531746326) (lf 138001528610971) (lf 138001528610971)) (lf 138003676356819) (lf 3359007)) (node (node (lf 1946378253) (lf 8043591150937750011934) (lf 1946378253) (lf 1946378253)) (node (lf 14228750533) (lf 130853024677926) (lf 14228750533) (lf 14228750533)) (lf 23757406242) (lf 3391835)) (node (node (lf 33538124849165) (lf 7822239238048180518958) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 8781560004074392862770) (lf 1695823) (lf 1695823)) (lf 2023543) (lf 954846689523687448))) (node (node (node (lf 918828892453732493) (lf 6198817661073102192664) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 65424633258007) (lf 84671790792716) (lf 65424633258007) (lf 65424633258007)) (lf 65426781003799) (lf 3162371)) (node (node (lf 1252047979033067543) (lf 7895963154052764991516) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685058221) (lf 9002893895968383074326) (lf 12685058221) (lf 12685058221)) (lf 8389369947) (lf 3457325)) (node (node (lf 105014032031895) (lf 9371909846634584522782) (lf 105014032031895) (lf 105014032031895)) (node (lf 118760746287240) (lf 115460666966066) (lf 118760746287240) (lf 118760746287240)) (lf 68726792233005) (lf 3342691)) (node (node (lf 61026049777679) (lf 9371873831031705026614) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071971074416656526) (lf 8781713139655863271498) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1693419988264353848) (lf 1116992771199516707)))) (node (node (node (node (lf 10134610055) (lf 7379382255796850196496) (lf 10134610055) (lf 10134610055)) (node (lf 7583703057) (lf 9298239993616737894484) (lf 7583703057) (lf 7583703057)) (lf 14027432081) (lf 139105067032763)) (node (node (lf 7600842271574581174410) (lf 7600842268271616311320) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8120639543) (lf 82472901722126) (lf 8120639543) (lf 8120639543)) (lf 5973385241) (lf 3293453)) (node (node (lf 119307280507017) (lf 7600959364060951412764) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325179) (lf 130852219371546) (lf 17114325179) (lf 17114325179)) (lf 6376087583) (lf 3506497)) (node (node (lf 11544101029) (lf 8855364989270316662824) (lf 11544101029) (lf 11544101029)) (node (lf 119860593516682) (lf 135253487173706) (lf 119860593516682) (lf 119860593516682)) (lf 140203907735727) (lf 3539321))) (node (node (node (lf 110511187435657) (lf 7379454313390888255504) (lf 110511187435657) (lf 110511187435657)) (node (lf 1378133375436873762) (lf 84671522357256) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 119861130453138) (lf 139105067245757)) (node (node (lf 97316510998665) (lf 9298059816646293913624) (lf 97316510998665) (lf 97316510998665)) (node (lf 67624059232307) (lf 135249460641806) (lf 67624059232307) (lf 67624059232307)) (lf 52232909905947) (lf 3424537)) (node (node (lf 120409073885339) (lf 9298239962830412316700) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466222612656) (lf 9002758795676143108132) (lf 104466222612656) (lf 104466222612656)) (lf 17114587295) (lf 3244363)) (node (node (lf 10920724719606218145800) (lf 7379508371979579588652) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 130305886871693) (lf 137454792163436) (lf 130305886871693) (lf 130305886871693)) (lf 2007157) (lf 3441023))) (node (node (node (lf 42333143965709) (lf 9298113855443775946768) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915996995749) (lf 130851011411976) (lf 103915996995749) (lf 103915996995749)) (lf 990910679573217476) (lf 14093884494345342271550)) (node (node (lf 5704687641) (lf 6420178592157042720796) (lf 5704687641) (lf 5704687641)) (node (lf 1126004373065261210) (lf 115458787917846) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 138003407855819) (lf 3490079)) (node (node (lf 103364630364300) (lf 9297978755151535980574) (lf 103364630364300) (lf 103364630364300)) (node (lf 21878194248) (lf 7748515307749944885286) (lf 21878194248) (lf 21878194248)) (lf 16510730406) (lf 3375457)) (node (node (lf 130304007577765) (lf 9298086850338686091310) (lf 130304007577765) (lf 130304007577765)) (node (lf 61028197556239) (lf 134152364916786) (lf 61028197556239) (lf 61028197556239)) (lf 69826975031351) (lf 783713199668355102))) (node (node (node (lf 43433863553039) (lf 7822131139562495524888) (lf 43433863553039) (lf 43433863553039)) (node (lf 101717107957911) (lf 107761535320076) (lf 101717107957911) (lf 101717107957911)) (lf 135804653068499) (lf 3227907)) (node (node (lf 118208171548823) (lf 7600833263271384809500) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091053) (lf 9076707893861119770646) (lf 16980091053) (lf 16980091053)) (lf 6241755165) (lf 3195187)) (node (node (lf 855771350710796430) (lf 6641602578033813061672) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 58829174317131) (lf 134152364916786) (lf 58829174317131) (lf 58829174317131)) (lf 138554573168844) (lf 3457393)) (node (node (lf 131403519221903) (lf 8855337977568157040698) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465229) (lf 135254024044626) (lf 5436465229) (lf 5436465229)) (lf 136905641107641) (lf 1080977167783411747)))) (node (node (node (node (lf 1122313) (lf 9297843639466133225488) (lf 1122313) (lf 1122313)) (node (lf 16174686383) (lf 9372081028500401651824) (lf 16174686383) (lf 16174686383)) (lf 1728595) (lf 1144052860663316666)) (node (node (lf 9346855575561) (lf 7379517368183718068248) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639513) (lf 8781343811501069385742) (lf 8120639513) (lf 8120639513)) (lf 14564384981) (lf 3457297)) (node (node (lf 972878684850667656) (lf 9298059818845317169180) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819226783) (lf 7231925402294775332890) (lf 12819226783) (lf 12819226783)) (lf 8523604047) (lf 3260741)) (node (node (lf 30239724216359) (lf 9298113868637915480104) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551710733) (lf 130855977467986) (lf 59928551710733) (lf 59928551710733)) (lf 1144046262788145326) (lf 3277179))) (node (node (node (lf 900803498022609030) (lf 9297915697060171284496) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 102266796671155) (lf 111059801817096) (lf 102266796671155) (lf 102266796671155)) (lf 6241820755) (lf 139104664527037)) (node (node (lf 936845489248256140) (lf 9298086838244058185752) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11585104751533025091634) (lf 130851414065166) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 67626072629275) (lf 3244315)) (node (node (lf 120409073868939) (lf 7895963155152276619294) (lf 120409073868939) (lf 120409073868939)) (node (lf 178125984563269) (lf 135250937036836) (lf 178125984563269) (lf 178125984563269)) (lf 1827037) (lf 3539277)) (node (node (lf 97318121824393) (lf 7896017206044386557996) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306960629957) (lf 135256305746036) (lf 130306960629957) (lf 130306960629957)) (lf 139104933028053) (lf 684626310546522128))) (node (node (node (lf 1207006484530167821) (lf 6715317487938654404632) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 134702859460773) (lf 78074720927756) (lf 134702859460773) (lf 134702859460773)) (lf 1098999269854716100) (lf 140204578824415)) (node (node (lf 151738242203672) (lf 7600770212876601507868) (lf 151738242203672) (lf 151738242203672)) (node (lf 4094124061) (lf 134150485868566) (lf 4094124061) (lf 4094124061)) (lf 9224371956933029675210) (lf 3260709)) (node (node (lf 120958896808076) (lf 9371846796239801221150) (lf 120958896808076) (lf 120958896808076)) (node (lf 5973286981) (lf 111061815083046) (lf 5973286981) (lf 5973286981)) (lf 8255299691) (lf 3490145)) (node (node (lf 130303739076749) (lf 9371900848231422787630) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858300559) (lf 9076743947946906239044) (lf 114912858300559) (lf 114912858300559)) (lf 140204444672215) (lf 918828887084204067))) (node (node (node (lf 1216014783430656015) (lf 9371657641756916432920) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 105015642841239) (lf 129751768203276) (lf 105015642841239) (lf 105015642841239)) (lf 1108007568621101266) (lf 3293443)) (node (node (lf 118209782210711) (lf 7822203199355556839452) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341815) (lf 130851950936086) (lf 4228341815) (lf 4228341815)) (lf 16980353243) (lf 3359031)) (node (node (lf 999903581552427150) (lf 9297942731852075089960) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1486237360290627659) (lf 115461874925636) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 1957999) (lf 3277173)) (node (node (lf 1071961176731410598) (lf 9298113886230101524552) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 5436448841) (lf 136905573990584) (lf 1144030862041055267))))) (node (node (node (node (node (lf 1138823) (lf 1144046255204073507) (lf 1138823) (lf 1138823)) (node (lf 3288719405) (lf 9298122896727891165262) (lf 3288719405) (lf 3288719405)) (lf 7583965201) (lf 69827243499579)) (node (node (lf 113810124972175) (lf 8855193843688383250456) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015642742935) (lf 7748434228663000907788) (lf 105015642742935) (lf 105015642742935)) (lf 1777753) (lf 3482023)) (node (node (lf 7896026205551489900678) (lf 8043591149838238384156) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8523341879) (lf 8781397861293667696666) (lf 8523341879) (lf 8523341879)) (lf 16980353229) (lf 3473723)) (node (node (lf 29140078370853) (lf 7600959370658021179432) (lf 29140078370853) (lf 29140078370853)) (node (lf 113813212455051) (lf 135253084520516) (lf 113813212455051) (lf 113813212455051)) (lf 69826438094895) (lf 3277175))) (node (node (node (lf 1188972293469110281) (lf 7600761199080276983824) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 16174686377) (lf 78074452492296) (lf 16174686377) (lf 16174686377)) (lf 185823505596499) (lf 14020088513050675347548)) (node (node (lf 10035389090457605750796) (lf 9297978751853001097240) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12416622761) (lf 107761669537806) (lf 12416622761) (lf 12416622761)) (lf 16711885013) (lf 3326229)) (node (node (lf 50031738724379) (lf 9371873816738053865500) (lf 50031738724379) (lf 50031738724379)) (node (lf 1441185969646010416) (lf 129752707727386) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 17114587355) (lf 3260743)) (node (node (lf 11745435815) (lf 9298239969427482083368) (lf 11745435815) (lf 11745435815)) (node (lf 130306155323595) (lf 1949806) (lf 130306155323595) (lf 130306155323595)) (lf 1657386792527724592) (lf 3441021))) (node (node (node (lf 10403029131) (lf 7822320286348798918672) (lf 10403029131) (lf 10403029131)) (node (lf 33538661834789) (lf 134149546344456) (lf 33538661834789) (lf 33538661834789)) (lf 7852433477) (lf 1139548160517701820)) (node (node (lf 14161207443) (lf 9371900836136794882072) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393243) (lf 7748326147769501958166) (lf 138001394393243) (lf 138001394393243)) (lf 121510733439131) (lf 3473693)) (node (node (lf 8043618171440365453450) (lf 7822203200455068467230) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 116561924391109) (lf 111061815083046) (lf 116561924391109) (lf 116561924391109)) (lf 1777873) (lf 3293523)) (node (node (lf 828759099802173576) (lf 7822347323339725979692) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8117504253868195217548) (lf 9076680887656518287410) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 138555110105268) (lf 927820693310300176))) (node (node (node (lf 918820095555379338) (lf 8855139800492854706200) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 34638307680295) (lf 7231799293808627335180) (lf 34638307680295) (lf 34638307680295)) (lf 6376054867) (lf 1148555360443547838)) (node (node (lf 47832447000599) (lf 7379454319987958022172) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107373) (lf 97866601611286) (lf 12685107373) (lf 12685107373)) (lf 9224371956382669815962) (lf 3309863)) (node (node (lf 10551960982613777399822) (lf 7896161313535881281566) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 118761216090308) (lf 9003083055948826001446) (lf 118761216090308) (lf 118761216090308)) (lf 68727060930637) (lf 3228003)) (node (node (lf 1062952877763625100) (lf 7896107283534492270646) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 131406606491791) (lf 129755928952906) (lf 131406606491791) (lf 131406606491791)) (lf 1144050661371592886) (lf 1144009971319816227)))) (node (node (node (node (lf 9597689991) (lf 6198790635077291409424) (lf 9597689991) (lf 9597689991)) (node (lf 3288703017) (lf 9150548947436481200212) (lf 3288703017) (lf 3288703017)) (lf 14027448465) (lf 13946306040904549089338)) (node (node (lf 6420178585566483398790) (lf 7822194189957278826520) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076653869361651826838) (lf 5682272792713718054926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 5973401625) (lf 3211529)) (node (node (lf 3825410071) (lf 9371765730346996776988) (lf 3825410071) (lf 3825410071)) (node (lf 12819325111) (lf 115459056353306) (lf 12819325111) (lf 12819325111)) (lf 6376087639) (lf 3408193)) (node (node (lf 99517413531813) (lf 9298059825442386935848) (lf 99517413531813) (lf 99517413531813)) (node (lf 981897982156300426) (lf 129755928952906) (lf 981897982156300426) (lf 981897982156300426)) (lf 17114734831) (lf 3449251))) (node (node (node (lf 92918464454791) (lf 9371648630159615164432) (lf 92918464454791) (lf 92918464454791)) (node (lf 11289668611578937106466) (lf 6051225685288554807304) (lf 11289668611578937106466) (lf 11289668611578937106466)) (lf 119861130461395) (lf 14020088509751603462204)) (node (node (lf 97316511015053) (lf 7822320290746845429784) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622825) (lf 129751902421006) (lf 16711622825) (lf 16711622825)) (lf 16711884953) (lf 3326231)) (node (node (lf 1270064576834289691) (lf 8855401011470265925660) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1548473) (lf 9224443978236673507354) (lf 1548473) (lf 1548473)) (lf 14967038111) (lf 3457353)) (node (node (lf 26940786663461) (lf 7600842279266732589100) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713566560397) (lf 130857722298476) (lf 112713566560397) (lf 112713566560397)) (lf 1085498367919390896) (lf 3359103))) (node (node (node (lf 13624369291) (lf 7822347307946563190800) (lf 13624369291) (lf 13624369291)) (node (lf 7852171301) (lf 107761266884616) (lf 7852171301) (lf 7852171301)) (lf 134704470319301) (lf 14093884496544902529086)) (node (node (lf 945853788618670227) (lf 9298239960631389061144) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 138001260109979) (lf 97866601611286) (lf 138001260109979) (lf 138001260109979)) (lf 122610245066907) (lf 3408159)) (node (node (lf 10478164998020038606860) (lf 7379517371482252951582) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 5839118409) (lf 134151559610406) (lf 5839118409) (lf 5839118409)) (lf 2023663) (lf 3490139)) (node (node (lf 59926403915789) (lf 7822320302841473335342) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465167) (lf 115460666966066) (lf 5436465167) (lf 5436465167)) (lf 69827109511255) (lf 963853888912646168))) (node (node (node (lf 1171471) (lf 6420178589958019465240) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 91268860657676) (lf 65424633159703) (lf 65424633159703)) (lf 7986667543) (lf 3187075)) (node (node (lf 1252047979033116695) (lf 9297915703657241051164) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685058205) (lf 9076680872263355498518) (lf 12685058205) (lf 12685058205)) (lf 6241869853) (lf 3457327)) (node (node (lf 105014032031887) (lf 9298239963929923944478) (lf 105014032031887) (lf 105014032031887)) (node (lf 118761216090248) (lf 1458226) (lf 118761216090248) (lf 118761216090248)) (lf 139104396091597) (lf 3285391)) (node (node (lf 11142328850567662002190) (lf 7896161326730020814902) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1071978771065200782) (lf 9224434997425697816650) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 1693419988130136120) (lf 1144014369366392867)))) (node (node (node (node (lf 11208351879) (lf 7600743184681767469072) (lf 11208351879) (lf 11208351879)) (node (lf 11879702701) (lf 9372026969911710318676) (lf 11879702701) (lf 11879702701)) (lf 16174948553) (lf 140204578660539)) (node (node (lf 7600842271574581174406) (lf 7822203197156533583896) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3825639465) (lf 9076473702282449567758) (lf 3825639465) (lf 3825639465)) (lf 8120901705) (lf 3211535)) (node (node (lf 119309428007063) (lf 7822320292945868685340) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819292335) (lf 134150754304026) (lf 12819292335) (lf 12819292335)) (lf 6376054863) (lf 3522881)) (node (node (lf 12080971941) (lf 9298086847040151207976) (lf 12080971941) (lf 12080971941)) (node (lf 1679437) (lf 137452510462026) (lf 1679437) (lf 1679437)) (lf 132507191861423) (lf 3187075))) (node (node (node (lf 110512261177481) (lf 7600815242275805528080) (lf 110512261177481) (lf 110512261177481)) (node (lf 102816619602099) (lf 90169080578056) (lf 102816619602099) (lf 102816619602099)) (lf 1744981) (lf 139105067180253)) (node (node (lf 114908697043081) (lf 7822347312344609701912) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638576115739) (lf 137448483930126) (lf 34638576115739) (lf 34638576115739)) (lf 67626072694859) (lf 3473689)) (node (node (lf 120407194820747) (lf 9372080982320913285148) (lf 120407194820747) (lf 120407194820747)) (node (lf 1613893) (lf 107763145932836) (lf 1613893) (lf 1613893)) (lf 778333) (lf 3293515)) (node (node (lf 97318121824421) (lf 7527082324569524437036) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323589) (lf 134156391448686) (lf 130306155323589) (lf 130306155323589)) (lf 1675407239156768820) (lf 3473791))) (node (node (node (lf 1206988891270283277) (lf 9371900831738748370960) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 134702859460787) (lf 135249057988616) (lf 134702859460787) (lf 134702859460787)) (lf 1098999269854716114) (lf 140204578889967)) (node (node (lf 5704687645) (lf 6641539521041959993372) (lf 5704687645) (lf 5704687645)) (node (lf 1548349) (lf 1228822) (lf 1548349) (lf 1548349)) (lf 120410684874907) (lf 3522847)) (node (node (lf 120956816408716) (lf 9371765731446508404766) (lf 120956816408716) (lf 120956816408716)) (node (lf 21878194254) (lf 107763280150566) (lf 21878194254) (lf 21878194254)) (lf 7449976939) (lf 3408225)) (node (node (lf 130304007577741) (lf 9371873826633658515502) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989263) (lf 135251876560946) (lf 6375989263) (lf 6375989263)) (lf 1684412239320891446) (lf 927828389891694622))) (node (node (node (lf 43433863667727) (lf 7895918115857467949080) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669491) (lf 111060070252556) (lf 135802102669491) (lf 135802102669491)) (lf 122609976631447) (lf 3252619)) (node (node (lf 118209782161559) (lf 7895981168451274506268) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091037) (lf 9224281846451064619030) (lf 16980091037) (lf 16980091037)) (lf 8389369885) (lf 3277107)) (node (node (lf 999886538786652302) (lf 7379481348182792060968) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 58829979623499) (lf 135251876560946) (lf 58829979623499) (lf 58829979623499)) (lf 138554573168812) (lf 3482023)) (node (node (lf 105015105872015) (lf 7822347338732888768584) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465225) (lf 137455463252086) (lf 5436465225) (lf 5436465225)) (lf 136905708437688) (lf 1144027563506122787)))) (node (node (node (node (lf 22541666230281) (lf 5829873768000938803216) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686313) (lf 5534653800828964536328) (lf 11879686313) (lf 11879686313)) (lf 50033618231379) (lf 138555311210682)) (node (node (lf 26939175854093) (lf 7600878297068635340824) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639157) (lf 9076491716680959082510) (lf 12416639157) (lf 12416639157)) (lf 14564384969) (lf 3490065)) (node (node (lf 118759605084296) (lf 8043699236229295472668) (lf 118759605084296) (lf 118759605084296)) (node (lf 17114325167) (lf 7748434236359582302234) (lf 17114325167) (lf 17114325167)) (lf 6375989279) (lf 3293509)) (node (node (lf 1324083581899038754) (lf 9371900844932887904296) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 59928551661581) (lf 134154512400466) (lf 59928551661581) (lf 59928551661581)) (lf 1974385) (lf 3342715))) (node (node (node (lf 900812294115631238) (lf 6641602564839673528336) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 100067639189650) (lf 115457848393736) (lf 100067639189650) (lf 100067639189650)) (lf 64327135158341) (lf 139104127525053)) (node (node (lf 936845489248256136) (lf 9371873814539030609944) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 94905178124558541550665754) (lf 135249460641806) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 104576584825608357357961242) (lf 3277083)) (node (node (lf 6862900449933387776138) (lf 9297915704756752678942) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 178126521434181) (lf 137449960325156) (lf 178126521434181) (lf 178126521434181)) (lf 1827033) (lf 3162451)) (node (node (lf 101716168335497) (lf 8043591158634331406380) (lf 101716168335497) (lf 101716168335497)) (node (lf 121509793800333) (lf 137455329034356) (lf 121509793800333) (lf 121509793800333)) (lf 139104933028021) (lf 711647908310794256))) (node (node (node (lf 95118293082253) (lf 7379400274593406222360) (lf 95118293082253) (lf 95118293082253)) (node (lf 846777897163571364) (lf 78074720927756) (lf 846777897163571364) (lf 846777897163571364)) (lf 1761367) (lf 140204578824383)) (node (node (lf 151738242203676) (lf 7895918118056491204636) (lf 151738242203676) (lf 151738242203676)) (node (lf 8389107771) (lf 135249997512726) (lf 8389107771) (lf 8389107771)) (lf 8191345281055680184474) (lf 3309861)) (node (node (lf 1302559) (lf 7822347315643144585246) (lf 1302559) (lf 1302559)) (node (lf 4899512329) (lf 9076707902657212792870) (lf 4899512329) (lf 4899512329)) (lf 7449960523) (lf 3514795)) (node (node (lf 130304812884109) (lf 9298122879135705120814) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967695) (lf 130855037943876) (lf 131405666967695) (lf 131405666967695)) (lf 140204444672183) (lf 1080958476085461027))) (node (node (node (lf 1216014783430770703) (lf 6420223625954293252120) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 135802505322675) (lf 130851279847436) (lf 135802505322675) (lf 135802505322675)) (lf 999917878962176150) (lf 3318163)) (node (node (lf 6715326495144419672198) (lf 7895990175650529263644) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228341807) (lf 135249997512726) (lf 4228341807) (lf 4228341807)) (lf 14832853149) (lf 3424567)) (node (node (lf 303139) (lf 7822239234749645635624) (lf 303139) (lf 303139)) (node (lf 1486246156383649867) (lf 1605700) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 69826572574799) (lf 3309941)) (node (node (lf 1071953480082833550) (lf 7896161339924160348238) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 7583965261) (lf 2056315) (lf 981902372551442467))))) (node (node (node (node (node (lf 1204359) (lf 1144050653250650147) (lf 1204359) (lf 1204359)) (node (lf 3288719401) (lf 9371909873022863589454) (lf 3288719401) (lf 3288719401)) (lf 14027448525) (lf 67627146502203)) (node (node (lf 113811198713999) (lf 9297915701458217795608) (lf 113811198713999) (lf 113811198713999)) (node (lf 7010591510958326464662) (lf 111060070252556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 5973401685) (lf 3514795)) (node (node (lf 7896026205551422750854) (lf 7600878299267658596380) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228243487) (lf 97866870046746) (lf 4228243487) (lf 4228243487)) (lf 14832738461) (lf 3522875)) (node (node (lf 1315075283132653602) (lf 7822320299542938452008) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 120410282221707) (lf 137452107808836) (lf 120410282221707) (lf 120410282221707)) (lf 13503521126143666798638) (lf 3309943))) (node (node (node (lf 1188989885655154697) (lf 7822122127965194256400) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 16174686353) (lf 5682272789415183171592) (lf 16174686353) (lf 16174686353)) (lf 120410953392339) (lf 14020088513050675347516)) (node (node (lf 10035389090457605750792) (lf 9371765728147973521432) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12416622745) (lf 111060204470286) (lf 12416622745) (lf 12416622745)) (lf 14564368537) (lf 3211543)) (node (node (lf 50031738740763) (lf 7896161312436369653788) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564861) (lf 130852219371546) (lf 1564861) (lf 1564861)) (lf 14967070879) (lf 3293511)) (node (node (lf 12282306727) (lf 9372026945722454507560) (lf 12282306727) (lf 12282306727)) (node (lf 114912724082829) (lf 1998964) (lf 114912724082829) (lf 114912724082829)) (lf 132507192107217) (lf 3473789))) (node (node (node (lf 13624254603) (lf 7896107262643771342864) (lf 13624254603) (lf 13624254603)) (node (lf 3557187621) (lf 135249057988616) (lf 3557187621) (lf 3557187621)) (lf 119311307530437) (lf 1139544861982818492)) (node (node (lf 12013756563) (lf 8855401009271242670104) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 84672461881366) (lf 105015911276699) (lf 105015911276699)) (lf 138003542139083) (lf 3490077)) (node (node (lf 8043618172539877081226) (lf 9371729702649489375262) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13691846853) (lf 115459861659686) (lf 13691846853) (lf 13691846853)) (lf 122060556402896) (lf 3342675)) (node (node (lf 828759099802157192) (lf 7896161321232462676012) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 8707854109071898132620) (lf 111062620389426) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 136355885252788) (lf 711652306357305368))) (node (node (node (lf 918828891648401546) (lf 9297861658262689251352) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 30239992635415) (lf 7748308127873434304524) (lf 30239992635415) (lf 30239992635415)) (lf 7986667603) (lf 1148555359906676926)) (node (node (lf 47832447049751) (lf 7600815248872875294748) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107357) (lf 7748515298953851863062) (lf 12685107357) (lf 12685107357)) (lf 1810525) (lf 3326247)) (node (node (lf 10551960982613777367054) (lf 9298113863140357341214) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 972891882211803272) (lf 107764085456946) (lf 972891882211803272) (lf 972891882211803272)) (lf 68727060930605) (lf 3260771)) (node (node (lf 1433647) (lf 7822347328837284118582) (lf 1433647) (lf 1433647)) (node (lf 1071978771065200842) (lf 130855440597066) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 2039929) (lf 954863182198259747)))) (node (node (node (node (lf 10134560903) (lf 6420151563962208682000) (lf 10134560903) (lf 10134560903)) (node (lf 3288670225) (lf 9298122900026426048596) (lf 3288670225) (lf 3288670225)) (lf 14027432137) (lf 140204713140443)) (node (node (lf 7600770206283894702214) (lf 7895981166252251250712) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825655849) (lf 82472901722126) (lf 3825655849) (lf 3825655849)) (lf 5973385289) (lf 3178765)) (node (node (lf 5973155865) (lf 7379535384781250838556) (lf 5973155865) (lf 5973155865)) (node (lf 12819325103) (lf 1261594) (lf 12819325103) (lf 12819325103)) (lf 6376087631) (lf 3440961)) (node (node (lf 98967590600869) (lf 7822347321140702724136) (lf 98967590600869) (lf 98967590600869)) (node (lf 113263389532298) (lf 130855440597066) (lf 113263389532298) (lf 113263389532298)) (lf 16175194319) (lf 3473785))) (node (node (node (lf 110510650499207) (lf 7822131135164449013776) (lf 110510650499207) (lf 110510650499207)) (node (lf 1378131176279400482) (lf 84671522357256) (lf 1378131176279400482) (lf 1378131176279400482)) (lf 117661972979858) (lf 139105067245805)) (node (node (lf 114908697059469) (lf 7896107267041817853976) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622809) (lf 130851414065166) (lf 16711622809) (lf 16711622809)) (lf 9150562459341049888920) (lf 3375385)) (node (node (lf 120407194837147) (lf 9298122869240100470812) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548465) (lf 9224470999834437779482) (lf 1548465) (lf 1548465)) (lf 17114587343) (lf 3490121)) (node (node (lf 31338833174565) (lf 6715425585324827770924) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306960629963) (lf 134156257230956) (lf 130306960629963) (lf 130306960629963)) (lf 132507124760752) (lf 3383707))) (node (node (node (lf 1155085) (lf 7896161305839299887120) (lf 1155085) (lf 1155085)) (node (lf 101716973740197) (lf 111059801817096) (lf 101716973740197) (lf 101716973740197)) (lf 134704738771141) (lf 14093884496544902398014)) (node (node (lf 3557007385) (lf 9372026936926361485336) (lf 3557007385) (lf 3557007385)) (node (lf 855787295844221082) (lf 107762206408726) (lf 855787295844221082) (lf 855787295844221082)) (lf 138003676356811) (lf 3440927)) (node (node (lf 103914386186381) (lf 7600878300367170224158) (lf 103914386186381) (lf 103914386186381)) (node (lf 179226167328840) (lf 137450094542886) (lf 179226167328840) (lf 179226167328840)) (lf 1958055) (lf 3539291)) (node (node (lf 11068532865974057410572) (lf 8855337970971087274030) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7449731147) (lf 129754318340146) (lf 7449731147) (lf 7449731147)) (lf 69827109511223) (lf 1116976278524944408))) (node (node (node (lf 25840603766799) (lf 7379409281792660979736) (lf 25840603766799) (lf 25840603766799)) (node (lf 93696104730989123407757334) (lf 9076545758776975998988) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 135804250415315) (lf 3195139)) (node (node (lf 87421443301523) (lf 9371702679952213475356) (lf 87421443301523) (lf 87421443301523)) (node (lf 16980091061) (lf 111060741341206) (lf 16980091061) (lf 16980091061)) (lf 8389369941) (lf 3522863)) (node (node (lf 105014031999119) (lf 9372026940224896368670) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663051) (lf 129754318340146) (lf 1663051) (lf 1663051)) (lf 132507057627309) (lf 3309935)) (node (node (lf 91277957943850287122137102) (lf 9371900852629469298742) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978770998050958) (lf 9224444004624952574026) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 136905775554777) (lf 1080976068271767587)))) (node (node (node (node (lf 11208417415) (lf 7822104113566684741648) (lf 11208417415) (lf 11208417415)) (node (lf 11879702697) (lf 9372081013107238862932) (lf 11879702697) (lf 11879702697)) (lf 14027399313) (lf 139654890217690)) (node (node (lf 7600842271574514024582) (lf 7895990173451506008088) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3825541145) (lf 84671925010446) (lf 3825541145) (lf 3825541145)) (lf 5973286937) (lf 3244303)) (node (node (lf 101165338640520) (lf 7896107269240841109532) (lf 101165338640520) (lf 101165338640520)) (node (lf 12819292319) (lf 135250265948186) (lf 12819292319) (lf 12819292319)) (lf 8523604055) (lf 3547567)) (node (node (lf 12081004709) (lf 9371873823335123632168) (lf 12081004709) (lf 12081004709)) (node (lf 59928551710789) (lf 1720402) (lf 59928551710789) (lf 59928551710789)) (lf 17114718415) (lf 3219847))) (node (node (node (lf 110512261243017) (lf 7822176171160722800656) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617462112403) (lf 97865662087176) (lf 100617462112403) (lf 100617462112403)) (lf 5973385299) (lf 139105067180221)) (node (node (lf 114910844559501) (lf 7896134288639582126104) (lf 114910844559501) (lf 114910844559501)) (node (lf 67624193450035) (lf 115458251046926) (lf 67624193450035) (lf 67624193450035)) (lf 50033349713947) (lf 3490073)) (node (node (lf 120409073901723) (lf 6715371534432717832222) (lf 120409073901723) (lf 120409073901723)) (node (lf 46734412161093) (lf 1343524) (lf 46734412161093) (lf 46734412161093)) (lf 761945) (lf 3342667)) (node (node (lf 101716168335525) (lf 7600869300864496861228) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912724033677) (lf 135255903092846) (lf 114912724033677) (lf 114912724033677)) (lf 1675405039931916340) (lf 3506559))) (node (node (node (lf 1207006483456327693) (lf 5829873772398985314328) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 134702322573477) (lf 137448081276936) (lf 134702322573477) (lf 134702322573477)) (lf 1098997070630109380) (lf 140204578889951)) (node (node (lf 151736094523416) (lf 6715326497336932417564) (lf 151736094523416) (lf 151736094523416)) (node (lf 4094124085) (lf 129752439291926) (lf 4094124085) (lf 4094124085)) (lf 138003407855771) (lf 3178789)) (node (node (lf 120958896808090) (lf 7822320294045380313118) (lf 120958896808090) (lf 120958896808090)) (node (lf 1646665) (lf 9002893904764476096550) (lf 1646665) (lf 1646665)) (lf 8255283307) (lf 3440993)) (node (node (lf 103915460010125) (lf 7896161322331974303790) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731087) (lf 137450899849266) (lf 7449731087) (lf 7449731087)) (lf 1684415537855774774) (lf 954849988058570782))) (node (node (node (lf 1215997190170869775) (lf 8855148807692109463576) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 101717107859607) (lf 115458116829196) (lf 101717107859607) (lf 101717107859607)) (lf 135804116164759) (lf 3260675)) (node (node (lf 100615985488007) (lf 7379481341585722294300) (lf 100615985488007) (lf 100615985488007)) (node (lf 9298010295745849426076) (lf 9002956946363166375958) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 14832853205) (lf 3309875)) (node (node (lf 999903581552459926) (lf 7527055300772736909352) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 58829979639883) (lf 137450899849266) (lf 58829979639883) (lf 58829979639883)) (lf 131957301805228) (lf 3506545)) (node (node (lf 131404458745999) (lf 7896161336625625464904) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965263) (lf 9224444023316650246252) (lf 7583965263) (lf 7583965263)) (lf 1121531563521802424) (lf 963886874261880867)))) (node (node (node (node (lf 40133852274697) (lf 6198808649475800924176) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686289) (lf 76974940848136) (lf 11879686289) (lf 11879686289)) (lf 1522266157846528083) (lf 139654822838458)) (node (node (lf 44531361898509) (lf 7822239225953552613400) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639145) (lf 90169483231246) (lf 12416639145) (lf 12416639145)) (lf 16711885015) (lf 3522833)) (node (node (lf 1269787) (lf 7896134290838605381660) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 111061009776666) (lf 17114325151) (lf 17114325151)) (lf 8523603999) (lf 3342661)) (node (node (lf 1324087979945549858) (lf 8855401018067335692328) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 100344827939109294114947140) (lf 135254024044626) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1657386792662171728) (lf 3375485))) (node (node (node (lf 900812294652502150) (lf 7822203192758487072784) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 102266662445202) (lf 1114120) (lf 102266662445202) (lf 102266662445202)) (lf 5704933445) (lf 1139548161054703836)) (node (node (lf 936845489248239752) (lf 7896161310237346398232) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11585104751533025091610) (lf 84672461881366) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 104576584825608357357895706) (lf 3375389)) (node (node (lf 8043492070650799079562) (lf 6420241643651337650206) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 178126521466949) (lf 107763145932836) (lf 178126521466949) (lf 178126521466949)) (lf 1827025) (lf 3195219)) (node (node (lf 97318121808009) (lf 8855247897879028072492) (lf 97318121808009) (lf 97318121808009)) (node (lf 130305886822541) (lf 137455463252086) (lf 130305886822541) (lf 130305886822541)) (lf 136905641074869) (lf 756683904920084496))) (node (node (node (lf 112711552868493) (lf 7600761203478323494936) (lf 112711552868493) (lf 112711552868493)) (node (lf 1098981675520925874) (lf 9076437672385918910476) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 5973401683) (lf 140203773386943)) (node (node (lf 1237015) (lf 9297870667660967264284) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 137449020801046) (lf 8389107757) (lf 8389107757)) (lf 9224371956933029675162) (lf 3326245)) (node (node (lf 17044242358287) (lf 7896134291938117009438) (lf 17044242358287) (lf 17044242358287)) (node (lf 12101460473106039078920) (lf 8781596026274342125606) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 8255266891) (lf 3539297)) (node (node (lf 846773498580074636) (lf 9371909855430677545006) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131406606491851) (lf 135253084520516) (lf 131406606491851) (lf 131406606491851)) (lf 16712130775) (lf 1135001672419213347))) (node (node (node (lf 113809185431691) (lf 6715371531134182948888) (lf 113809185431691) (lf 113809185431691)) (node (lf 100617327796375) (lf 134149814779916) (lf 100617327796375) (lf 100617327796375)) (lf 1108004270019068054) (lf 3326211)) (node (node (lf 7895918115861830975622) (lf 9297942725255005323292) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228341791) (lf 9224443976037650251798) (lf 4228341791) (lf 4228341791)) (lf 14832804045) (lf 3522871)) (node (node (lf 319523) (lf 7896026211044618059816) (lf 319523) (lf 319523)) (node (lf 1486246157188956235) (lf 129755526299716) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 69826572574767) (lf 3342709)) (node (node (lf 1071961176731410574) (lf 8855392031758801862734) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 5436448785) (lf 69827377979483) (lf 1117010363385823267))))) (node (node (node (node (node (lf 1204363) (lf 5756068777307456864272) (lf 1204363) (lf 1204363)) (node (lf 3288719377) (lf 9372081009808703979598) (lf 3288719377) (lf 3288719377)) (lf 14027448521) (lf 13946306041455445885018)) (node (node (lf 113810124955783) (lf 9371702677753190219800) (lf 113810124955783) (lf 113810124955783)) (node (lf 9076653869361651925158) (lf 9076870017950147264524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 5973401673) (lf 3547567)) (node (node (lf 1253401) (lf 7896026204447548293148) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 107762474844186) (lf 8523341871) (lf 8523341871)) (lf 16980353181) (lf 3350935)) (node (node (lf 1315079681179164706) (lf 7896107275837910876200) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 120410416439435) (lf 115462277578826) (lf 120410416439435) (lf 120410416439435)) (lf 13503584177088541343790) (lf 3375481))) (node (node (node (lf 1188989886728896521) (lf 7895909104260166680592) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1466419) (lf 82472499068936) (lf 1466419) (lf 1466419)) (lf 118211795902611) (lf 14020088513050675216444)) (node (node (lf 10035389090457605734408) (lf 7379535382582227583000) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16711622837) (lf 115458251046926) (lf 16711622837) (lf 16711622837)) (lf 16711885001) (lf 3277079)) (node (node (lf 1270064574955225115) (lf 8855392004271011168284) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1564857) (lf 135250265948186) (lf 1564857) (lf 1564857)) (lf 14967038159) (lf 3342663)) (node (node (lf 819750800968704134) (lf 9372080988917983051816) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 121509793849541) (lf 2015350) (lf 121509793849541) (lf 121509793849541)) (lf 132507192107185) (lf 3506557))) (node (node (node (lf 10403045515) (lf 8855337954478412857360) (lf 10403045515) (lf 10403045515)) (node (lf 64324987412517) (lf 137448081276936) (lf 64324987412517) (lf 64324987412517)) (lf 134704738771155) (lf 2089087)) (node (node (lf 14161240211) (lf 9298122867041077215256) (lf 14161240211) (lf 14161240211)) (node (lf 138001528610995) (lf 90170020102166) (lf 138001528610995) (lf 138001528610995)) (lf 122610245066955) (lf 3522845)) (node (node (lf 1286173) (lf 6862999530218191224862) (lf 1286173) (lf 1286173)) (node (lf 14228717765) (lf 1359910) (lf 14228717765) (lf 14228717765)) (lf 876579) (lf 3359067)) (node (node (lf 1417261) (lf 9371909854331165917228) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 8707773027779420438578) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 138554908508340) (lf 819738698689306648))) (node (node (node (lf 918828892453707914) (lf 9371648634557661675544) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424633258023) (lf 82472767504396) (lf 65424633258023) (lf 65424633258023)) (lf 5839151127) (lf 1148553160883421374)) (node (node (lf 1252030385236410391) (lf 7822176177757792567324) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16980091067) (lf 8781532967083465801750) (lf 16980091067) (lf 16980091067)) (lf 6241869901) (lf 3424553)) (node (node (lf 87421577519247) (lf 9298122870339612098590) (lf 87421577519247) (lf 87421577519247)) (node (lf 114362699776136) (lf 111062620389426) (lf 114362699776136) (lf 114362699776136)) (lf 62129722466349) (lf 3309923)) (node (node (lf 34637770711055) (lf 9298086854736732602422) (lf 34637770711055) (lf 34637770711055)) (node (lf 999913480378728590) (lf 135253487173706) (lf 999913480378728590) (lf 999913480378728590)) (lf 1693419988264583256) (lf 963870381587218467)))) (node (node (node (node (lf 11208302727) (lf 6715299469142098378768) (lf 11208302727) (lf 11208302727)) (node (lf 7583703081) (lf 9371909876321398472788) (lf 7583703081) (lf 7583703081)) (lf 16174948557) (lf 140204713140411)) (node (node (lf 7600842263877932630150) (lf 7379481339386699038744) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825655833) (lf 6567716508253387145230) (lf 3825655833) (lf 3825655833)) (lf 8120901717) (lf 3244301)) (node (node (lf 10330573028832560988168) (lf 7822257242551085383708) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819325087) (lf 129752707727386) (lf 12819325087) (lf 12819325087)) (lf 8523604059) (lf 3473729)) (node (node (lf 98967590600869) (lf 7896134297435675148328) (lf 98967590600869) (lf 98967590600869)) (node (lf 119860459298954) (lf 134153975529546) (lf 119860459298954) (lf 119860459298954)) (lf 16175194287) (lf 3506553))) (node (node (node (lf 92919001391241) (lf 6420223621556246741008) (lf 92919001391241) (lf 92919001391241)) (node (lf 1378133375302656034) (lf 7231817306008113594376) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 119860996235410) (lf 139105067245789)) (node (node (lf 97316511015049) (lf 8855337958876459368472) (lf 97316511015049) (lf 97316511015049)) (node (lf 1531963) (lf 134149948997646) (lf 1531963) (lf 1531963)) (lf 1794139) (lf 3408153)) (node (node (lf 120407060603027) (lf 9371909845535072895004) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515697) (lf 91270471270436) (lf 1515697) (lf 1515697)) (lf 14966972575) (lf 3195211)) (node (node (lf 22542605918217) (lf 6862999537914772619308) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793849485) (lf 135255768875116) (lf 121509793849485) (lf 121509793849485)) (lf 132506990543024) (lf 3408255))) (node (node (node (lf 24740957921293) (lf 8855391997673941401616) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025331) (lf 115457848393736) (lf 134702591025331) (lf 134702591025331)) (lf 134705007206597) (lf 14093884496544365527102)) (node (node (lf 5704491033) (lf 9372080980121890029592) (lf 5704491033) (lf 5704491033)) (node (lf 1126004373065261234) (lf 111060741341206) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 138003676356763) (lf 3473695)) (node (node (lf 121506572230797) (lf 7822239229252087496734) (lf 121506572230797) (lf 121506572230797)) (node (lf 21878128712) (lf 97867675353126) (lf 21878128712) (lf 21878128712)) (lf 2023591) (lf 3318163)) (node (node (lf 97318390243469) (lf 7822347324439237607470) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214671) (lf 130853829984306) (lf 5302214671) (lf 5302214671)) (lf 66528440148023) (lf 1143997876691820568))) (node (node (node (lf 43432789811215) (lf 7600770210677578252312) (lf 43432789811215) (lf 43432789811215)) (node (lf 101717107957927) (lf 97865930522636) (lf 101717107957927) (lf 101717107957927)) (lf 119311441748119) (lf 3219847)) (node (node (lf 100615985504407) (lf 6641602571436743295004) (lf 100615985504407) (lf 100615985504407)) (node (lf 12684992669) (lf 8781559988681230073878) (lf 12684992669) (lf 12684992669)) (lf 6241820701) (lf 3162419)) (node (node (lf 122606218043535) (lf 9372080983420424912926) (lf 122606218043535) (lf 122606218043535)) (node (lf 50033081294923) (lf 130853829984306) (lf 50033081294923) (lf 50033081294923)) (lf 139104127393965) (lf 3375473)) (node (node (lf 97318524477583) (lf 9372026953419035902006) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 130855977467986) (lf 1712209) (lf 1712209)) (lf 136905775554745) (lf 1135019264605519907)))) (node (node (node (node (lf 747680011046158471) (lf 7895891089861657165840) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 11879702673) (lf 9372081014206750490710) (lf 11879702673) (lf 11879702673)) (lf 16174948497) (lf 139654890217658)) (node (node (lf 1187857) (lf 8855220865286147522584) (lf 1187857) (lf 1187857)) (node (lf 8120639529) (lf 7453178238191565750286) (lf 8120639529) (lf 8120639529)) (lf 8120901657) (lf 3408145)) (node (node (lf 118759605084310) (lf 8855337961075482624028) (lf 118759605084310) (lf 118759605084310)) (node (lf 17114325175) (lf 137449289236506) (lf 17114325175) (lf 17114325175)) (lf 6376054815) (lf 3178821)) (node (node (lf 1368103) (lf 7896161319033439420456) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 129756465823826) (lf 42336231399437) (lf 42336231399437)) (lf 140203773255855) (lf 3244411))) (node (node (node (lf 756688309946753158) (lf 7895963147455695224848) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 102816485367955) (lf 107761266884616) (lf 102816485367955) (lf 102816485367955)) (lf 51132995625029) (lf 139105067049149)) (node (node (lf 936828446616682632) (lf 8855364980474223640600) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 67623924949019) (lf 9076743918260092289038) (lf 67623924949019) (lf 67623924949019)) (lf 67626072694811) (lf 3522841)) (node (node (lf 120409073868947) (lf 7822176178857304195102) (lf 120409073868947) (lf 120409073868947)) (node (lf 1459212463857270853) (lf 130852890460196) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1585318752055656528) (lf 3457357)) (node (node (lf 92919941079177) (lf 7822230229749414133804) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323533) (lf 137454926381166) (lf 130306155323533) (lf 130306155323533)) (lf 1675407238955171892) (lf 3539327))) (node (node (node (lf 1207006484530069517) (lf 6420169582758764707864) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 134702591025317) (lf 5534662810227242549260) (lf 134702591025317) (lf 134702591025317)) (lf 1098999269653364932) (lf 140204578889919)) (node (node (lf 151738242007064) (lf 7379409283991684235292) (lf 151738242007064) (lf 151738242007064)) (node (lf 4094124077) (lf 130851950936086) (lf 4094124077) (lf 4094124077)) (lf 138003407790235) (lf 3195173)) (node (node (lf 990895282651873420) (lf 7896107270340352737310) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5436416069) (lf 7748542329347709157414) (lf 5436416069) (lf 5436416069)) (lf 7315742795) (lf 3473761)) (node (node (lf 130304812884133) (lf 9298113871936450363438) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967755) (lf 115461874925636) (lf 131405666967755) (lf 131405666967755)) (lf 17114800375) (lf 963857187447529502))) (node (node (node (lf 1216014782356914191) (lf 9297870665461944008728) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 105015642841255) (lf 1146892) (lf 105015642841255) (lf 105015642841255)) (lf 135804653068439) (lf 3285391)) (node (node (lf 118208171532423) (lf 7600842270470639566876) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564735) (lf 9076743922658138800150) (lf 1564735) (lf 1564735)) (lf 14832853197) (lf 3326259)) (node (node (lf 999903581552459918) (lf 7822203205952626606120) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12175328519692063703115) (lf 111063828348996) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 138554371571884) (lf 3178869)) (node (node (lf 855780697969049742) (lf 8855392028460266979400) (lf 855780697969049742) (lf 855780697969049742)) (lf 5436465169) (lf 136905708208312) (lf 1117009263874179107)))) (node (node (node (node (lf 40134926016521) (lf 6420169578360718196752) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686381) (lf 76974940848136) (lf 16174686381) (lf 16174686381)) (lf 185823237144659) (lf 2072701)) (node (node (lf 44531361898505) (lf 7896026202248525037592) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639129) (lf 91268994875406) (lf 12416639129) (lf 12416639129)) (lf 14564384921) (lf 3178773)) (node (node (lf 32437673631771) (lf 8855364982673246896156) (lf 32437673631771) (lf 32437673631771)) (node (lf 9371806279240076607646) (lf 8781596019677272358938) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 14967070935) (lf 3162439)) (node (node (lf 1324087980348203042) (lf 9298122875837170237480) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 100344237589254090412032012) (lf 137453047332946) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13577312605488510795824) (lf 3391869))) (node (node (node (lf 900812294652559497) (lf 7822239221555506102288) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 102266796662930) (lf 129751499767816) (lf 102266796662930) (lf 102266796662930)) (lf 7852433491) (lf 1139548161054703804)) (node (node (lf 10403111059) (lf 8855392002071987912728) (lf 10403111059) (lf 10403111059)) (node (lf 103916399648923) (lf 6567734527049943171094) (lf 103916399648923) (lf 103916399648923)) (lf 121510733439179) (lf 3391773)) (node (node (lf 8043618172539944263826) (lf 6641602572536254922782) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 117111747322053) (lf 97867675353126) (lf 117111747322053) (lf 117111747322053)) (lf 1810649) (lf 3227987)) (node (node (lf 101716168319113) (lf 9150395803058917769260) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306960629901) (lf 107764085456946) (lf 130306960629901) (lf 130306960629901)) (lf 139104664330421) (lf 783705503086960656))) (node (node (node (lf 112711552966797) (lf 7822122132363240767512) (lf 112711552966797) (lf 112711552966797)) (node (lf 1098981675520925860) (lf 82472767504396) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 65426915254355) (lf 1148555360443678942)) (node (node (lf 30238650343447) (lf 9371657643955939688476) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107741) (lf 7231925400095752077334) (lf 8389107741) (lf 8389107741)) (lf 9224371956933029609626) (lf 3211559)) (node (node (lf 34636696870927) (lf 9150512888952648220702) (lf 34636696870927) (lf 34636696870927)) (node (lf 114912455598217) (lf 9002956955159259398182) (lf 114912455598217) (lf 114912455598217)) (lf 1941613) (lf 3162467)) (node (node (lf 1062946280693858444) (lf 9372080992216517935150) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609439694991) (lf 137452107808836) (lf 122609439694991) (lf 122609439694991)) (lf 16712130743) (lf 927837185984806947))) (node (node (node (lf 113809185431687) (lf 7600815246673852039192) (lf 113809185431687) (lf 113809185431687)) (node (lf 135801968418983) (lf 135249326424076) (lf 135801968418983) (lf 135801968418983)) (lf 1108007568621101206) (lf 3350935)) (node (node (lf 7896026205551489900690) (lf 9371729701549977747484) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8523341883) (lf 7748371185964799000602) (lf 8523341883) (lf 8523341883)) (lf 16980353237) (lf 3359035)) (node (node (lf 417827) (lf 9297978760649094119464) (lf 417827) (lf 417827)) (node (lf 1486246157188972619) (lf 130855037943876) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 62129856700463) (lf 3211639)) (node (node (lf 1071961176664227982) (lf 9298113889528636407886) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 7583965257) (lf 68727731871803) (lf 1144031961552699427))))))
set_option maxRecDepth 524288 in
private def p24099 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d3e02587988e97030467e4715854631aa0c2c17b0309061e0bd81868e0b1c5438246ed8e2a1bb2363c7150d8d1cb63ad874a8e0f1d6c39646d18eb61b42000c70700011bde38386f68d571c1c35546a38e0e1a8a354c74f0d511a463a786908e6f1dcc39b46eb8ee61baa374c7730dd11ca63c587288df71e2c37d47498f421d223a3c7ad0e8d1d5e3b587788d771dac35d46a18ed61a82347c7810d1d1a2e3ca868a8eab1e4c3bb45498ece152229bc75d0a6d1d4e3ab85368ea31d5429b47118ea614da33ec7510a6d0c8e3888322800319f40004c2782fe309a117c17f045d06760be819c833705f40cd43ed8ab20fb267cc3ff041d328e2958cf8992f0b8c6484c8982f6328a1b2c4a106c91d662068c888e1b13ec64b46e785de1d620d8c1b106461c343c586e68f13187c30d4713864614dc3c487128e131c241914d1386461c543894d1182ce0232687c04101520192686c0bf02ce32a23b4c55d0aaa2e2a1f6c55317610fa6023876883ff0fb429e83e883f707ec19481fe9a1707a41ea85a29a132ffc36b4c3582fe30d2683c0151a0d182e2ac86490c1532b65ff86f08dab05ec36a4bfd88d60d4a3ccc4d307211e0e3b58782831305ec0c447978ed61e62118c17f04611c863ca8721069d1b560c48549195a1b52305c60b17fa1e5a611c17f1845340e0088d029a0f09f40824d058e4a0d4a62dc60b18b6108a681c0bf02ce041262ac6df03391da6008816701291a563b485488ce305f462a45a382ba01ec00086710d29083e10785a29a03087405c4cff8a46199a67ec279047e0c3c07d4369882e089405d436786ce150c1b44cfb881a13dc2a24cf981e205e267bc415017133d62df8cf389fe1902678c21d03c133be08280ff001a33b6152811a99d703242184ce985be18a2079c0f3053e337a673c5390a7a0f12672c49b0a4e338e203854499c3004404546998a6e1a640b24cdf893e045a372c6e5033933761d5804500c51b4e0638cd48d371d6c34d40a38422100c051439f89ce0e7a362c75b0d890cde0bd83368d0f1a1c3694cdb850a153c1444cd98192002266bc0bf19ab010c00446b18f161ac2669c70d06451e463c8826d0dfb1a1c37e46f98f5a1be2668c78f0d6b1d6c35a4ccf8412168a666c0491997004c00446998d921d42341c6830d311b263d686c899931bc43bfc7950efd308e15b8c22998f06dc0c9469d8d0e1a72600cc010a911d7e3af85488ee31a0c3b84cc5801600f2395c7730e55330e01580089983030461e4cbf817e002265ec04b001132ee1a8833b1973305c38f4cb7867e114265ac2110806168a3cfc7a10f3d0cde19b871d0dba0622659c6db0e371d3c38d4cb1895e116c2184caf8af207f235bc6870d6d07060c581c08e2f152438b8cad8f261d7a655c2cb018a08fa654c04702891d06211867580021d043b5867498a70b2c09d46898f261a22372c6e518a60d42653c0c7194b011c0044ca384960622650c52d0a89327e19185e90d021c321b2c40d06c932760218064993314dc64c864c993714dc3288c9998ee1d4264bc2eb025e05523d5c7ab0f5a1e7264ac42d09b5324e038806f10d5324610981e086cb0cfc1b241418942114a09fc141000e04fa647c4070a42321c64085450702323625083489917104c2d74c89867e13f41e14c8789ea13dc1a44c8590de01b4448470b8e160c8a641c0e51135320620383e698f331e41914c7f8316071263ec04300c11afe24486be8f131a1c3ae46818d021e2235fc5370d7e1e843a947598a0a017c0ab46858d0a1d6429b4c7b8646194463cc70918ef1eb43d54c758702136a352c7950d4931ce25385f68d731e0435c4c71858e09dc11c4c6f858e09dc11f4c6d84360ba40c581dc98d70ba410d833098d3140c3224c67861a0b42632c30f02e11cfe398873e98c71e0434a4c618a2a194237fc7ad0dfd0e7e1b7839e98bf14643284c5d8f421afa387c5a106461dc43b9870e98b71cfc62cc7810f2d315e29b87470f5a1d4262ac6df03351d863b085488d4f1dac35347258e9e1c9233fc67f0dc9314e33f87268cdf19bc39083528d271e543494c49801a00ea379c3cf189119de379867718a319d40004c4f88ca31361a9842318971c843ca873c9893155c60d47318f021cc2623c33d0cd71c5c33586698cd20002617c17d185d1b7633f86dc988b0eac1a44c438842310619e8c3f982e1cea608c0011822062234fc7930d3d04a60a48128833f05f40cf4c3d801a002261dcc3308411d0e3a787428ecb1524210876518731dac3a046df8a921b7c3ca8760986f0ea42b84c35884608c4619c7430e9e1bd20cfc1e9033d308e2a48c23046130c60a480da985f099c1184c2d8eca1522377c6ef18571e4c36a4c29984e308c2a44c27848e08ba346c7930d1930961248549045e308e3b28c218ed61bca338c7810ce1307e054800b0082023a60dcc1b06fd1cce3a787328ce70df43988673183b19c40004c1b97fa1cc260ccbff0e5d305e3c987169807300c36f467b8a921d9c33cc67b0cf2000260ac0c1182700440044c118daa1e4c3344c0f82920162606c0411817002c0044c0980820022603c353180b1c84601c66f0cdb19b40004c018ec22ffe3ca872097fb19cc3b1c7630a912fee3ca86de97f305f40cf422b82fe08aa116c17f04592fde1ff820f0b41) (q (ReplayFast.packedGroup 6 0xfaa3efc3b103b201923e9c00f0fa60a940c947d3806e33dc6ee47d18c7e191429c84f90cce18723e1c31d0a6205da3e0c40b01791efe00780368f7b0d6c6af47b981321ee43e080210f791eee3df87d30fa21eea3dfc7df0f7e01cc3e147df80da1f443ef47f18c86171a3f1c217010a02e23f0c7e310061f842c187f0900715f42bd87de8fe7148c30986628fc71fcc401857f0fc5395625384a3068d201618d88049ca70d241c783450942148427a8ce299f7147c67d4e518a560aa23e8c07100de1f42727c6210b6d189e6e686269c9b12cc2104bbf8a0a0562400c50102b11fbe0ca82a303211fb60df81928fbb126423f47db882616b23ecc1b70ad11ba61ad8bbe8ad3064417481928acf05fc5b545658dd21c0a2b1c5630fda1f642b287ee8ac715a42b385630fb915a63ed85691001392e17280609b8b0d6c19c48058a5a37123f4c7e90ffa174440241bb801e06ec0d34035895200d2724c21d06611cfe232873e9c8f13442184cfb893633ea722c3d106fd390e172813102a9390614e8e3c9c7f0c5407c852b02f138f610d82e3066138ee221833a9c73108435187449c6f042404c87b8989b119c6264cf585da15ac67a83489c6b15cc2ba82ed0a0619022c9c593081216b41f281ff044a14bc04545938812164c10c85ac9c6715dc2b98e31881e16b2717c52b02e51aae07583530d561c9a66bc00d19ad38b624c8e2b8a4e1512714c4d1071d389e1878525026a05d2712c55d09720dfa711c255047138860be82650e5d387e17781549c3b01241c74e1b893a17da70cc0c308ea10b270bc0ef022d38561d4838c9c270bc42b786429c2312ac156811a9c1f126c25481009c1b094c11c4e0b8956045a081c4ab0bf103fe07f800502053826268838f000e10ba703c3bd0689381627b84fd085d0d36232834c9c0712bc1e483909c030e4c1e4838c9bff16dc21087430ef5347e68f84209bfb0f241a74dfb8352064a64cc51d061232626fcc43b0f1537de28e83090e251c5e38b833c91ab236c06f886090b3235407088589beb031c26a813c8147052c05186830d851c5e0bd87168f1b0a6424b85e90b421dc43c64c5582fa31526f9c2db0e251b960be846b04d61b926f8c939131e01bc41b4d11808e34426f7c69300f137b625a84209bd71a043a84de988760cea6f3cc2d184208b26f2c15b03ca025262dc64918b5378e0058ca69bc3012c269838e9bbf01141d5838c8e430f3c3904cfd84d233f26eec00f036e00f26edc1611bb31a1c29b4dd7836e064261dcc3b045d37561308241047536160d48d849ba734fc1a94cb3867232cc0c44dd18e4a0d3a6e7c1e9033537363cf87108daf1b5c5fd819c8e5f300c0ce472186f61c843974dcb86d60d1209cc1390011372602283b10719371e65c834e9abf0d3c6af871e9b8b165c3334dc3854217da6e0c003017202dc110803c9b7f13d426f4dbd809200226ddc2ef03c10aa618c8176806b00d4154811a9b731354063842e9b6f02540468db5842e02f26d9c0c1047936c61e6837a9b5f11941a9428985360a220b5c16b03e602526d6c49f02351c2e3cf870a9ad30e546b44dab886612bc2174da984ce06726d3c26b0339369622d8da3886610b26d0c45b086610aa6cfc4d5018e10c26cec2cd0c39366e196832f04b9366610d81e09b2f09a41184d9582ea02526c9c2e904260cc26b7c61d0c2e13e46b74d918b7e186a6c7c267045936366458223068a362e20785ae9b1309446964d87894a045a6c2c2410325360e1338691833a06a4348819298af315c25d4d8186b628c26a9c4691aa535fe2328350978331e43274ae7978203045734d7d8546070a645cc8b0446087c0c84d7b84ae064a6bcc4111a0135de1c983489aeb032411f4d738c36185c18b8cfe9ae3187430a82e70c8935be17686449adb032411e47a1879e1e82692c42b08b634923d0c7a1069d35ae0f28bf89ad30df4257842f1acf10cc19e472b86ba1cac3a94d65898213242a24d6388960d226b0c0ab00c1357e60b83388cd719ac19c4d5d879e3412348c2410459016634880589ab70d541a04d59887e107a39fc4b50e7d355e1348d489aab0d2421984209aa709ac0754185835e0612600cc011aa30f341a94d4f84d62fe26a6c3c90f07056c04a46478f06191a60ccc1906fd352e25784229a93091c1164d4786aa10cc1a34d3586aa34d41a34d45990a193a6a1c2ed18d135062198348984b30942a44d3f9896107a69ec10901d21a9c6284d3b8cf234e637a822c9a6f059c6704d358866107a696c2c104790b0e1618d2c9a67095c0da81929a6308b4068841e9a5f09241164d2d85920cc2695c50705e605621ddc3bb069134a618a81789a4f0f3c6034d25868e0d541a84d2384821712690c35b06a11cfe1bf873f0eed334e1048cd29a3f1d0c36d4d19848a346268ec43f0492107c619822c9a3710f43c540578132307434780569a3308b4377c6ef0311345e060827d047d345613e8caa99fb1d843bf85d299270b8c0f04c858d0a1ed2635c25518830b2c062823c984b1d0c20f47ad808e02fc60947a186f61e661aa879587260d123c9c66d17fe0d423c5cc41083d0e661cc837a8f030e5419c4779818208fa3bbc4b508451dce1e783528ed7167c3b3c7710ea5191e2ea84230c8e12bc30e475d82fe30923adcc931909) (ReplayFast.packedGroup 6 0x3e5656780bf16113e4e56c80c317353e4656680c316f13e3e23387769f1b154c5c64edb879e168a668cedb19a2043a765cecb057930166028f3a9f171cd46d84f898e4a3cea7c3c1a91c413dc60ae8f709f0b2da40608ad09f0714bc0ba4f8181822b32768c17b04963b420a9c1530182031455e4153959602fc582412f825e054a7bfc39b188d3df60e58c88989705fc33a4af99e76312c72b4a9195f20f845484f6386aa3d8a7bdc43f186101de34980769ef32c2c0628b689eef1bd411746d78dae3d9a7bac1c303193dce2198f0e9ee311ac0754f6f8dc62fe27b6c5530cf53dae0bd867a9ed3135c1c84f67848a061a7b2cb170aaa2c3a7b1c0970075308e2aa8c228f131e242db4f618246036a7afc5530aaa2f827a9cf5316f93c4e3788f130de93d765d0855317452c965928b238aa62c8a7adc3c90cdd3d660d48da89eaf1c9c3a28f109eab041c06c4dc796da154c5b74dc59b8e37127a9c55316fd3d461228de69e33355c6568bfc86870d841a14e8d80023a343a284209dff3bfc78c4e3b86b638ea78ac4671e2932e61ad843b19713d3e1ad843d19713d361ad834e9d6712d47594f4b8a7215041f24f399e7200da7a4c35b149d3d1e2a98b969e1f0d6c7874f4598d2186a60fc005000e307a7a1c46706a53d0656b855315a919be233866f1cad3cfe1e48f0e983f02a460f808d1e7b0c640ba46758cea395a3e8c7d11ae5107625a80010e8a107265cc33b19723cee23383509e272ffc7894f39822a045c254803a9e6f1264228406180c2019428281549e6b0efc2a2471787261c5a600c55b18010466152849f02313cce3ab85b6987f126422c4c33871a148426e49e18352061a4a4ce5706b630fa4a3c3131ae9240e1408caa920330cc20f470d8e1a019a469c30b06610486090890111a6048c4a44901824a240a090c90113c204844a346418c220b9c3204e2b87223a6c7154f318a7214ec22c4f2f8a82150c22c4f2d8e3a0cea54cc52502e52a5e54b83cd15313cae14f81169e5310b421884f508b13c9e27c863c83b7076c0e983309d9b0e4c7664f25896a0df2791c27d09c53c86064823a9e3f0abc6b64f1d86b60cea78dc46518493c6636d81869e2f13d427e838e86ef0e541bb4f1580021d143bb4ecd895e3b32789c7431e230d4c6a5c3c91a960e42787cdc7067532ee1ad8cba9e1b134471484579c5a0e4222ac4570a7e1152785c557072a1c5a1b9c3731d653c26259855d0ec90ebe02283ae9e0f2acc2aa8aaa875f13447148ec3075e35c2621c38d07220e4c2578c429e0b12bc1c9838e9e07119c21d841f0e7a1cec5ff8c17067a38041a94de782fe379a67ec17f19f91d060bf8740985305ec6144ea787e63a9a780c17f00011f4e0db87d29ca7394c1c64eff82f619e2778c4051df139a614e8e689cff0ea473f439f87e20e7a76dc4971db53b1e2018ec69d0f011474347df808a1f7a70bc29f1c2d33a62798ce89dbb03047784ea586223b72177c2ef1d4916f625185bc9d130c747444103855a040a77ec0c90859382e1568e0a8fe70c443f94e138a06384a77dc43b1afe34fe2328d3e9df3101c1a24ef788960d1a271c0c104751386271853909c13bd621f87649de711ac1a84ef1850208ea777c4930bd13bb627c86409dd70a9412e4ee984463a4a773c1d903213b9610485a09dc7085418981a103ed3b860cc810f04da1be43564edf87420d14203838c9dbb184c29186649db70a642f44ed98a96199276bc1a103f118ae279862a996b19942a586628ecf100c3b38cb49dab152c2d64ed38bae198a768cc310d3e19a2481c11f12053b3e3aa85b69d9b01141c74ecb8e0a1ea2764c3e107213b1e108859e8ed70844201876a9d8b19242ea4ec3808a0ec41c74dd388ca374a64fc299092e327a760c78f0bd53afe32787b30ee216826f5c299092e37ac2f44ebd85360a2a75dc4651ab13ae674e8727069d3ade27d81549d6b13ec70f4eb38cea1082758c0c5057e08f2757c00b19493ab635c81269d570a94754c4a502353a9e24385130a6d3a9602f8bbe8b7b0a9c2de85f89d47087405e4ea1889a113c2a24e9f87520e3a74ec17d00013a2e2ad8e8a9d370e3c20283909d3318b430d4e978c820b9c1288d6c9d2b328c24f80f1064e045a749c58d1d2310242d64e8f83b239c41de8cf58aea33d42bb4e8d98a21a8461080db024608ba745c3d118353a2629886629d0f0eac1c54e8587020e1c7294e418616065472081929c5b101470284311c5a10ba741c43d08413a06163827b1ae939fe70a8521071d39f6139824f0471314e0628c528cdf19bc39e4e7b84aa064a73cc4691869316e2ac8c5a9a3b119c1328d1c9cef09141174e7584aa171a739c51d0612058a33bc6770461034660b8c2b067603440c347e388161f8a738c1d90329024e1ad86e48123024400180929cdf12dc2114e6d808e059c68680bf1cd704ec27d815883c700dc01e84151a01077e0ef832d03c539a614d81929b63156c6d844818422100c2d0447d890214ec23e4e67853a08540d081c29ccb00340824c658192399c11f8c65061e05dc2398e649ccf032418a8e3f02ee399629284309cc712dc2104e6187560d1272fc1d703a20cc20e7c1cf03aa0cc272ec43b083e30fe61f833a9cb7364c0c84e5987c20e3272bc467083d357e20588038a42))) (q (q (ReplayFast.packedGroup 6 0x5ec790811920ee364c83c8dd7166941e62b38eab1b5a3bf283bd03f034e003c08a41199aea3c84064830d209640fc00781191d5610b23e2c7c501ca1f2e82887caa0eb0d241b15073844202f2838c49909fe15120b9c315020205ca63dc519042215ec63d506f868a11527c1cf8320db05d40bb801102010a261198288a0d7003407d4e1f8a02387a834c34508a10dbe1b784e720cf1c443a484bc9d7f15ec75f4217842e1662832c04500110a1611e8284a0c708740ee5061883612ea81ec417207936ee10d8dbaa0bf08740c85011a0220d1a82ec4751b3d416e1758800a0b30bac82048d38536234a82bc007000608fc82ac1a7061a364a71ac5a71c6938e621f8e391861414e3168e990c2e148c27a84daa0a3153c23e504f802a03ea826c0c9086230fc824504b84ee069a824c0c9085d40ae78b902aa08f3b747428dbf06913b7627b838109bd3af612682731e41341e0648e1908ea0a0476e8e651d5603fa3f5c26f0182005482384e28fd31fa42e585cf0fd52d7e0608d0696ab35d475e8d6c96a32d7c5a8843f16a92d7e221843d16bd411e13882a501f53e0e06280c102e904ee062813b05ab0c5411f408b81163e0c047429385aa0a4a822c013034d410e20b85ac82af141c0ab46fd8dfa1eda820c50102a90a4e1498708a07f005413e81a68ddb1bb43db503d844a02e23ebc7cb0fce037c3eb503b800a40e612a90378476390411e40d18d1206bc0688028a06b0014810d021085940ce11686f117fe3bca818c5c70b82129c15385f6a05f15d42b88cf385e233ca816c44b0859115e22b838ea05712647154f3789ea109479b502989ea1264813c51f0a894086810834686fb0e5c1be50259d3632841c8502399f60e9c6728390a0430d2467d842ea03f2dfc0f48b40980705f4601501d8352063a043c08702893e860bd8fa09a1705f468547d3865e1f4a7d5c5571f553e9e0258fa69ed3012c7b44d698aae35a27f6c553174104967f68125201b153c5d34125824a2d1a7d1c21b05e20782759c2e305991d0631686148cef052435080d682ff0f241c4412584ca119c0bf8c510e82049433b4dbd801636f269dc17f1a753a0e3a2871d1f45374e31685768ceb374c33a8fe68e031ac43804aed978a0304576470d800e1c326e9cdd3018219d45694dd38cea374c2b38e83087a40340608eb3159d40367598b669d0719d474180c115a53a0e21e8567000240326e9cdd3087a05fc7598b889ba73a0c0038feb0792153c21e8dd3174d3a0e5a3817f1d05406e7f583c9087a374a80cc10701fd401e39187271842401633f8d8284531194114478b8c3e1e2a58ec329059927863a2871d08763e8a3c5c1c70aed19d633a8467189610f43c589e10a8e346c1b98b1c93c310f42338675184a401c2b3478b887a1e2a1bac46702fe301c1ba87408ff709044f04675887a19d2092c6a7024a03aa33ac41901ba19d42a7847d08ce0474199878b17123acc3fd87f509ea401426d46758cea405e0be8b469b1f09046184cc98b8e170412085e5045a33242e94901843e3a4a114c901083e1cf43a28bfb0dee08a46c750158dfe0af2625c43d1895404e2c085d49f9309943484229848208a47e4490188ca2404617501186aa3cea807c465083d3a0e21e80071d3a3a0a3c5c467000e1e2c700866e9513154c544500d8e3a1d140038fa2a01712d43a04c5b88ca316a7dfcb39175e39c453f4797886630843cb822f1f7e182273cc2691cf1402615b81289e5b3a747965007818a2c32802c53b08a11fee25a87fb1d65400e31685708c0f1924303500184aa39ec0ca81bf039e0b1c13d8e2286ff12d41bf470d9d860ec40ec870d1ce13ffe11080ba9ffb06a46e74ffb8c5a3a6430b8e33065233fa7fcc55b15ad3fde12a8e709feb156c5b74ff38aba2b727ecc62d1fb13fc62ad8b989fdf0c743334fd98b8e170c78b8fd89fdb11a4134817f18a21d043538c2101d604946cb4fcd8c5a3f3474c4feb887a310a7f4c62d0b8d067e133819e9807300c0cf4fe795a602fc5864f999f322b52593cafb017e2c9a7f2cb4d0ab22d227efc559148d3dde7ef8f769fc72e7c2ac8b989fc32e1c2ae8b9e9fbf05fc33c4fdd972615645c64beb8ed22ec25f4cbe90aba156c5fa4be997d615645f4467782fe19da57ec00703b23b9c019806495e7156456e4aef95e615742ac8aee95e72bcc2ad8afc9fb72b5c2ad8f949fb3128c2284bed8aa62fb27eac15d1faa31427d2c15d1f4a31427ebc5e51a453f5635380ea9fa72c4405f8ad69fa315545db4fcf8ca2059434387b6963b2f140628b1c8c5f17142e1862f08a1393e1248e4e9f9337ec0ce46df82fe1b7c7e44fcd8c2a3f2e188866684b309640ca4fc984ca379c6c2819c9f8f171c2e08fc5854e386a7e1c17d0cf53f062ab8b929f7f187c12085c69f7b187c73a4ae395c603247c24fbb972a030c5694fb982fa311a69dc2651a7519de13286769f6f0b940a84fb58492379a79ac3b71e693ece2218c309f63042406c4faf9f562e2a7c6c5571f193eb626b8ec29f57156c5d54fa98ab615227d3c4d7071d3a0e3a28c471e0a3a0a7d2c6bb02553e8e19e8f0508413b161348ec49f43072c02b4bcb887e1082571cae301862f2a7cfc3cf18353e760648b949f370f3c60c87729d1b05fc7464f99817e2c3a7cbc54b15b5) (ReplayFast.packedGroup 6 0x30742114ca782521ae43c84c51870e34e2623c3a9068930b600a8008984b06bc77f4c1d80021d124f1c3870de9255e4ab89e301c2252a4abc0e301be255a60dc46b0cf1304660882411a7530467c38192980f0d3c0008726980b0d141aa8eb898030f3c1a7472f870e1b6a05bc0b70e5d2ce605b8f1a966702dc6004af9816e3c22563c0b71fa91ffe05b8f6c8ffb02dc7bf47f9816e3ea23fbc0b71f3d1fd605b8c108fd302dc76d47e5816e301220ec0b708391f5605b8f148f2702dc3c947cb816e3bd21b9c0b706e519ee05b867a8f9302dc69347c7816e3a2a3b2c0b70ec91f1605b8c1a8f7702dc6124673816e19ca305c0b70c151ee605b8d3c8cdb02dc3364669816e19a23c8c0b718391d8e05b8c508d2b02dc34a4761816e30b23afc0b70ebd1c8605b87628a9302dc2a446f3816e1d82000c0b70001168e05b85a28cf302dc603466b816e1bca31fc3d506a5174e05b8fa48b9f0d6c2a34057816e015a2b3c0211029158e1c98547816e19aa1c3c0b70cf105f605b8c4682f71e442f441198436070a05bd017023210642b3817b016e41dc2f282551c46064c79181951c7a0c442a79051070e18fc0be8ba6870f046420c8567016e41dc12a8f2302f6388c2f281930476065471e90510a9e0c3c33a8cc7022a2b343e58b82861713f422940b7a0ee05ec08c85670ba617943dc83870ac610f421f8b81068e02dc00a80c11c1e0024185811b006a415c6eb430b8a9e159c060801502f6046420c904f020214ac23c40b78ba604642b385e50f720e1c2b1843d087e2e041a38349081a0e4c1aa85470b9e04541858013155e1c845c78c45016e1eea185c1190ba6159c0bd85e50f720e1c2b1843f15b2173c5218109022a094418587e902f61f1c08c8419063a1f12185c56702f617942e781150232174c3dc83870ac610fc2a7830a8b9f174c08c856702f617943dc83870ac610fc20c800f036e375c2a781a708fa2ee46c9831b02f9158e2b3817b0bca1f943fb85cf001e06dc6eb854f034e364c18d81f320ae0c643fc800919821f542e680c50ac5173e2b3825102f617942e780150f921fa619881b31cb6069a3ebcdad209d1f262b380c1002a05ec11f874b061e046c24f8b5e8b9f159c0bd85e5022a1f243fb87e5023210642a787d70b9e11f43fa47d795b60424522430b97722b64521810906150e1e2b3817b032606dc2f287b9023210647918239022a0e1c2a7847d0fad1ee62a785f28ba7159c2f285d30946153c2fa45e5836a09340c945d382f6159c2e987b9093212942a785e50faf2e9c0be831d15a61f2e08c84690fad1ee62e98119083210cc0bd856708a614e42a084fd20de0d541b5800f036e153c0d3847906360c645af817d15f22b6a2f2c015018204022e9c17b0ace174c3df82388ba7046420c817b0ace094419881b30322364c0e7821d207e069c8228d87001e1ee40a084a104ff15041b5417b8ace09f4569907702f6159c130811904fe095466387e10866174c233811884ff046423390770ace09dc1378261023209fc00781b7174a10fc20f873d0d4a03a408380370fb239246eb427f8ace09f413782610232106408a85e504fe290a2f2c119087e174e20f873d0d4a03a40848a3c84ff04243e5417b8ace09fc13e826f04c204640bd85e50fd22ce456384690ba61e143a1841f086610f45998c73068d1fa62b3827f04ee09bc3f482550ffa06cc2fb83310946171c17881948ffb159c73d87e98ace09fc13785f28c7f39542fb417d8fd218fa08cc17d02322d1a3f0c2550b891f3e0de905f007d0b56064830f05a91f3683c81168f7f064c1c3ce3d03290c2e3e387cd0b9a1f3a08ccb95023241dc18581b30ffa08743df8567061606cc3fe82130a9e40fc10f821d065241f40e78119070e004c3dc90810a9a159c5d1907f0fc21f9c74281fe870f0c2c0d985670ffa084c81f821f065241f472f854d0a9e069c0c9856720fe09541448d6f210e159c06480090fce0e1c29081ff1e96329c26f47fd861606cc0c847e799d6412424c852708fd1eee56c8a7d155e38dc52147b9947a2aa43dc8a768c7f1ff43f385cd0ffd158e5588b1502ba2b6a260c63f0c8a130427f90488617158c2b38f211ada41f4185833105c6063c2b18567034a3c822b1d07d0232159c0648251066209dc6378d75058a0c3c18685630a7e150c29d90470932126c8248ddd0f76137a823c5630a76150c29f907d0ace094419882771aea0c3418782c5019231bc08c8ceb085a137c2508ddd0f771eec1c38009002615341f547bb8f76004c6c6c0490129158e83e856704a20cc413b8d75061a0c3c16280c918de09548448ceb085a3ca427a85630006363429e8edf09bd36362a285212109158e2b380c904aa4224794907d04a20cc46378ceb1dda10b427a82771aea0c341628311034e00242a6818b1c6636342b18521210d158e26f9047070a1f842b18baaa11304642b3907d04a20cc413b80c91aea0c3c827830d0622153c23f853d0a4e15342d690878fc22e8a842c00f00261eee05d87bb1551420e2fb8e1b094610b2840c00f06cd41fe3338cff0a5233aa83ec56702f609bc790824d166904662b3811904de41ee1528f208233159c0649079023604640bd81b7166941e624f84a5085941de0bd8b348233159c08c827d1b0e03cc77e41198ace)) (q (ReplayFast.packedGroup 6 0x3844dc85270e2626d205dc035065a02ec02082ed05e20bcc477806706ca0332090c509135e14ac28f893f02420ff617e8162806b0cac25486c480630bcc17882ed11de0b9c4d7832b05a614fc28184ff09f226cc4dd812310fa1b0c34188ef1366033408d8035003200c44b8883b00a20ff410680a690fb052c02880cd10761b16018811a8a6b128425480cc810b0bc4176810b01a626d417389af05fa0bcc477811f05a60cb4272853509de13ac4db89bb0a4240a42a289b9094a128444489b101c20a640b086cd0d921ac438490ab00320074010883b12e202ec04289a904123ba44de410b85e20b9c17689af05fa0bcc477811f064a14f408584f109d626cc4dd8411081e101441d89bd136a01bc0b186cf0ee212042bc857b13821834332410b87de0bc417382ed135e0bcc477811f0656187c340810b0d9219f42498489092e26c44dc8889081a337c36289b2821726bc17e811f02c20fbc340843301360e1c444877b092e042c70d878f0b6e17aa340c9b7091e14dc343809b0199034e34080d28e270bc417382ed135e0bf417988ef023e40a483889bb0a522704365c6030c9e0f4425e468185da0bc434089b905e623bc2778713093226da069c2ed05e21a044dc82e7135e0bf417988ef023e0cac36589b7019a123c66f809b01ba034c6c3883a8d970bb4178868113720b9c4d782fd05e623bc08f832b05a613fc814849920e226ec29489c110fa125c4448cdf01ba11cc365487d85e20b9c17689af0c060bf417988ef023e0b4c196887d1282193c4d985790af626f4445c56b0b551a0617882e705da26bc17e82f311de047c196848918be1b24445867d07ea0fc4340488b85da0bc417988ef09de26dc38984a111151c4e17882ed05e623bc27589bb09ca1c4c2a24c5f82c60584035806f01c220ec44480bb0062222e1a589b090fb1ebc3da8c5d0da21a140a5816307ee0134035888a8e270bc417382ed135e0bf417988ef023e147c29189b9138212242e5871318be1ed4368816101ba039407089ad1e562222389c2f105ce0bb417988ef065a15e42bd89bd0b5615ac4d984f107e219f46f586c901362222365c1610d963174364814b08a21c4c33e8493092e26c4444833f023626cc018805110751c4e1f983f113620cfc4d945f58b7217d2362c0dd05e20b9c17689af05fa05843658c5d0d0e1b242a183ef0a820bcc47782d309e2052c028883b082a102c4d889b51d4e19f44dc8493092a26fc44485b910fa11d42294323823e048c49f89bb0a4a05da069c2d30d9631740a5804d0d0e1b2417882ed01a610cc066832b065a0c8c08d80311362123429b82f105da0cb41fc83ff0d0326cc4de856b1b150c8e2a184ab0952127c05e89bf136226e401789711d4e0a5c4da87090fc608144d4409b935e0bf408f832b05a60cb40b0816301ba01ac08b81151c16337c2a18483095226fc4dc89b101ca26b404d883b005e02e44b8804d052e052c36086c50d8e1a041918ea70bd208144da85c90b9626a440289c0813701ac4d782fd023e0b4c036840113521c4462e814b01361c4c14b8ee312e142b61fc871118ba052c0268051111702e441d40cd819a222406789b6819b034c066888a9b670a1c6d9828a840f01b410380a49b0f0fdc03786998a361a624bec30f02f105d62988174827304dc09c493981da361a49ac411211121f625582ad0be921a62e8864c8c4f189c434888101ca21f2434c0df01c225f2313c93910d2038c49a45fd89d2143c2fe86269c37125c34245d98bb2386a849c403212542ae070810ea1530b841868330991f385474f8c8f188d429e2228544a14b101c1b550a38756394a850cd271afd40d62259034a13f102c839509d856e291a068c35b01a1426e0d78e3682e705cc0bb509996ca2e1415b8b06a12f110c21f8b78a12b10f45c04bd1848a092c5e850918af2193a4d5c01f014d250628683f106dd24f64a08083010a24f24a0c941010226aa3a8c4830a86033406789bb135e26dc4d8850b0246128c29b8751137e1b1c35b86810532052c777804d212211ac087509384220292848c019017a03344d8801d10753ab60a48eac853f03f408284a5053d341e6838475211604d4675508f827a0b941674d358a4a14ac6754d318de21cf4698450788ca1bc437a8bff0e8634d20aac50705e60552846c44b20413f0624c847897d712cc3e247698ed23f045f54de5800e00140474d53843e1f6a6a7cd531bca353a845c281047d3b260248ec8a1130174751508783a2088c0c85085809239fa840c33d20fb305c3af507781fa0a7e14f811aa0df156c3e2505f91aa241a82bce4709a2001c1c850478aae19ea80bc8050c293ebe7c68fae8073000c01c4fd59a4e3d0a214c42906913eae7d5837a9f5304243b186a101a93e961c9817c9f3f154c2a44f8788b619e27bfc5550a913dbe23386789edb156433d4e59809239627a5c35b1d713c6e1e48c1a9d5b057475687909ab710841a784331ab534d669a8d7e9e2b000438e4f0988b63bf2652c0c519490e662ab83989deb0f2433c4edb8aae2fa2745c6890cd13a1625b8cc69cb710cc77e4e49835e061a71bcd3d0335383e1e889738ab60dfa43dc973105e007443d497992f2264c039893a9adf30c434f86689a7b0e1c3714d3b98721d8269cc3871edd349e5ff86f2998f) (ReplayFast.packedGroup 6 0xe7617882ed06460b9c4d782ff005a26c4249809d137a0ffc17988ef0a7e0d941b7c0d313710d9628a85cb0d0a1ed43c7864d0bce17ec2d8863c86470bc4176802d136202744de83ff00fa13fc83885451372129428a85cb1bd6222217ec57905e20bb401689b1013a26f41ff807d05e623bc17389af06560b4c19685450a0613fc4d989b7066a123404189c10b2e26a477287750e0e0d7406680190235081e17882ed005a26c404e89bd07fe01f417988ef05ce0b4c1969071137212943a88888824326dc24683ff0246143434285370eea1b1c5fb8481029625c441d80cd009a00bc839409d80fa0bc4176809d1382162c090416381e2337a090c32d064a199431a85aa813b0cb417882ed013a04844d9409d80fa0bf42a282f105da0bcc477809d0a2a081a04ec2f105da00b44d883f900fa0bf42a282e7135e0bfc04e89bf09260bcc477867d18ee058c2bc832282c70d9417982f105da23bc03e802d136202744df849307f219f463b82fd0a8a0b9c4d782ff065a16ac2af816306470c8c328416385e20b9c17689af0c020bcc477802d1362124c1fc87530e6e0cb416980830c9237ac0b18889137212944db8335073a0d2c3e2436585e60bc417688ef00fa00b44d8809d137e124c1fc867d18ee0bf42a282e7135e0bfc32683238b96081a041c3f90246180c4a0850f215a26d429b806b0d8e1a1c1fe814b127e0144041883a85fb0bc417382ed135e0bfc01689b1013a26fc249832d0a0618ec27c89b30b5626ec1fc85790c06143c6a2416385e20bb403e82f302c623ba103c9b902c741c4069c49f01990276195832d0b5a16bc31c854b0be501f617882ed005a26c417988ef05ce26bc169832d013a26cc03e853b05e20bb4195848d092626dc4df80bb8b7217e203ec3f900fa1424856853700d61a1c1fe893f0a4a14c429789bb138226d4301836e813b0bb417882e7135e0bcc477807d0a76142429c802d13620b4c196809d107602ec49f82fd01a61edc0b1853707e60ffc4da89bd194214842b589c1137616ac301909082c714ec28482f105ce0bb44d7832b091a124c24389b7137e26e42fa851f0a5217244dd89c10c061932069c2d3065a1b1c343814b07fa013403580b8817701f4069409d85da0bc417389af05e623bc03e802d13620b4c200809d1112125405d893f01a71494298852f0a5626ec4e089b51372180c17f8ea70e0a0af205dc50905fa02ec03789b50a4e26e40708dda817737640b1409d85e60bc417688ef05ce26bc01689b1065602742008509065a034c49f809b01761b3c341909302e326f4090c56b0b5d034e29d85090a4a14c42958e17137627044dc89ad0c060bfc2438c8510d102ee200850900de026c4da86c90a4e26e4243867c813b14ec018c019003a046c444402d85e60bc417688ef05ce26bc19582d3006200b441d80bb0a8a01f4090814b009a01444d9809d0032046c066833f1e6218e41e3409d85a60bb417882e7135e0bcc4778031005a20ec05d854500fa04840a5805113660274284832d01a627042988ca1127e26d417e816307ee1b3c3419093040e26f44d485911115034e16982ed05e20b9c4d782f311de00c4016883b0176151403e8121029601444d9809d0a1205c4292852119f624fc4da89b91ce6034c1fb86c9137e19f4242848b136e040e44485b9020505c616982ed05e20b9c4d782f311de00c4016883b0176151403e8121029601444d9809d009a14244dd8603064612ec25e817106da26e467387590a5618e431a89b7027e10fc596432385e20b9c17689af05fe0cb43a6872d0d3a1ed4849864f137a15e4445409d809a1514284809d064624fc29285310a5626ec4e089b905fe180c0b8874d0e5a1c143da82bb10d23142191c5450a120bf403789b519ca328429089b9138226ec30181710e9a1d1c39686870cfa1ed40b084610c9905c625d84bd08360db43ac89b6824326bc477854500fa142435e8c770d921d1c0908171127e0bf40378161136a33946508521137227044dd86030c9a11a425d41718a121494298852f137627044da82ff0d95048635e87470d9231dc36389af11de01f4284812113720ff449f85250a6214bc4dd89c1136a0bfc301864d07ee12ec22f853681770bb417882f30a6a23ba01ac11d064500b617982f105da23bc29a82ed05e200d417988ef005a033203ec11f024624fc29289ba805b0bc4176832d005a02f40198971003233dc00580310a8a00d444482e705e60cac19280bb1ada05c422c833f136617e44df849706ca42142f583f107f626d44de807d07c6164a2f5c971052a01ac284867d0a6e1b2435b8121021e26e406e80e319b626b21b2c4190a120bcc17882ed11de0b9c4d7832d0c7a16bc2fd84c9137a26ec1fd812318ad05c617682950062151428482f1065a16c431c85b9089626fc1e38497136617ac3c7868507e20fec4da89bd07c616aa05dc2950062151428482f105da0cb42288141067e16c431c85b9136616bc4df89bd092e0fec70d8ec0805b00c42a282ed05e200d444482f311de013405d8019005a00cc0548971052a033c4db817119aa010c0638cb700cd05c617882ed05a60bcc47780cf136e0b9c4d783250646052c35e86c118ee1b243a386b106ca24fc295817113720374245810e86cb142417882e705da26bc17e816102c6)))) (q (q (ReplayFast.packedGroup 6 0xa340cc826c8207126c85240f18a3a01cc2c18fce81db194437681ec81a70b1c30e8317047d0336001806681770c0428d816481473244109832503f902862248348813b06bc13386d68137152c2e385c104ae17da042c2df0c55020e28c83f30d0901f62798dcd19d100d611187da8063089410b402d85e20bb417382f306560b4c4d788ef005a0fbc2a18031136e13bc03e8035107610542058411136226d44d98335019a045c08d809d00321caa01ac031005a0bb417882f305ce0c94169832b135e23bc03e89b709de150c1f780cd022e046c00c8035137a102420789b51366027402880830a6d00d6066832b0a86046c00c8117064a0b4c4d7807d136e13bc1f7803500a226cc2068405136226d404e867d0d92026c49f80f101090276289851b137203c449f4035842226dc277853d07de150404180a70a6e1a5c62e814b023a047c0918035127e26ec07880ed1372325428983d9136901f64db84ef0a8612342478491090a26c44df8889137210342038415082617644d989b5107626f44e0857b00fa21f408f8163127d01f63618771090100c601682f105da01f44de8413136200c42498495020626fa018c2f305e20bb4477802d00fa26f420789b309e2105c41d8051081226d420989b10a860fbc2a082e7135e0cac16983250062020c39c809d06660e7c1a589bb13721094834409d864a0b4c17682f105ce26bc17988ef005a0fbc03e89bd082e20ec20789b300a213c41958543082626c40188083081226d42a084510a6e3a9c28689b9084a26ea041c6c70d3a052c050806b006901f601682f105da01f42068405136226d40418085869626e2041c2f105da020c4dd802d00fa10144da850d081a26c4208883b05ce26bc17988ef024613ac2a1853d07de15041928085137e124c342867d0eea1d1c24085790af6270433285fb0c620272042c2f105ce0bb44d782f311de020c4dd802d00fa10144da850d082220ec275854307de150419582d30b7217d42ec84530b922704213847505fe15ec3e68c7b19360434444407d85e20b9c17689af05e623bc04189bb024613ac01683ef05a60c944d9807d0a16143428889b9136a24fc2058407107626c402882110296028c361806b0d06328c053801d111101f617882ed13660b9c4d782f311de020c4dd812309d600b41f782d300fa26fc085893f010a20ec02880bb02961afc4dc4085864a0bb417882e7135e0bcc477802d0a7a020c4dd80851382048c20a840b136226d424989410bf632d205dc0510296028c62e806b0e223a5424b8888810b0bc417382ed135e0bcc47780831376048c275802d0a86150419582ff0c06143c04289bf0b7217d42e4864d0f5e1d2404ec4bb0832114a042c50f05e20b9c17689af0c060bfc17988ef09d600b41f7832b021624fc04287b50d0a386c244888902c626e2042c64d0c9e172c2e6857b0afa26e44d689b51352022471f4083805a150c2a082f305e20bb447782e7135e01f44df80830bf618d4318860d13820bfc04e89b309e202144dc842508a502761f78411080a20ec4da82110a323afa041c2f105da01f44df802d0106104441d8211080a26d429e83ef05ce26bc19582d3064a32d44e082ff0a3215ec085870f127e0a4414b8299135a25c444480ef034a24e4142408385e20bb403e802d0a7a0bcc4778325136613c4041809d196a2704212802d0a8614f423c82f105da152c17389af05fe01f44df802d07de0b4c19683250a9e17840fc89ad13520a442be82090e1d027631c82f105da26fc016853d064a26e40428cb513810216244802d07de150417882ed05ce26bc17f836481070bc42cd802d0a8215d431e407d805a150c19580ba805b0bb417882f311de0cac01684ef136e01f44df84a3017501f617882e705da01f44e082f311de00b427589bb09de26dc81484f1136614cc27282d3065a0c94042893f0a4a151425084a5111205c414c89b11372172c4d782ff1dde327c3c38211041231dc41d89a90ca20204657407d805a0c9417882ed05e623bc27589bb0a46183465a402d85e60bc417688ef05ce26bc1698325005a26c403e809d137a020c4e080d30a8a18dc27f84f90cca26ec2bc82fd024226d2069c2f105da020c4e0802d136202744de83ff00fa0bcc47782e705a60cb419280d3093a12ac4dc88890ea2183476940d385e20bb410389b70906020c4e0802d136202744de83ff00fa0c944df83230d0a19f43c787750e8e034c4dc836f0cca198c2bc85c90b420c842f4436f85e60bc417688ef05ce26bc2fd860d1376048c83040d385e60bc417680d311dd0c8e17882ed040e020c4e0807d05e623bc1b782f105da0c942858517137624fc3068ed91d11081e17882ed0106270401689b1013a26f41ff807d064a41c42518207094a26e44df860d1112199433185790b921e346f582090a2626a42cb89b481070bc4176807d010615141ce84a3064626fa1cec07d0106151424182f105da00b44d8809d137a0ffc17988ef05ce0fc44df839d07fa14541b743fd8abe0cb419286850d021d9c3ba883b0b3a333c2bc857b135224f40fe43f189560332041c2f105da00b44d882f311de0b9c4d782d3065a140c27f84f9136626dc4dd848d01050e7617882ed005a26c4249807d05e623bc17389af05a60cb41ce85450a0613e44d980831375) (q (ReplayFast.packedGroup 6 0x39407185f710d6153c396416388b61b0c31685c10abe17ec0b1885905ba15142848517113a203c44d88a307ee121403e4517819e18ea16ec483094e1cda147c4f70a4231d2101ce110956382c73285250a89058e77e86c301fe2b42090cdd31fd218b42e085730e2613dc721861305c20abc027845b081e0a9c120855f0bf6096c04d853b090612ac25385ed1caa0c1c2bc85a70b1a15342c7833108c20b0c18780ff032206a40e185d309a210b41e18c1f0e6e2b2409081631136241406789e482c72a340ce86e1184208ac1e78ae082430bdc0b185170242080c1338ae1079e2a3a101caf1079e2a4a090c2f702422484491885d11e223dc2e8828f05ba080c63c4121824222e445d8ce90f561742090c0cf051e27fc50089cf1386080c090416382c621bc46c80cf12b5058e0b1834b11ad058e0b18965019e21da0b1c51319d201f43ce83f318ee058c4ac47378e6e0394071886f10da215439c88768e6f21643a3851701c2226444d873711451d1e4a6894b12a21ce6289873787e601f22e9c4f7095e136c06583b11b7a174c2358a65194e2b0a2e9cab715ee174c590430789ee103c2d682231dce0f0c26b86ee8137374c27b8fe905c218b42b9840f0a8a026c26786ee809f374c3168573081e17047f482a70abe1c4c27b804f08b235942a284cf0a46149428f861705c2390c2fb85c90a9e152c76a810d0bbe080410c86ef0bf608dc67781170e161cdc067892f11f6247448388db060e23540784737912a227c440872d83322d12027cdd30c5a15cc2078fe9009e0cb417085ad0e57162c30b404f9fd218b42e085730e2618b42e085ed093a129c25584831ba613dc2b98fe9054e157c2d885fb0dda185c721804f06623a4c23090a9061e1cb45068a0f138a27544fa88bd124a27ec4f5896305be080c279872a8e5b1c14041892d125e245443088f311f6247448388db05ba080c395c3f3051e37da041c0cf115a232446388b50c46020c3d3404f8402088c10c82250e161c1402788c7019e24b2027c6230f4a1ea4341804f10c223cc47488fb05ba0a546898307125d013e06788ad111a205c440804f080226aa385ca0d141e27144cb89d5117a249416e8295060e1c2c6744713854e1d0474c831105c20cc42d385d70bee14ec7e6470f851a2f02382c4ef09da24b2377cb1d0b591bb631685730fe6162c7fd46cf8042292a365c3d50ab2349c1a946c7848e072c3778c2685030a0423a859c8b7b0f3460c8d508b3b3c846758efd0b7a1672129c51f08fe14fc26f424f849e094c19846c589aa36e462082cb1b211b0e2928f828d8313441c446bf8752323462345358a6a1e2c68f8c888d7b381c1de8e7103b23b9c1af836120ea00cc82c80688d6f381c1de8afc8d470114773870d19861f7a34ec35b079a301a34bcedf1d420d22343c41506891a0610a83131dad19f631683451ba6354c2b8408f8c5a15ca046c08d1e7a023a339c0072119199645280e510f119463288ae9087a2bd2328c43f08862b922ecc985131a0d2c4cb45d18ba21762327c4010e2118ee07080e3129d18e646188bd0ba2227231bc389071a012c26e462b8caa19642fb832f0b59183618280f08c072cf41ad8a328a2b144c28a8994855b12ac15685f68c03340c6f2906c8acf17e42b388428bf3007c00d88aa8beb214c4168815107e0c1c06f80f08bd706bc51e45e996c206bc528418f9b36063a2d9c2470ebe1d542d945e7a12e42545cd45d986063182076c19901d9172e28a898e86130c2432645c7818a40e223dc53d0a8611ea2dccce5068916ae61885b70d461df22d0c3a10a890e7e6ef8e61188a101c1cf44a3894616f46e1823a8b3b35d42f1854b1d49165e225842e8b2742140248ea107b238522c8cfdf148115ee0248f0c8a6f11242a24535887e092c6ff453389721f12295c0631d6a019228dc1d9076e374a28cd07f0c2914467cf83d51a09143e1ec838c8a1b030c278c045187913ae061902089cb15745f544bd808a428a25dc011181112a627e8544894b09a4819415580d215dc64e8154892b01046b044939d7a073a1b4c0c92071068e6e483b103b21f7c1f083690ae906860d081a30321068618d85e504260cc472f81cf192e364c11c81a10ad1123e1268d928553149415484dd09c2012404484f7071912362ad8e44855314941544077813201dc336448982b6116c0824481895212942a1853f08db0d1c1e1446185c2234a22fc2371d65116629084050a89109e0228f0c8817307420f43ff896a0ff660e842087e3119c742439f9d420cfc266838e873b07bc0d3436f8f9a1294795907a86cb2ff46568d9686c710bc21684bf08da1512191c4d307560e841d3804b088a151417283218a5e1d3a172c145027a0b945df43018096134c22b42a18542177c63942ff9d86372429083b1188e3bc41a484a1190e151217ec21503ee0c9c0e142e7846635ca169c55d097219ca0bcc17903350a660838024852f338484f8094850b00f401b841506c509b609e897d0285095e38d8d66842f15745dd42118e4a1c6c1a78e010671081e056806283f316d40f6c7550ebd05e6038802682ef1344217417599d640ac8244171863a05d20b1c51510d1052e0bc81770247003405f8cbc82430b7c19482f70e12344c63b87a90c9e33a42bc855f0b5504361118ed48217) (ReplayFast.packedGroup 6 0x1b9c2a580bb09b63cd42a28e1908221774705806c81773fa431685c1054e013c2a785710bda026c03781c105d20cc432b861705921b9c3a084f708b20c3c854846105ee17242af85b10bf6142428f80ed0176124425580e50916121407884ef021605944b789df143201cc1fa869882cb19343da86d10d0a0f2c1fa816512d5042e4f38a0713a2193437e810a81cb12142fa879d18ee1b2437c864d0a2e080c0728165081e042c1e589d28407237c4b6820312c1145e4f4890b040627ba255c2e9054e0cc417b85b11c16037425585f50f3a31dc364864d140a25a44ee807302c912ae4ed8967142e1834501449185d20a9c19882f70916124414684ab0c9a24a44ec8a1514260b7c08586fb19a512ae3d787b10f3e1bec08588f919d2275a248c9ed129e272430689e48917037470540bb8176265c4bd893701ca081205dc48b0c9a1ebc3da879f0da217d44cf897f127625e44c980e50175122e4d089a7132a2694476848504070fd403e40ed9fd218b42e0804f05d20a9c2b885ed013601bc19886570e82185c164851f0a1214f42a781c10dce13dc22c830f2152118417b85c90abe16c42fd80ed04060814104864d1342221c4d38995134a122c2c642098f5e1e7c2fa80f1019e2212102c99b126e25dc306898c840717242fd8203040a0064010801b06d624d442288411092211c10484aa840b0a541028491021e1ab463b864d12a63b844a24491891612444b14205852a081428b83090f621ac4087848b092227ea28bc295140a274c4f4848b1dc1081614a82050a2e01cc0b286cd0d621bec087810b091612444f5451791fe033c4ec4205861218343d886b1021e122c24889d48407080c42a885710ba18344334203840a080c44988c30c1a21c2101c4ef0406149428b84851192183444a4205917222ec448889b116e0b7c2be82050e1d14961fa88cd0c1a225a28bc40f1932233a101c57f10e503b67f4862d0b82013c17482a70ae217b404d806f0662195c3a086170592147c284853d2152152c37384f708b20c3c23082f70b92157c2d885fb0606080c02e80b918da01ac31385170a4a03b42d3857f90ee21d4437820987ea184a076c8c9118a227c44a88b5041215fc07645a781ca121444d88a3114216361fa840e8a4b227445e80e510e1145e067863b01bf258c06f89ea84071d0427b84591fd218b42e082a70c2e42a402782e906620c3c16486e708c203fc2c7806c81370e8c1d68545099a19543a0406f809e084c2a5821d03a60ca431685c10bda17242b88fe90b4e0ee41d985450caa185c3a084cf08b2026c29286e71d6608cc11b8cef040601b60488517151a0e142c6806d019e18ac037451781220c0c3118517116a320c43745178a2e033c4fd406d870a163406788d9104601b447b406f91a201bc40f46238c46193e1c280cf0b19188e3118a968c570e142c6807300e2033c40d46238292296a2d3c62d0b82169c2ebc5d70c2d184e242840e8b4f013c0e8862d0b8215c47f482e9054e17742d382cb04b517d62768622881f13b420745a7809e074c194862d0b823acc77e85a70bae1d022efc53f0a860f0a2e9c61b0c2e148c26d853f0a8213dc2fb85710ca6174610f85ac8b4f13dc26d853d0785163e17481d903b60b1c12d440f8e221e7c31143f7890e193a0b1c31b1b2504de316821f05860cc4090c6170cb6195c086c5ad0a8617da04fc4ed0c46144c1f98dcc813713dc813404f9ba604843a084f71fd218b430b804f0ae6103c2e082a70abe16c42fd81370bee11642a285c91daa04342ef85dd0a1214941008219044a024404d82371c86080c6778163151a0e142c684350872033c07886230f3a1e8c3d38c770d621a1404f881b061220aa04fc09f07ee043c14a88e48b1b12ac2c6895b00da273a2c6c06f00e2250a255c84b0bea20f21c2c75b10262024039880c82c7058c21a84390606033c25588c7116a0e1440b44ab8cca12ac0728c99101e0fdc44d44ab901221dc437838587ee01f2181d05f10b20394071885482c71c2c31d887101ca227204dc1210e8204dc31685c11fd20a9c30b82e10136096a078c9211266237447e8909060603c209bcdd302421d047f4862d0c2e0b8402784190ae6103c2e082a7095612740b18237026e1bbc2d3846106620c3c183c0ff0195058e31685c1093a129c25584830a76374c090874109ee12bc30b82af009e10642b98fe90abe16c42fd816304660b2c163906d1c860a3c26d824f01fe0ec41d483850402088c10c83071fd62b046538a62860f1cdc82f80830e15058e31685c10bda374c09087411fd2185c02785b1093a129c29d84f7095e0b8415784190ae60a9c120855f0bf60d1c721825b03220c1c0d48ee90446153423082c30662070c26d830f1cca0ec40b1858d157e329c530458d845e30ec3788bfb159236a421e8aea82c7127425384ab09060b740b18c3518762354041c7050105058e5b984230e7a2fec6d38b4e8243374c3168573081e17047f4812109ee148c2a285ed0dd904866e9862d0ae6103c1538e9905c20c4419885a70242175c7e641218a7618aa027c62d0b82013c30d86170bae1bb2027cfe905c218b42e08573009e116c6e9840f054e157c2fd871309ee390c0908efd046608dc16582c70662088c10c822504061b0c07f828f02c62b4422d862705ba))) (q (q (ReplayFast.packedGroup 6 0xc443a082f70ada157c2d885fb0b5a04342a083ef0b92153c0e085dd0b1e390c042862701fe08141048a5f00a202ec325864d0b06172a05dc9a1134e1454309405192ea2384028882e814b18b4090409b86360c3430b4083809e006c7f482e90c5a1704153821f066204dc2af85b10bf6029432d86170e820abc2a585f7055a3f1429f848301fe163c72180bb0ace033c16e80830135033e25780ec817718b42e080a50a9606a4156803f147902960d4804f00363fa431685c1054e087c2d685430bee17740428091035200fc07f8ad3147a02941c28aa8814b00844ab409b9c860c0a042ce0b18923842037c5291f9501b63a085291f99007e30d85230c2d006e31685711fd2013c17485c1054e157c2d885fb00da17dc1568fc52062150c29d848300de058c04d801b068e02ec1d890571ed21b9c042801f18da027c07285791fde199c18b80ff0c4e297c0a48abc80fb28940a48a1a80b3086c63f401f8dce06a401f8059003e029403e80df019e0fcc07040cf819e247a070c513081e033c49840df819e24aa03ec84f124e284450489fd080201f2052c021052a33e45278a3114921dd409286b5021d007e0d4803f0216100400f885f118222f4459807d8a2601f200fc401003e232c46280df116d007e00f8401041a33e45298a4f1462292c3ba84370d361a1405284b107a6313a02cc6e700b2042c45588b1115a22bc09888a8810b087484480b90662002c024831d01290166373808502ca01642a68fee810b1b9c0b28059063a05c43e182870c010166067884313ea27cc4fc89cb12aa13cc18280e11b0d006e04d8fe90c5a1704153804f00de058c03685f7090614ec8188fc5055a15c4174855f0b6217ec73a82ef00360c4411982370596163c38a866720da418c2bc803f01ca016404281659042245c48889151232244c098c40301bf144c309405981fe016401080df060628a206fc021143e052451840598122042c1c2801f1445006e3168571009e3fa41778e750b8201b47e28efd044e026c153806f02c617dc241853b0a8614fc81882ad07260ba40e382410abe16c42fd861b00360ec461b84d703ba31b48318329040200fc67f857901be0394098860300b2052450f8021003e042a02cc05902162174430885f0802144c309886480b300840c48a1f00b21b6a098c08510b6208448b8911122a246448988f5121a0a54201851309da0bec6f9408582ca021409881d31021059645880cf13f104c63d287711d8e22bc06789f681cb027c07288311316261c4c4898309e604c2072c0e504061004042807d0f4a1dc4763899d0a262642072c83710661ce441c40df807e037c072828902c9039614580cf021603946c0843d19662bfa145c567145e28ac6c0833681bf00fc04f80df051618942fa82db121d0a2e432828b1231037e3ce87a50dfe1dc406f8ec719f2208206fc86301be0a2e6c086ce80370bbc77e822702c60ba42af85fb09b60474655831705ce1c540ed83310af215341e1906304020a2c19980dd00360594144809f91ca238c47388e9013e23aa144c20305be02143ce87a50dfe1dc41448ec7019e220a144c98112ee0bec15d42039332267c4c989a309de04c20b2c81d1016033c41a401b82ca006c0e98823104220a4412882701e3144c07841d3819e213442588510e72210a00dc2950036043c35686af0d661bfc3cf87711d8e037c0e9891f069624aa0e9cce9019e284206fc9f1139a037c48b41658216039607285f9003e22c445688af115213b4098c5130ed5042e40b88071026204439c881881cb039446288cb10c622fc45b88af09da33a4289879f07ed0396201859f0ede1dd437f870706ba229c447885b01bf0bec16c82ba813701bc316806d20623fa42e08fc5054e17dc2b8804f0136186c1c080bb1dfa174c2ca8d73195502ee7f4804f05d218b42e082a7068e177c0ec825a813701bc31685c11fd20a9c03685f70a760c442ca866680df18b42e08fe9054e01b42fb85430a7e40c42b8804f0c2e1d0405d858f00de0e041478ef7078501be7f4862d0b820a9c027857100da3f142fb86170e8240c405d858f013612bc15782ad0abe16c42fd806f01ca0ca475982330d8603fc06f80ec81e30fcc30940ed958a329c53340df89060b74181808301be18e2072c06f1fd218b42e082a7009e15c40368fc50bee185c3a090310176163c04d84af055e0ab41c982e90482157c2fd833108c20c3c16380ff068e177c82b80e505ba0c0c07880ed198e052454140ed81da2c6a078c269199103b673c8d1b163103961c386f5045e2b2a037cfe90c5a1704153804f0ae201b47e285f70c2e1d0481880bb01360ab4174806f01da0cc4230830f01c903b61948eb304661b0c072c0ff15f502ee3a0862d0c2e3fa402785c1054e135c161834703a6177a04dc1310dcd01be31686170e82037471385c11fd20a9c03685f70a8614fc8188fc5055a15c4027809b0652074c109821d05120c0c03784d708d901be048806e813718b430b874101ba389c2a18fe9009e0ba42e082a706620b0c23082c706060d1c2c785df0136415c84480b9019636f204dc62d0c2e3fa42e082a721521d04713809108c20b0c037c64f14ba052454d406d8c5a15c47f4804f05d2170415385c90bda026c03783310cae185c3a082c908c242a418784f708b2) (ReplayFast.packedGroup 6 0x110c7684755835e1d4e69e8dce8ea309ac563474d84ce02da3a4c55b0a491d1e33a8b068e6f1cdc58a47398ab61b2239bc54b1621191e61c86468e5f3c8c3fd903e8e5b0b5c00e470f8ab61c3a389c0c30975144e06185128e2309a47a8470f879a1bba385c3931ac51c2639287330f411c1e23287c88e0b0ef468746fd8026302237dcd5d0a91186623587b889eb13d430c46f9848e379a377c6790ddb32c43e246e788660aea370c26118a113961e684e48da3092c3fa46cf876a0d12364c3cd1fa91b0e74e8f8a879700041e546b59e2a0cea359c55b1621125e1cb8fb880e3125c03846b188664082357c465198d1ab621e869a8d53090478f469b8cf60dcc0be4699872e05f2346c46519751a1e219801a8d0b03ec72881008a4b1194292424f98de093a339cf891f3d19962328d208cbf401c11486539a8e35fa327c26718a20e1c12086e31eb2064a326c39b2101192e1ad8efa8c8706746ea8e488c8341f471d463d836e003c82a8dd68c7740d43398cd88c7334846848e488c573cc46df46299e4239046b646278aae1d82262c4cd098a0d1c2c6c3610b19147628e85368c4b0d5477b4623878e0f142258445204a35c2254c4050951184e8478144822f150c08b460d9cd60512303c52d0cbd05ce0b980fc88d31d042968fcc86a711a4002800717fe1a945fd83530792353a247c63d1e4e112482442f3928e123a0abc2f302ad0d8e1b184c7085d0f5e1c482f787ae0bda301d02f0827104c62345b9856e08ba295cc371d3e180c2ba43d9808a11241ec85b90b961a1c29545b9888a11247158cea87b3134c67585b91d0d0c8e1ec83228c070bc477646018a7214ec22945b588920a3c2a2838f0a3e16d21a1c445068517fe1c6838f07ae0a3a2fcd077020917de27e90a68beb359421545df8b7a17dc19582a70fe116f62e285bd0b8117760088d108bb333ac77e84cb214d174e6ba84f318cd172e222828e8b7b0bb432145b5800e10c22d3c44b0855168637a8d2e8b3f003401e4537893214da2c9c21b1925140e7e385031ac5163e2a283bb88920eea294c5291ae116361af85448b0715fc22486c119c60d12016c02d0c8902f63398d6320463bda046c08d017a36d41948d948aff0e9c2d0457da0e2186a2b6c4af02fd147e28f85270711143e024850e8acf397c255857705da0652298c3b30a3914963dd8d472141148e225801a8a3b0d7c1a245178772028228acecf0ebd144e2a28d6508e610c21e5c735079514267cf83d51ba113ce11f82e1047513be0e58a7489db2e5c2aa8b9e851f131c14744d9875a0e8c2a244c18a8a0f1c28f83888963110c840409f94b2027c54e44ab836606d419844a180920ea435f8e9f0692321c2c98452892315ac6a1448b876a3272242c6310b85120e1a3830b068905be79d8d471cad02560248e591d920f8427b83e9012a05bc26e447b819215ea236c4650ee5042e0858be90aaa2fb2230c24104c23c8222fc55d0d29116619d845b1cb510e622d8e46886f0f3c603424f849e0e1221ac0c909820bb4696441788ca10562a487431cdd06e60dc8120828741240638d6d20b6050a207c465087e102a201c04b018e3c321fbc4651ead0fd61ad8de887e716d417c817b852205ea1f7c41b06f10f762578ca6830b1cbc0c243d3887a3a0a1e5c71d1ad102560088094805f00bc835405d80ba35e21e1c29d05463c821d8c3b11cb101ce03980eb81d61a9c3b140739d3a1c9c1a980731a710e7e31a8572873b0f545fe43859a5a08ec137833086ff08fc30d823d05da0a6c198437784e208ea159ce9b071e0eb42a240558fca052421a84390f26301c3b1866908361aec3468ca7024e01541598d8686cb0f546034337800e31147308ddf1e2e1284191c3df0a890c7615b8ca6862f0abc1b2430f9d8a1e143bf86a901d334c40744309887e3a32182c43f0b6d0bde1ee854480533a2c01442ef8aae0dfa033c3b100cd0b7e1c387f885bb12d45e542d99f022d92164c5570d290b0e0e587f485771d8c3508fb0852f053c1e04295a03e2a8a147c4bf0a890a2e219801b0bcd0a265348a6f056e2a02143c5ff1d9618a2112c4fb1c8508362a28451076616942b8420980220a5a102d0530035080e022839e8403156c2de41d399ea06520e0c5590c0d05c6063830082cb0c3422f4163818e0c8a09dc55706ed04de162813a80b30a8c02c41318a3a0c22090c013073904360608d0682170db476d40f189ee1162076c4f90c810396060908a81c314c47f740359c0e0ef40ec8ee7006a15d206fc41500663ffa067c47b205102ee33a8b40817313dc290838109b2031c76e40a59a76108a04fc1cb155502160e58baa81070884198407d8c6a418a038c26504ce3342028c2252085013e1f08f68803b4054384401b809e006c10f8e931fd2013c00d821f0c5a170415382e906620294230830f00a2007420b8ed50b5a0ab42a681c10b1e3a8c66280b880a3013c316801b043e40c42a587da803b013c00d8fe905d218b42e082a7043e0cc405283110e8212bc157809b026e157c2d885fb01060244028854b0a9a17dc1568fc5038214fc2418627007e03fc2ec858f1c86027c03e887b003a02146f8897900e203c4418408594ae329c545401d930620cc00e887e80a318b47f4804f05d21704153801b043e0cc404d8083014a)) (q (ReplayFast.packedGroup 6 0xdcc01d80d517120f3c37787c90aae116c5d0842d086214c42228d6481ab04741b98c650bf61b041e786ef0f92156c2ab8b7b08b62e8c5d0842d0862152c21980d5174e05f453b85fd07262b4c0068e6501fa09c413c907903b6374c7944709879e3132322c61709f21912380c3931aa91aae384854886e70dcc5ca44418a962f921b9c37300762a942208fc30ab6152c55c4441896a1abc55d437380021c9c39a86c1079e11b421b84b51c1e11041aa837907260dcc21983350d560d043ba46cd86822dea360c03b17111aae1a08b828a5b116c0ad8e64888312d43fb42b98a962e9a0e4c0b100c1060e5c7840f172105e600d8b9682bf0a2c5cb410f8ab63daa06ac7630d7619a434f84af1d5a05246538127055e057c11e8241184a1fd477f8c3101aa07240d68441021e1c0415c407d89a2001c714839100fa0e9c2158ce5068d00ee59a81790306109c01d80c71619060e2968b9482f314b40c1803b02f214b43558b0b0d822af4132824518a11b0626880c3086210bc583846f08e6160a355c179007614b45858b0509a233ac8248b0708b601f477a86c082f314b40bc81839ed23e9c26b8b95018e38b20bcc03b0a5a2c2c0bc81828c87415c360846f08e61362296c52d0f5e3e9c1d58f6907923eb4321804f0f5a1aac5668b7d0f622dfa355cfa70f5a021c1c98f69079219d43de8c0d0d55190e7d383ab01ea1b343218aa3159a2d943b7c4670e53099403946cd9f4e0eac66b8b7b1f4e0e4c7b483c90edd1aae51a8c4b144d0d761ae87290d9914b659a852d0d561ebc7d387ad07523da41e4804f0f1e29e453d8a5f0f63154c7ea478f8d561ebc7d383a90a5a021c3d68ba103962dac56982651a311aae29687af010e3da41e484d71f4e1e3c0248b65048a1aac17280bf159a09942338f1304591aae0ad8167159a099423386aa810f0314043478f8f5e3e9c26b852d009219d404382e502ce190e5b58c4b15a5021e26b8f6900920b2c0438ca48a5b29dc29687af0f1e089c7d383a90c851e3e3d78fa70a5a0e4c11384190c86000438e8b7b05160cf207ac04b09ae3da406280f48a5b1ebc3c787b081eb03d429647b19ed20f2402584d70cf2119c0a987b10a5a2b2a3d8c04b01ea2daa3d7c78f16190c461888d708a5b031416587af0a5a18723d7ccab059634a40a240f589ae32ac165800901ea05123d5cc4306b63cfa3d4cc4706921e9e31981408f4b0524124843f01b51e8e7008c068f3f15243cec7430e4a1194788479586b608423c7c03b16691dbe3de8a3c80771dbc01d8045172a38a41d5818316f51e362fe8bef0a962fc23c5c0c31e191e1e33a8b7a8edf00ec25e876e8eeb152c5ed476f80762dec000804507a51dae00083f68eb70ea474f8e15095e0f246ad475182b603fa311ca790a9600fe2a98a7a807729dc01f803b0c45194e12284ef84ce314201dc03f007613bc20c84a10c872dac5d08245058513be01d803f0f221a3c20c8049182a12845698ba10fca072c1aa8795181d014e11f82af194d00fe53b803b007e2dec0248053030713447148751072100fe01f8b7b0ec61a8421e8c31048a2daa01fc03b08f600fc5bc804900a5025e36d86e30c85014e3b186a10f221a3c04b8b970516014c7688b9a812f0e6c2778c0e80a73f641458d8e807f00fc3b58b7a807f2dec74e871d02921d8c35087910d1e1dbc21e81a9067630c406b83550306041c0298097007d14661fb867f1b4d00ee554803b0a32194c5bd474d979a148c5e8465394ee188e74e8727172a134405e8ba51da210cc69245878a962f4a28cc03b0a322dea1ebc4cd07ad146628c854b0eea19b43498ba31a160f540f4875315a6301c03c81a9001a3d8a2b6c56d0841146674e8ba709fb1d143938653201d0d662a58b8280fb0e8427e83a909a201f40038622830b1344064875b0b2e0d6203ec4d10b2e391c29485368077146401d807c82f3001c2c3403b8a3200ec1c38e9d0cda1b8c393871d0d161d340c281791e3a1e1c04f474d94421d342f587530a9629023a6ca45146a17ac3a64519807614643b5c5eb0edd05e60d78f4d06b605e23a8c393079205f46d086788bfb11ac3a8459b84d63dc201dc03b0b3601f62fe8b950b0e030c2a58aa915a62dac132807c8bfb2e542688587000e030c1c88ba71e362b4a2cdc03b0a332e542689049086633ac22d85188b0f391c0bb845b0866146633c817d07920e4c3604359886a034c28c403b95521dac01d83578a9607ee1c38ba31f3e2e8201dc76b00763a7438e83870dc6065c2a581fb06ae2e944f0843b00062e8c7fe878c86af3a7438e8745070e1db42d8862d003610cc0be833b07260d5c1ac8dd30ae22dac5d181c7043e166c1ea81e90fea3a4c2c3842113a2090c2fe476b9d3a1d1421e900f174d00ee01d876a80fb300c5d1403b9d3a1c743b7878f06760d540be839303521e2c03e800300751e3e219843b00362e923c6c17d06760e4c1aa807d00751e2e4f08ba5003618b4219817d07260e346e989010ae11e1e219843b00362aba3baca3d15521d545d1407da07a15d403e85708edf19d42fa476b887a29dc3fe8ba08ecf10f40008e82866f0eac28783368beb0e1c77f86e304820674130823a817b02f42d343118cce0c941888f44895312a423f85f48eb71344675904909320ea428f85828eb3) (ReplayFast.packedGroup 6 0x1a0e03e8e4682eb134c02581748ce7278c61746538ab22aca31dc2450b7118e6122862b856e3dda17ecc9105fa06422f5c23f1c7e04fa2f4cceb0c563bf22dac2491661168e7178a99086116262ab8b7c8233064c08c81948b0f2b5415d8a3e8b0b41f419d458389de36146d44565832636ec0ca45359ff219ea295c55d17090b4e1ca82d28a17156c2ae8bb68a0715745de445f8002117a27dc26f04ee0dbc19882ed05cd00e66e08038886b10d407344e9848218a2273c55d175112ee2ae8b74891f15745a6443598d6135416584350c35118e2228582888311142da428789d20a1a20fc3a9205d1076225850287f70ea4295437f81a60dfa074c53901d10fbe0618440870b10d424742f385e635b21bdc3a106910dbe637838486a703241b741a3875215da050c3a70141033e21280ce825f1a8c0d140f589f604ba043c08701e900f60c0803c852310fc29a4071852201c219ac24b0886036a0f4c269184503a627c90712091025e02180c70a72053c261826c80f30dec3fc404d8e462ffc35380e8807b00ec5c48097007a07a403c811d018e01ac2fd804d0e1e0fba03cc1e9012e2c3403c870f048a13bc1f7422b88ea386408084331ea901e604b807906a613bc1c386f51d3a1cd439383ef1f76156c1ba826516f60cd41154353848a025a0bcc1791735025e5b5809700f23e7204bcb6b06a60fec04b803c87f707a40738b0d16f618ec5d286b11da10d4e01e8097007607a40738b0d17120f2c5d08759072e2e943438fb88593411c5d041e9972a01e636083fb052607a4164807916190b261fd86c103d219d401e835305f60d6416444019ff2152c59343fb8d8207a47f384b50f0e3a7435787270e6a2e9c2a5837517450fe600d8b8e86fb119c3398d470f7507a60f4803d07f2302c1be43f98d8200f40238e9d161a1cd425a87750d5e0fbe15c8ba286fb09141be43d1950a303452641e996d607a41e886c0812f29dc606809714790f4601e83870dc61f5458680471956302c13085eb03390df66128a3c815302a479c41e98d822dac0f4803c814b119405241e995a60df40f486af0f222e9c398854b0eea2e8a0f4c1e916190df625784b5161a0b2c686437b8e4a1ccc1ba43358cd21a7c1e686c30f8a301c19a8f6086f3156c5bf4375879a36c43cc834e86a70d4c39e8f8e86bb0f3425a87c485f7119c3c98d4708390b2633a873916fd0af67fa852485270dd433d41e9897607a2121c495066107ae257874083d30b2c620804702ce39b41758c5283cf006c6e984331f4906b61c38ff10a9101be30a806f0c3506ae0008735072e0df46d5817c82c3006c5d540d588ca119c5754079818a2daa01ec03d15510136133838709de1b8c37a82431b522fe461781ab0cf60bec15e855b03d61bac381403d807600f4586804d17121f2422d8d9f17290136026833301aa00f43b781ad0d820f3c21b83870f9219b424386e308c61a4c5d3854b00f207a45d14079a1362fe403d807904c60584200835c839b152c7f841ad870e1b8c37a85fb04ce13bc6d48c2f17f2090c0d581e7057a1bfc149404d809a2aa20afc3cb155501365bd815f01aa00f40d6804d0bf60e1c37a824500021fd477f8c51045e0b240d5826305ae07342b282bc835b00ec01e8b0d02be035412285fb035a2e1c6cf845b06f218e451c437999ae1ca456741ad848a10f41bc86db0dea3d9c0c481ad03560dea1bcc71b0e860cf419d841f06f210821bdc22d045e098c396415f81aa1b041c386db048a00f45868b7b14ee0e5c0c4817d039610cc21e8db902bd0de628584e7090e0fe483340e5879e1a6c00084370f921cd419a83ee81ab2dac3608aa9007a2c340738b95007a2c3465582610596035456980e50e0e2e9a0edc2e7033f18b431a825e826318b404d40fd9fea19ea073c4d50d8a310465582cb0c360a6c12f8635086903562338072814f3ebc34a403d8076035407e84190192030c0cf800502622aa421b83550cda1a942fd8197014e2b4c2fe826502ba388407381a9035e041c01e85e90a96294a0cfcb671542067c5718bcf0bfa161a07ec0d5007603f40ed8e9d0e6a0de455a900b0eea11941bd4379972a10dc1aa83cf1d3a1cd433a84b507fe0de421983930d990e6625a820f879a41ba0edc20f154e1f540ed437b9572152c55d420f833e083c3c68f84841f10dc1aa819f079e3a7439a87270cea12d4384846d06f20e4c1a2835915cd076e54680c11541067e00087351c1e0f440f485a315c503f607e8131954a00140ed879118c6194c3a983d503d206a475c8f6300f103f6552813116ce2e34060854b01f904c66858aec814f1e4463180010e6a0e1c3b686e303d20f442ad87550ea6067c1bd807b00f216142c481ab02620fec3d986830ee2029c1cc820e8eeb0f344b9437b87a2156c1bd474d86b600043c9871d08b6368c78e4097835e0e1c04b44418a62145c1b9d021088a144a06ac0d515510a7e69e8da6823f0a7c21640d58d820dcc000872701aa0f3c08f877281ab19b45fd80010e4e1b0406a8373079e30043778557147a06bc612819d0482098411d874d0dd1076e22081da8ca71d5452640d58d8203541b983cf0f92047e22d842d08660e1c36d866d0d261d8c61086a1048a3d9c06d8c51045e047c0cc807a83b7194c5f340fd959e17f45c840d596d6))))) (q (q (q (ReplayFast.packedGroup 6 0x32ac16582610c8d06e6033854f166a05ac5d38f5d08ca0124009854f0bfe15243af87431856067c127836f09f6090427981870352069c21184af1c3a0e446349016833f07bc3978ad2828f153c0cf41218a9e31bc127801b0c5a0cb425185c305ce06e40e2812082771e7436d40fd9d3e18440d140a5895e0a42033cb950a9a03f433a806716ca04ec2a780a516e60af45b3413b9b8e19d45b2854f0a4a2dca052c6750f1e2d92033c0fd166a019c33a816b014a2dfc5bb83cd0ab604ec2a78b830e7e2c1c05f828b0cde2b3209dc67516ee156c1e68b7d02761c8405f873105de2c32052c16b028e02942a781cb014a153c5c4855b096a1aba0e5c11d0e421524398874308362e441a68ebb055e08145c740a58a9e2c3405280bf1fb60a4c2838b90828f153c7d787210a921cc43a180a508362e22052c30f1f2a3f4c3a48b2680cf03f40b5854f166a19d40528b8303960df45838675000e0914145900f0e761a7c6158c3101b606245388147038e019a1bec675017e3da41458f5b1599072e33a80071ea61e7a052c4a10a9e0df2026c007014a2c947b483c9048a19842338f431eae013436e826903122ebc0e58a7e8cc33e642a98fd2814b001c2a485ff0e4a1d0c593900f1a8e029220dcf25096a1c021a6c6950dee39da00fc01b0c5a007c750430f88ce15243dd8725061d029605282a19c060d32107c2610542348c11640fd972a153410780fd041e33345b3420f883619842a7854d161a12d410786af8d5e2ed2330c661083519962ad8ba28cc30a4c3d68ad2883733345c4413b8a921ccc36483cd159a2b5409d8b3308363c2a324cbb5148219945bf46078e72174626687b6882f068c2e88c36882b3d1c5cc403f807e29e2208c35b0f46173a1f8ca3f0aa629021becf5d0a922e9c024879c82d705ac5ca435d9fc619ea19bc54d16fd05ae2a6816a861f10cc808416b82d6077e40a867a82d70d740b581df061e153433a8b7f018a089c2ac87470cea105416c430f8cea2e120efc35d0a9a12840ef816b018a03041878ad707e22c42187c54f044e031436a830f0182105c324430f82a60df458741df86ba15340b580c103bd05ae59a835d0a9a19d40b58b7f16ca2e142ac830f21322c1c61484b708222e02187c675017e2b34233830f102d05ae0b5833706b905ae59a835d0a9a19d40b586610c0e2dfc5b28b070fee205e2a78b828c0f0d742a68b350cc205ac25086d50c0e2db45828a6f039612dc39087650d1e205a303c35d0a9a2cd4330816b0c0e29a453d87f70a9e29fa303cb3506ba153433084a10daa05ac2a786068dab156440646078c0e2c4420b8bb48c0f181c58787f7175d198633a8b85176e2a045ba84a107da2ec4303c1cb0da905ae2a7816a83bf19d45c28bb715ba12841f6837d176105ae1ae80bf166a153433a8007103605ac0ef8b7f17062d945668465061d077e05f847d094219240ef8a7b14f2181c52f4649976a2b6c5d786078ab20df20efc1df101a14920efc1df0c92119430389c703962db2303c64903be047423289c703960c3c7cc416b8c0e05ac330481b86ba02fc59a8675170a2ef45ba8add0a0f09141348507045912ee25d8b66903315645ba48158a163f7236ac2450da90d762a78ccd06ba1ee67f0867a86bb20546668b0d0a9a0d745c88b931fba105a1aec50b0f720d745da4817886635dc60740eb88d6306c6a680ea902b011c66548138ab22ef2408c63b1779203e2ff8ad2901b3f445d5416b802605aa405caf30a911c562ac8b1689bb397c2ba426f84de1372089c2750226413a137c0490a7a0f7c6db425fa08241220e2c2a3038a1c5412f8223011d067e65582cb188209bc0cf8d7288eb030c23a48098af60cdc03e473d8e7a0fa214cc29901f5201e23585108ddb030c3e640b98dda1f22046c0050896358c05e80a1068e0dec05c84c70b1a02323fec49d0b79165e061844b0b2e40b4050837b098e11bc2a245f98a76149c29785f8861f09a418747fb84d23dc23fcce151cfe0fec20983ea8fef12dc15b8c5a840312d410047f188d61b2a3eec35b0b0b1bcc5ff83511b4a1612036c431085e01b403784ff187d1f6e82487dd19d51f5e1ad845884230d6c10847cd8092304a3e1cf6901121e5a3dec3d50cf11e5e0258fa709ae0b922eecf691f4e0f241c987bc88231d943cb876081e3104407885dc8f7312d435745cb88e2176223ac4750861059e13e81671a061fac3eb448984c21222214c0991bde19b21a0c3a91c12110429e846282071e341d48e151d3e0fec21484130b960d04081842c8f0f11941d487868f6f012419183908eab0adc3aa47b587aa3dba094c4b702511ece06384d30b2d1ec621f8e4e8f5f0e1c7bf479987aa36ba3c7c0070942323a3c6c3a91ac51e1e623834906aa10cc69f83508ee310f4796476f875214c422083488edb2cec2ac8b368eab12dc65345ff8a921d0c2338d4b1fa90d0e1a185fe882b119c20a473d9b6a17721ecc3ab07b2311239cc049064613641c642118422152222cc6690f26305c22c472d8aba291a394c1d91dce06f47194709816e361462847038dee401237fc557172d1bae2ad8b488b6b16d459f46cd84d2379c7eb8cfc8b6b09142da46c589ce2e2210bc217171d1b061118e328d6306f40c846938af2156c7ee468784922e3a339c2b70ce5) (q (ReplayFast.packedGroup 6 0x3e9c74f83ab148628fc50e8247058505863c983c908b6415a087c007087101e603c8b6a81cb1534556407995520704586807901ca3c0439a810f025605840e582bd148d058678082ef02571c7439383230256093c1ad8f1d0a9a1e04219816082570a8451e410f9e021cd408782ef03962e14173830e821f3c0439a810f079e04ac2a68b7f0a461c2c7d5412b88323c0439a82e70f7a12343878a3708b612bc7c882450dce10aa087cb7705ce0c42072c07903822c343b186bb070e1bd478087350e8a043c0bc812b039603945cf412b970e2e4c0928675159e00540954179961a043c2d88f010e3a1c9c19180e514760d6c78e8781086605e2191ca3905420c462a68b8c861f15345db42ef8c722e4a087cb8904b63c0439a87270732156c3d08b7880f30704780871d00f20bbc187810f04b50c3e71d8a3885df2e3c521869d054d01e65bd8b8900f2096e2a68ba283832c34780871d04b628f40e08f1d0b9e10cc1c98e09057b15347808727054218e45db41c1857a2dec0e0878d05ce1534042ca7b048a02143fa42e78c4a0d9215ecb7b070e1bd45d282470b7215345d4867b17460d047f642a78a9a2eca150c3d51e99096e12d8a3d172a3c04393854f0542153432442a187aa1e647a68b8285272edc148c54b1779096e12d82910a9a2e62148d00d0f0e19ec2a68f5c84b73c04393900d0f322e52127c54d148108c62a985fe843b0dc4603420194aa0d6c5ef41e98e4e07a47a68a4f07ee294a0f4cbdd07ee2f5a0e5c3cf1c49037e06f81548383112c62241b9864209b2095c2b7096e39bc11884890255067e2aa8a88828f14c4316841682770ea47d3408d8a9e0232081cf872059029e6a8835114820d6c5bf408d811a1534332867a811b02345c480510092153459a80a709a2100c404857b1d860e442348103174a2d94582875914dd040e26883910792100c20c8ba516f6040c58a875914fd040e78c8fba814f2dac028813b014d03d65798ad6814f03d459a805102e2040c2a68187014e004c3af869f16ca2c148328a6f02920cd2081c05101ea2cd40cf81710a9a040c5de8147048e1a5437b85b91629040e5d481b91842040c3b041b9848e355c2dc8abc833f2cd407a80510a9a01240098457097e131c39c907908de04041308ba902061be207acb6b00a203d409dcb350a9a2e9c09080c70d2a1bdc09d40f581ea2daa0c3c81916dd03d659a805101ea2e9a0b5cbbd028f15645da40f582e2153407a814702af2eec2ac8bb2828f1a5437b8bbb0c762c4a07ac54d0092115c25784bf098e1ce4223842d08b63f1c237861f01ea04865d481038ab22e8a07ac7210d9a316456e81c115ad029e0248c0b020502360468121014e153459a80f5178e1ffc5e440f580a2153406180f51715029e2a6808d02422cd405386dd17163df414841218b620144024854d024213442bd8e2907223a6c061814682431534085c0fd0cf502360468b8f00a201242a681210186042c2688e2907223a6c0a3c3df095214fc188410b80a2153459a8b7101fa042a090cb3516e21534028857b01fa01442bd810b8d2a1bdc122822f02e22eec15b8b1281eb2e447c68711159d02360468b8900a21344201857b009238a42a683911d36030c1ef84a9088e10ac037849d0c62171412d83270cce3672046c54d00a22cd40468121021603d45e280c7028d03d607a84330fba2f8c32683d081eb10bc21680f509f23f1a090c05102e203f40908b6b028f03f434a86f70276204458a413b818604ec31d8b0c82771c4456e41218092115c25f80f50866111c1918717071903d607a842c81fb0fb4406408d80a202345bb844b01fa10b42158349018e13dc26f853b0bbd03f6225841d01eb1ff42ef408d80a210640248171011a42645838b7d16ca2e145bf8b8303d2182c7c884af08ad02360b88049089612f42cb80a10b7a02342ef85f12105022e0558060811335cc11c406782ae3edc07a861a80a32e542a6805100ce0314060816b0112153c0458b0d01fa119c5d18201171103f656b8acf15b60f347fc873e811719d43c7828b01aa102a044c06700a20314060822701122c347d78675011615243a18733061e106c56740898182089c2a78675000e022416c8f530bfd02260038ba10112119c0008f5681132b6c56b85530111022e5bf82d90d922dda044c4650f761bcc2a4843317fe1d0c1a3842306aa0a82028c54d0a9e2e9c0b58067037204842a78b35011211f4028808a815f0de45bb408b828e2c340458b890faa3fe2045c4650a921d0c0e5405180921e742a784650092203c36d8785027609040c481c700a207bc27d823f01fa42a471982a70c1e179c22a8a0f141617344f540518482061c0d48189038e012404384650026153c63790450116098427d8233015e01442ea86470aea1c8c1d4819f0c9216047a1413b80261194043804918de08f41b781ef0116087402880fd0aea0e4c5d28df916f502260b580670372048459a8089027607163328b88827715243a1824e8113012409d80491e46090468b872f031207bc85481c70fd638cc0448611072106e6033854f02d606e47d781c5176a2e442a486c90e662b6c3ba8d15161907160b5806703723ebc0e242918dfa29ca127c4651a2a2c343bb8b39087e2e3a0e2c5490e861d8423281c5161a072e3bb8b88838b) (ReplayFast.packedGroup 6 0x28e220dcb770e1e2dfa20bcc4b15b62b6438189e087ef04bc1fb440b9cbe06421fbcdc90fbe357c76143f58ea62aa21f9c54b1eb90fb633a8ad084632dfc5bc8b7d04622b321ebcb8907a3155c5d043998c8a18721bec3bd03b23b9c3f78575210e070a1b7c53b0ba1081e02083b5040d0db66088ada86a33e9c1d0834d07d63da21a6c539099a19546b8424f85de155c127865f175d0c7e7f8855b0cbe2ed2177cb870cbe2e4216dcaa70cbe2ac2143c415057a197c6e3419b833a066c13081e5063d08ae5c68dcf154907fe37186f51f9102a600580a8833f0b6c14340f18a8603c20b3c0bf02cd03a62a080e8830b1f4c00e408d811a0072028c05100390576061822a81cf1b8c6b540bd9d3a1d145e540758aaa1932013c67509e1009622d82610cd21a243c88c63013202f41a58027004a0664083875100e902f613086690d12026421480770332056c80c802281431e3422580bd06f6028414785bd094e3bda039c26708d601ca037c46b1f35007659a8aa90a9a00741a8806f01ce05c40ae8815030a116c37d837c830b09f46ba8ceb026a2d7a0aec15d15ae05741a8801d00de039c0b88aef033e116c67584af0f8e2b3a037c54f003a0d440ae8c6500de06120cfcd270c7d06165d1818516be116c177418581921c3c567406f803a0d44632815d030a116c5af8ad702ba00741a88c65030a116c5af806f1eda2b720c2c01d06a205745d1806f019218fc38f87251856202c13e85d30e5d01be06484d102ee391c0c2806f07a22b4a0aec54f174e0d44235819f06da0f3c3b987230d4e0574235850b0df505760ff846b01ba007406480e718de168c586907f02ba3dc44b0895d04c217347908fc512bd067e0cf836f06a200741cc846b069a1b2c5d1434d88d61ef45db419f833e0d341b7c46b05dd0d36235801d06a20d34235836f07ae1fc45bf43d78f7a2f821b7c46b07ae0dbc3658baa86df2fd4000836e87af1e341d48349205e104c220434d830a0d320cfc19f100e2e320cfc55f08d603741a8801d07ae067c02584d320921f9c1c581630a222dfa0cfc01d06a2067c1ec8f5f1ed5067e235819f0f5e1444595419f88d60fb40cf867a87db0b0c2308ac687af03242688177084e391c0c287db0fce126429c853d09810f4627f8f230b7e30fa1ccc0c901ba13440bb8e470fb610cc7d2851e86fb2e4c3658b8c86a30d445ca436f8e4e0e721a8c54d06a10d961ad8a4486a3153c5548ba3174e11943de434f866a19ea1a6c7bd16fd0cd65bf855917090c8e25c866a86231c54588430f9fe62b3a184c50317210be656e855515a90bbe3e482e78f7a2e3216bcff9159d0af65d7855317690ad63968a38856330dc2098416854f0f5c2c6401d803a2cd2146c24906110916539855b14f508be5be85551709082e53c8555150106c63298aac803b00745b5410f821e1e4a00ec01d070e006437a86db032e09147b387f518a208bc105828d05f20b5c0d8424f8dfe2e1a123c58916ed080622484d10d0614a423141e9800213f20e5c001180e1d142b641c18a9613f45b941479fea2d9a081c0010e8a1c9c62383a906aa040c1a4412b964a19ea081c433084212bc6fe838880f314c462386bf0752105c0a387a720e900b60258c8e80432dd42aa8b6c803b2dac554801d00f200b4081802081730f3c05c4103820604ac06383cf0f9210dc22d8431095e1f142ae820082570004081836d02562dea081c3cf018e040a010c01d005a01e40e0802107aa05c418840218a9a065c01081711719008606385590d961d843af854908b61a846108c2b0e4a10b41a78433048a39dc7b38189045a036417c82b104160a3401081b08383072c0e083d5061d07060e081cb1726031c269842f170a3dcc52341cb88062e220e0c0c70f6640b4225845b1b722e4c365831081cb135c7b4854d0a9e11a2016c02d172a0b7c3368bff08da15342a78bb4805b00b4072854d1fba19ea072c0790cf6012c072417b977a15545d7416b975215545d040e581ca15347f140e580020fdc80640858a9e05aa016c01d00f200b45c48079009615245ca879d201900b60168b88809b152c5c8402d80023da41e484d700963a6c08e854f0a9a07a423483eb040614bc0428797009a3d1a00ec02d00f20394123811d00390396016807901ca031c38782a6805b00b41888079005a05ec1c3867b03821a4a0bdc02d171d03960bd802d154a0b7c07241c18bf6091c08e81c082f705ec0168079048e04745c4801d870e1fd477f8c510dea082c1468c2705f20b5c33d855d003907063fa8eff18a21bd4105828d184e0b5c17c801c82f700b42a78b9b171e1c1c5dc402d80f205c4016417986b61d3c6f083c907263712016c079009600b40bd8b7b02f2065c5ca835b048e0fd421d8cb90c96397438e871908ba1bdc3ab8c2707e635220bdc079005a012c5218411170105e651b8a3b0002278204fcaab0c422aca016c07902e22aa45ca8079009605e401681cb17422e9403c8179005a065c12d8ba90c42155412383d50a1214447ea8c291bce16cc2438465056a05ea016c04b09ae3e9c74f83a7075607045578aab14b2027c12386c7005a0abc30d41c18096135c74f8ba11f4e0e4c1d58fa114ed05e60bc81c11475072e2a687f88383012c33d8a470aaa000439387450eb628fa0bcc04b09ae))) (q (q (ReplayFast.packedGroup 6 0xa4201fc1cd1739007e00f801b055e3a8401f8ca6815f30445698fc3070e1b8c37a8d83027e02bc1c386e30dea360c15c824500f63864219839a80f72e442ad8bb480eb29c45bc8b070eaa2e12027c0210cf601ec0278c11009612340918f410c9e3e5a027c02100f619ec06381710246012c03a8fa71ed2135c20283c70a721414027826d070e07fc0bf404f8246012c6de804f029605fa03ac22f00ea13b20a5c23118961052063c02100f6048c025819f0806031c2698de11bc6052c1d682e5064a05640dc419f8246012c74e838703fe2b341e98ad083330cd433a8fe282ff0fb4566407b8cf601ec7d7854b0c9e2e448238bae80f705fc33d80211822193c03d811d823a152c56d83ef0611047640a83ef05ad01ee08e864f182201ec567819f15b501ee08e81eb1d3a1d14327800d017e01ec16d8b9106121c2421b87c9063e09841aa845b041a0d142418481020101ee3c88c63070e1b8c0cf8aa50e1209842a5822b171a06643de83d50a5a01ea0cfce9d0efa1d142af82dd0a96091440a8ff109461c245d98249179610fc2db8263033e3dda0f5c11d1d5e1eb4608864f08023e520bfc67b070e1b8c37a81ff1b0605fc09f40af86b202ba0bfcad3174e4174362413f9712043e5bd86ad172901e603c86bf0752311c1aa82a7180e321c0bf407d8482065410d8192807f19540f54021804228f2016cd7d0321009603e908d03d900865b5813f0042043c5bd802d007e07b40ae820100d604ac00083870e8a1b8c37a858306da2e745588d2f004a3562100c1ed0a960d445d2867b082a0a3459241ed868201f4100817682bb0ea435f8c47069209fc229403f821e04fc0108b7b007e00b2095ca750cbe29fa035cbb90cbe2e6a01fc8090942304433483870d3e1b8c2c1803f17722b6c53f8b9d04921eb421f8c31162900fe334869f0a962e8433d87ff082a00fc03587a5176501ae2a5812b00d63da43d68a90805b057460883870dc61bd42c18691005a29cc5678b91154a152c01282e6805b07b456d8a7f005a2ac20f6c54b05be07b216ec3cd06ae1b0a0f6cad7155a00b453d415d821e04fc5bd83870dc6160c0f68291070e1b8c2c186f50cd21a7c60882491a5e098416e8b0914e62b3c5c88c3102ba10fc5c342dd870e1bd4697826104921b8c2c186690d3e00043a28c1105ba0b7c1a7415d8022057216ecadb162a29fc16e8c31173a10cc275434f8a962b5c588801105ba05745cc429180021cd43938b8f1772152c1ba8bb283db0e1c371858318221eb4567836d0a9614d2016c0250f91008609f810f005a2d940f681c1004107b625d867a83bf15540f687b081e30f8472c8ec901e21cf2016c13f000219a41c387270d3e1bd414881df069e30440168bbb15ba2a045db8d2f04920fe42068ab287f31bb43d68b9f1ef62c5a016cc11070e1bd41fc8f7f09520e1c37a8d2f049216e42638c47005a0d5454a8b1107aa3ae2263c0010e4e2eac5558a79081a2b52254c049091a2b5412487cd0b723e621fcc0010e4e2b645d98a7d07f22abc601840d804a18fa1fccad90f9a1eb47c9875516250d3e087834e86af0e4c60241df83be0a461c386e3027e043c1fc83570b060a441c386e30b063dfc2a58bae86af07041ab43f9870e1b8c2c18291070e1b8c2c1867b0aba01321e2c4b317950d5e5c0824909de0d620e0c3a90d7e311c1a4860306d504fe25483f906ae0f1409f8b69000219ec0e08dc6878b0d5c1fc8021804219ea1abc3f90c9e0d5c5d3413f889642346b1834700fa10341e2853f06d5038630e80e1027d13065de8755162912de07e854b02f512a60878b7a894f2df48238b76885708bc33d43f98856129c1fc862d0a462da40f48b730a9619f41588b6f07261b0c5b343f9894e0fe43c6844b211a358c1a380c707720ecc1b5853b0936137c2d343f9894e10ac5ba8b6903d22dcc2a58b6f09ca0fe45b344a78856043c5b2442b821e10ac5bd8a770a46006c21981970002193c3a2820d0cfa15441d98ea1003e19541578741095e133c2108ca71615083600d844d089e148c219862d0a9608345ce865903d61082251c523003610cc2a5867d07663a8400f8655055e1d0425784cf0842329c58f448d8752394a215c10f16f6000432786950856122640a854b06110136026881488571e341fcc3a9188e1afc1a4836b089e14f4203863687371a645c4416195a6312c5ca410f947a10ac244810f14de0584539848d0b9e0dc47a5410f8856122433d810f06b600047a585cf0e3a0dc41cd833b171610cc22183f8821f0d6c087841082c30d6c0b08f4a859f0b3c736442b88561b1433d448d8d2a1f7433f86f701863f2452f442b8912123451a867b0b22152c5228171145a0e1c84e842a891b1224246874c893b19d45ca448d800e1042244cb95090f0fdc3b84485895e0e4c1c4447d86b61dc2236cb9f16d218ac585407598962b5456e8a5f087a01d2234c0b91551118e19682e31ee911765bb832181722a8a0a5c04b09a6184c190814a888306442b48cf1006d10e656780b9151910c62958b76885f0be47f9807f159d10ae37a8c2e88532b747318abc825f08bc097833488472eec2aa8bac87ef0d6c51e41ab971e06ac53e421b843607847d185930bae121203fc3f70e1a41946e4807f0fbd107632d83988837106c3ee8a410e1e) (ReplayFast.packedGroup 6 0x76403f86d30042152c020807d023a0cc42658681076e02ac24a83e5015d00ae01283690056048c2698769005f03240598b7a80570da40cb80250da6005c75e8021039e010408e84d3098601f41c983c104c202b463e814d00ca0cc40f281f116f62fe437187250e36029a012c0250c52093412880c9204211141b4802b181a1af402a8c65070a01840178079058e186a030c0c904f23994239806a805f00941ec802b0d7a18a4128824d00aa0324606902100ea1da4017806108721bcc352859b155101865c88bbd175e0c8c558402b804a18a4128812d049a0324810844507b20eec0cb837d0056018c09f85130662073c1da80b500d100be54a80b9161100ae06480250c5209048108433147a0aec5694025819200940178c0d09e200ac064807f084e3f0c2178f071eca17f40bd402f804a01fc064842702aa10aa012c02506d20184140806f1dce39c40ec81bf04a20154096813f005d01be01280c9181a01bc0648ba107962e22037cb77048e0c82030c0c9004a30346328369032e01847738e71035206f40df8251066201bc09582c70aa2196c69e819a80df39c41288ee7037e06f419883690a963a042f480e90e5101860648025181a0da40418123095e01bc5c483d701921bbc030834b08b101be5c18b77048e2b340378aa28107009409b80638ed219ea030c7c902bd009606480831b120da40668ee703b20f0c0318025027e31941988223044215d403083bf076e000c8268d6508de047a031c0cd1dce0f0c0d4808303b2018c0648d8906d2048c3368bfb033a098411f82c701da0cc41118572814f0cf419c84331e120d6c0538a38827f032413c82c7047d03360aa84a68107018c1b485e9025611cc237813f1dce39c40ec8f350786094408d812d019a01a43a58082827f018c1b4812b004a0324045c769011602ce1fb858481171da422e40638192065c75e828100c6362474081cf0662022c09f8d7504c202cc773854b0352088c0a585e1033a15d477e86e30726095a0aac3f708b1052e5bb8295160e2b343f48aa2827f03240318d891d7a3a0419881cf06d202cc7738223044205542b983bf01da4132059c0c90a963ebc20d40638192152c40a841a8057011475e802b1aea35b413d8251039e0724198402b9d7a0f6402280c9084e00ac03181cf1c960b42031c04501920c9409f812d06c60e94031402b9d7a0f6402280c920ca109c059802b06c604fc0e782d104a2063209fc0c904f6167479b845681630b4419582d104a2118a04bc36919ae03246068097209a3af401081cf016235b4128805481630afc1128331016231f2010c0c904f60082017c0c9181a31942f4812b08e611bc13c802f1e6a01a209bcebd01923624740805481d303a474b412d9d6e097a095c12304a617a2091d0491e621f6a08ec0cd193a0534055833080fb032411f84f3044a090a020c041182a03246048369209241347988e050a021f6c24980cc80cb053c020806500fa0f048248405015f04b4048408b8082073c045833080fb3cbc03e8c7d052e327203ec0c90bd2410461f8e0500d101e61dd84c91aca1634367405f8da6122c00b858f08e6176201cc6d3058a00e400b405b8c52093412880c9204211141dd804100b60cc40e780ab0322018424582150b1e176469a85270121016e747862904a203248108445065235f40c8805b2082081c2c785af00be154413d84710b39017e0fa83e30cba166202dc2d5008203248108445026e0b1403c805b00be0bcc2c78ef9012101e616a80c9058a132c654407584f61674238806b8a3a0ed429b40558662073c358404f8c423ccc313403984f235d2012c04118290086162823e803f008400f80751f8600e4012876f01fa152c327817a80733f0c0108075003e013c05780790072188c0954039809e007c7e1802100ea02bc03c864f02461e4434787630d420e1c37a8e9d0e8a304403e8287175e2e7401c87a500d500e60a4805508661134227842101ae0bdc257810707120e4476483a1067e00e202ac14906920d1c818839306aa322c6958c0f00aa1584493407d8a963d0403e834d023a10cc6188249175a154c5d9407d827e10cc03e8c30827f0d241a384c5041e04741c984770caa303c30a85e3038e16ec0ca412396461cda057c0af09da03f4105865f0a96130208ec349068e0d842bf40af8752311c1a48355015e10cc0e58b0a815f1d8c35d8e9d0e8a0ea4623834906aa10cc75c83c9071212bc2108a7520122e7a03ac01f009e3f0c03a80af09a230441c386e30dea360c5698475174d02be60883870dc61bd46c18ba70a9602bc188407580423a741c387630e8a1b8c37a86a11b0601d408e8a71160e2de45c1854b1ea60a2c2108c31095e090412481950fda2e0472f86570e8104763b186a1161a2e9c2a580c705160fca063cb9514ee2e8c33a8c311b7a09046fd83f480eb0e1c37186f51b063a743a28075018e12dc58682410302157c08e8b9d09823efa08ec11d175210f4731411d8a963f8a063c7630d423ddc2368289087a10846188605162d02be5d48ad314ee0adc1ee8474803f013c0108c11015e3f0c327801f023a3ebc2a58b910aae2eba00fc01f007f3ebc2a5824e803f1d8c350864f0a62122401f8a7316120bbc5c3801f05221a1c7bd403f9d3a1d1416e8737007e37b4219801b087e)) (q (ReplayFast.packedGroup 6 0x8fc30b8c87062601ac26d86010a420d24248859880d7321c2988eaf099e0f9c2c685990ad60d1202ac24d1cd208ea016c017044e17245ca802d018219b4148800117fe10fc3a2816f0842054c25a8ace805b00cc01580ad206e093472f8d890662421c2b9861f0482005c5ca85c9070e0a443bd83048057065c00b8033009e00b402a802b00d61542044c76b170501ae12a80a700d6046202ac02d0066013c00b81970a96015481c8007018205fc73d81a9172a19d428c8b8280d7095473e82730bde1f842e1862f0932183c2f1402b84aa080c0ca819300563e8c10d808880ab152c12a8203032a064c05981bf013d00b60fd854b005a00cc0278087002e065c2f380b500b6025c12082510116015403580b0816b2e542438b7a805b00b42a581e9174d02ce0ca819302320cac6cc40b1961635bc53a40af8fa208fa056c2c704f608fa055c67517061cdc17d8ada814f095404a900100b639ec0ca8fa31c7a39d42e18e230bda176c27a8450812f016c0ca8193012e027e6cc8593064a36cc11c4097839e07540454095858e09ec11c4091858e09e43bc407994fe2c5403c8bb881170b1c20e4079896a38e2027c2c9171101066d68104806701e412a8041002e089c02790391cf6171c0ca80070352071c01986a300fa0e1c3c886e30d1e1ae40ce82611c460abc04586751ef229d46538f05181d022e5388b79170a04a4583403380f240e400b849d002e2e545bd804f00f239ec0de81a92072030412a81950b8e010401981e11f46164c7068e7504c210cc0ce86e30e4a1d0c0b7842880fb1e3c81c404f80f2065c027407980f2010403f807c80f301e4020801700de01f403185e701163f0c19a87631d3a1a84741804b018e0c42045c67b066a11f42c840839b7a19d423382d880fb01bc0854079802e01bc1ae4075808a01d433d84231e060be203ac045025e17fc566406f805a152c035cba5081e2e9a034c40f170501968408ecd0ec9018e1d482b1069233cc0e9406181e23b2472c809509ee0aa4137405f868a05041a44033988a398470f803319b901065c4805f0082018433a903880c3010402f8017044e2e7c0308ff720722e5c1698f7880c3005c020805f14ea0e5c03084331cea34ac5cf8255044e40e42e381951ef2138470981490972246a030c49700bd010602f8061002e01042f3869a80c3005c3dc405f80822e14218806116ee005c5bc822700be031416c87d5160d017e12a801716f212cc11e82af1d3a1d143cd805f1c99018600b8b790bce2be45bb405f88663ef4304405b849a1fb2027c2550b8e04641938e690162388a020c0411d1e018a020c227002e010481c903b0b8e39ec0d4804f03d2122433d404f800e3f8453a8b9f170e2c2c7c281490ec638dc25c8ead0a661aec0f28aa707921e0c09340418082005c5c38b8f081e2e447e1854b1029010602082170cf50106016840f05ba1d8c61c83c5052500b600b8b94805706542c98192804b15941758801177e0d2200bc0250082017c00b802181920b2c6dc84d51b3e050c4008068802f010406480652042112400b84d30096058c675834519ca0e2a00bc0650c520934020805f004a032481088010892005c01085310bb201e403e806a8043019402080170042017c01280c9204220043148eab00ea0182010c629049a032481084490042397c0e983b30b9617da00bc0650c52090402080c9204210cc1b48197002e00ac2a8862904820324810843306d204341a9806f009d00ae0158b8e802f1da4032862904820324810843306d2010400b8de3005a2e3c3558aae805b1da43b087570b6e027c05c802b9726016c5c5401780ca152c0208025032e03248108445089218a402f802d0056151419480170b52198c3d682fd0b3210146408344809f013c56c82bb1485013e041804f0b0d020e52382bb15b901f6162803880eb18a412680c92042112403c85d90766074c03a8e5e80f31eb4314824d019240842228449084a11cc2f58545058a0ecc72f81d280eb0b5413c80fe802f11fc00b402d8a7a339c6e5401786522d5467585d90fe604d409c802d002d01be02f8629049a008419880c9204211243e7835f0b961632035c0c9019e050c034c0470bd50196020817500c901865d38a3d00c22b4a032c02500ca0da4064821703562e02016c3db005901960208175004a2dec3628a7717120e5c258406184d6186202fc2511d61010658680410c5209040649021086635bc0128a7680b718842aa851480832c341b48ba516f6009453b87630d4213a47d940398662397c35840318ec61e4c350845b005f052477e8ceb086612bc06d86a9194d00b60f88031012100ae0f0802c804b03240cb8025008600ac81083bb0c521114128824d005e015416a82c5028a132c2c686cf0a8900be314824d04a203248108445077600bc01c8331039e0644110805e805f0df421a805a80570da4012802f019200ac6068cd7012e048c26980411dce39c40d481bf04a201541628d7504c21b1462a40418ed211a45c4402f859636e426a8d9f1e5e3cc42be402b804a1b4c1b480c9032e00ac3d6802f09a6022c7738e7103b206a46be8e35102a02cc14a8670805f010c0648ceb209a03dc0a7813c805700940cb86d3002e00ac0208ee7035201fc017842f056a10c40498308808339c41288ee70786) (ReplayFast.packedGroup 6 0x2ff40424081836e007c6eb800f016e069c098812080db06dc699801f0a9e375c007807f00da02dc0d381f3063204c40f18199055a044408284790a72147c228856f0b8101b6007806b1b7a066407280ca80d73ce40f181171a0100de0db8dd70326153c3ec807f00d601b40db800f04ba0614152829b037636f46ee8037050a1f8c040849b1ed20c1a036c40309a209740368185053606ec0b28e1d0ade186a035c1b7032609042a787d9001e01fc0c3806b02e2054412e8185054a0a6c0dd86ed1bba00dc14280f506aa020424d8303094a204c5948149150d01ae0db81930fb201fc0cc8ccd030a097202cc0b9168e179402c806b00e2164405a8e7b032609dc031863d047e35d40cc406b80b22d1c0db854d0b21016605c8b470a9e17942a6806b017a06cc0628115019a31c4637805904aa03243c78e330be6414422a83670c6612b4303809a819b06cc72f84ab018f18d471940c58122345c79182e1095502f65a385e5017a024420540bd968e02e4035854d0bca02f4205409b9482026c51340bd81722d1c637800501921e3c82581f3148205fc04dca3b0f6a2882035c5e500fe003c0db8dd7016a01ac8258c6f01363ce4003856f0fc60e3205ccb471712156c12d40b79cd20a0c72f40b58bca397c6eb40b382620972058c4330876006c5a540ad886610ec01f40ab8106139a053c419013f152c5d3807503d22e5204bc4530616321c1c440958a9a2d0a03acb7b172a0ae433d807108ca020c03a8ba91d0a2c32041c00d00f300f459a40758d8a012c80d40718a9a2d1a037c54d1681019e1c7880307190196619838e809f11ac5ff877f20262ff201fc01b16c500e61d58045068500ce0248739097e0aca015c26b070e039c0754027801a2cd200bcc2508c202da006c01716d600343278ba6801b00342a58039005601fc7ae803f001a00ac00b8b6b00722e540198b7b004e058201fc00d0056005c5b584190dbe2b4c7dd84f0807300342a5802b008a01fc25e8a3d1eba08445bd4033805612f4006401f803e00e2006cb890066043c019800d00560194027806716f62e8401f8ba2809f00340158065009e18b400d81d90a3615cc223858b1aca1d02033c62d1dce0764360857280cb117c5d4403f872a1b0a01cce5f04b200e200fc1bf1af5003601f801700ce007c03f8075097a003403c85e700de2eb45c08b9b1766154c032406f80de01c420a8d1d0cea1dc47a084f106b60fc2037c2491ea601bc5bc4079801a00fc00b8067003e01fc03a84bd008a10647868e2901860e4c5d280790886420419e8f410e3607fa03ccf530dbe3e42006c03f002e019c00f8075097a01e40418b81173619d4625877120ca2b641ad800d1485020e0338075010600fc00b801f00f2025401f8079008a152c5ca867509e2105a04ac017003e01142a5809520360d943b8409594762e743ca82670b41020e01f801700ce007c03a84bd00f2179c5bc854b04522e0a03cc04500f101d600b803f00ce007c03f84bd0106179c04a8075084601945cd407580ce00fc00b801f00fe12f4041809500e213b43b880750cea0d6c2788a3f03be291a04acb8517022df40ef8b7881072e940338083007e005c00f807f02d601c2041c03f002e007c25e8b81025e1d740b8909880f30ebc2688595072101c61248070807f00fc5c4407188861d7c7da81f90c821a7c03880d8807f00fc0158017009e39c477381d90546097417082ed0cf6156c2bb8573072601e404182170e562eca041c4431f7101e61bc872b086101be3ae87cb0ec20abc25787570f1100fe5c48033806600ac01f83d11f8500fe77381d9077a037c7034033832e00ac019806700de00fc7e1406f80ce065c01580330e260f5c36f8ad280cf005c5b5403383b21c141be402d865e366c08c402b802e007c5b54017802e00cc015802d00b7095402d807d1fb2001c81c405b84aa18b42e18c6b040a0b1c0c982ab0f7d00b6015807900fe00cc03c8087005a00ac00b822700de025c02d806b012a179c0338acd17022c1c5388b7f0ec605243508c3901ae356404180e318062a8a04ac0330056025c035805b00f2021c01680170bce29d45858ad11ade09040ca81931cbe06a404a829f1739025e016803300f2027c00b85e7012e19d4015817d07260ff4257805501a60e2472f84dd1dd2064204fc097002e28ec5cd8e9d0e3a38ea04bc02d005600cc03c8087002e089c04b85e7146e2e045838a71017a1d8c0a48d6f095e1a8406b824102120b6456680d30476017c1308e5f203a02da04bc02d002e2de2033c6751b1200e403380d280bf030402f408b9e92151a03cc02d002e179c5bd8b890d362e52035c05b018202446c4803880cf12bc1fe405f849a0dda016c0330056005c01683a90f1e017c02a8c870c66034c72f81a2805b065c0168551005601e4019801700d6031435b806701160b1c32d861d0c2e321c26d805f0a4215bc2b581910b3206a40f28e3680f300b404b8079030607a416e8bb4812f01e400b81ad170d01e60cb802b06fa00b400b8579172a025c0c180790482064c08c829d00aa138c0f480aa80f307a403c4097806600ac0628cab059601541308001016e1d140d4819103a2397c1bf865b095e185c210856f1a81022e02d80391cbe0b04128863505e901ae02d8d8900720b1c32d80d3047a)))) (q (q (ReplayFast.packedGroup 6 0x10cc0144037804a374c0d183410f5100be0058003004a190c5a2802f16820ea435f83491ba6025a017c00b005e2d2c21d83fd090a05f2017c1e70049003e5a0843b005100163c58025091a00ea001c00b004a00140038003068205dc32184330792003c014c0091e1e2d02007c003000a001c723845b009215345d187bd1551000e0028049004a003c00e802d0a9a000c5d18b950092153c0148aa316ca2e0c78087270f3100a60248aa9001219b45ff82a080070094024801d0a9e001c0018021001200641d48c470d7e0d241b583550a7a3f040b981071d56064c0d480290011003e0058025001e0ea4623834906aa10cc0e58b44801f002c5a2800b000a012404f8a9f0cd219b460b8bff1682009400482a106b602b419d400580160094004878b000a074410f8051165e2d1401b800b004a0ea4801800f169500163c5800500161e2c012807f00a20bfc0174005804a12340028c2d007501060fe8685064e0c64020403b80160094017cb45168202c401d402d8122017c72f4005804a00b42468005005e153c05b804701ba01145c080691f21011e2468d331fb2397c0c58131034d00be012848d001602ec5a2402d838e002c01281dd05d20bc4171802d01861e3c06080511fb22d4430d84af005e1b6c59a85b5031100be3a18421168900b6786805100162d1a010c021166a00bc01682270042011c041804d011a014a026c047010601c2023c02f005a002440a854d007202ac04e804c805f00840168047044e02340178120808f05c404f402f804a002c09d802e805b0164010804700ae061c0ba8fe30eda012c012802d066a0ea473f800f0d2e055a016c021008e015c02c80090032061c0168fe502ea11f47f14059808e2dac0ba809e80af002c201808700a22cfa023c021004a011c40a8147188232ac481827103b5014e3758b42808f008459a86c5007a01c2016c167003900860168015004232fa022c4110011010e2a6833480771eac004403788222d02017c0090bba2d02016c00d168d0086006804b006e008459f80090072000c0178025017e006408c824118a23ddc13082af005a006c74c8ea9026603ea016c119005a09740e185688043003402580370072010c05f8d890042027c4818550806f00dc0d280370366000c0178025017e00ec07d81691cbe12ac0ca82ed0aee15cc2a68e30807700dc021804b000600bc01280bf0012006408d8481093e04140b48566806f012c001802f004a15a40c98191016e397c2a681a7061a205468b80b2805f00dc0da802e806f00dc05f80431cd2000c3f781c7008e012c0068a9f168629ac00480990cda015c3458393072e0dc45a08077068a056c1aa8298806f003401b81b5168d00de195832f064e009400680bf1dce00dc246803b002a09d42f281a70a9a07f43e182ce80772d0400481790ece2d1201bc00d005e00dc01cc48f168500de004800d004a3b9c017832f003200dc01c803b02b62a7c5a1800914d60f3c03b403b804a3b9c017800d065600ec5df8801003636e41a48b51168a2d4c34d8b58807702fc0128ee70656183416582af1bea064c120809f1eee051a01cc3e90f8234da01bc32f064e1eb40fb402f865e0c9c00a8275034e15343d681fc80572f5404e8bf2804b05ac1eb800b00e23d72009c35b043a173a007ce9f07520292005c00d0075002600480830d8a002c2a58120801700240cb855102d628f400780090016004c5b58ad3174e2ea40398aa907623b2453b84af09a60c74586401381860c045868b6b174e19cc5d4400b801e00240ba800b15a614340068b35019205d45868a7700621d8c2fa83550d4206a4017845b08e611bc33c84d907920e242cf84af01e6014a005c013174e0124005802a80272c345d385fd1551003e007833300ea0482007c00f0026027c40a4013801e004c04f83348027027c07e81031fc5003e007881501fa16443b78334801f1b140078555002628fc51b801f8f1a0702009cb7b0aaa1dbc5d0400f8012003459d8a47170a1dbc0508423049600e410582c3176100265a3801f0012153407e4009968e15345a38013003a007c05c83f1001e06dc0128dc7006e00242a787d91bae064c15e8045034e324410984bd03fa3d4c18d830d0cea18742688414808b09040048261053608b437a879d082a38a4061805d1e7100de00e8025008a371c00e81b7001e375c0c980a304821b840d34025836e17942a78e7b004a001c6378d89015e064c119863c804b06dc73d800f00121f640c98235046e069c0d083988027007c05c8b470092004c2a683f1004a11ec02881b70bca333466085690322064c11a80a91922069a012cb470a9e2d1c05c854d003e0af401b84151b8e02340358f53097a009402c84d71ed21eb407083c9062e3d02035c0b9168e19d46664059803e02e45a3854d006e01647a0808d0026012425e8e531dbe0e9c1b7854507e206dc088844080b315345928415024a371a01bc54d009213441c886ed0a9e0f247a08c1b0579007e05c8b47003e014400e803708f6023201bcb4700671534090401f968e15345a380b900b228f403f800f036e1f646eb8193003e1dbc1d484a105620d240f185bf1dd5007e0db81930482375c007807f006e007c699806d010201ac0f9904504c20c546c683c907be00cc223801b030e03d411686f117fe) (q (ReplayFast.packedGroup 5 0x1534008c00b004a00341dc83b3000a003c008809f0ab6009400683b907660014007802116ba2c0c1ff8433087e00fa008c025001a0ee41d98005001e000c5ab81e916b6152c029400f81860dca006c3490006003440a800d0016000c2a68038801b003404f800d0016003c0018b43170e153c0f48b90801f003421980210d660ffc7f8400d801e156c00680250a46002c219802100222c3459a800300a62ecc00e8ed10e2629ea008c55b000600840128035068a1acc1228bb306aa00c46b78249028d003e0018b88801b111401285170a26002c21985a50ae215d40e3800d004a153429186d1169500362a680211602187c2a68b2f004a148c0ec802d14d62d2c59f82490b55002e0068079000b1b14001c02500120064001800507520d2435f834506d600941d485410a7a104c203841f0f1a18da002c0050a9a000c0904005800a001c004800b001a2d041ad86b50f2610cc21e845b085a2d12005cb47166a2dec00480d10cd10016001802500120064002800b00220ec4376806080170094647804516f5001600280030042009402283350752385403384090a820dec1fd844b00c900160018009000a0cd41ad85630006002400580c3000a0cd41c6838f0a1e0f241478f0f08de368a005c003000a06643e64005804a1bb42504003804a000c002800f00160ea41a0857500a2104c843854d0b59003e0028003004200942a78dd3011e15347fd8e3106520cb41118219207e0b32005c0050a9a002c01b8005001e10640288003004a1fbc0ca8d9b018e0972005c025000a003c20c80510006002c06080228017002c1c1802507460e04002800f083201442a7807f002a000c004801908aa00a42fc84d90012006400a85f907d600ec0b68367005e09d407c80ef0be612b2017c025005e06d4066403b804a005400480190226010424f803b01f501060898025002a002400c810500770a0c01d818f1d220e7c198403b9cce0822017c015004a00840048019031e069c7198041100a18d40f98d9c805300540108009003209f468b85e5018a3c8c81f90a903de0fac342853b19d9003e007802907061e2c01740238fde06540c881b31d22008a017c383005e002201bc025000a190c0288003018a0642017c41116f100a6012800f0c860e4c004801901162de2011c5730c6a0972007c005002a000c012800b0c8637241c6838900a229d40038049099a1fbc0c8854f0aea15dc0d481b30c6a16b41988543050611e40808107154e002404c8e8b0045002e0028003004a002c02886ed0039002e0c8857503663a42002c003001600940028007005e0f241c18dd3169600dc0078b4502ee) (ReplayFast.packedGroup 4 0x152c004807f00021c9c00d802186aa0d6c6238b408037002c779803114d9005600a8b88802f064c0ca81d7095500560088015004a005c246854f0012000c2088acd16ca2e0c3368269009e0cda00bc01b0a9e000c2a680170f261f942328ada802f0124001866d180e1e4c5ff83c908b6415c5cc8aa715a20e745ce4015802200542a6801680370094004835506b6311c5bd401780060c4407a81870cda1a9400b804903621fec0424017804a00242468411066900565c48025009612340088015009600242088042802b012c001800908063da41e4854f082200545728c1b17b1005600180d50cf1004e0058b008023002c5a3400f801600941a0816f168900365a0800b804e00f4090809f001a002c00481af002d003600481af007a000c36b8f6704ca1b646108add061e18ec0b88abc801700f40c38009007a152c0058bc50aba00aa005c0250016002401e8019003d002e01e8187001206bc001854b0dd2002c56f86e51785002e00481af0016024c5b9400b80062b2a002c43300362d42001c00d000a000c0058094800b00140098008800b001400680030862020c037400d80060712002c0110a9a000c00a8005004a00442a7800d07720ecc007807b03d22e1a00ac005004a00442a7800d07720ecc0078003002a01ec0f48ff0802b))) (q (q (ReplayFast.packedGroup 3 0x1a34566401b8016000c5644007804a002400c815c800b005c00a8b890026021c0118025013e01fc002854f000e31bc00d4007800e19d40444005801204240058025000a2c0453586770ec5006e2f280cd0815005e00a8b890026021c0118025001201fc005801b168a29d458581491f520904638801680470054009802517120d0406484d102ee391c069903900aa3cbc798849920e2397c26c85768027002c001801301ea1534564401b80062b42009cb89002a009400480130832006c013807d0045009e004802500c6008e7a783348037153400984190016027c7f24013806600545c4800b168a05d400980251fca) (ReplayFast.packedGroup 2 0xc0048b8900021534005802500421f92001c0010a9a006a000c12100062e2400a800100a211ec00e40019712006c0028763000230e4393800e800b002c00a8009168200143eb8b44800b002c5a0801b0012002c01280b11291000e0128b89002a000c00480130046016c00b8007000a194400d854f15b6)) (q (ReplayFast.packedGroup 1 0x2e2400a8003019205dc723843308b632ec5c48003004a0d04000854d0019000e5c480010a9a00540058025001200640018b4501921d3400f8b408007) (ReplayFast.packedGroup 0 0x33d80110a9a199400080a7000215340058b450012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24099 : (runProg 6 (evenMask 217) (s24099,get4 s24099 0) p24099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h35 h50 h51 h52 h57 h66 h74 h85 h115 h116
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u99 := (R u35 Z1765 35)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u16 := (R (R (R (R Z6469 u21 21) u52 52) u85 85) u116 116)
  have u80 := (R (R (R (R Z6470 u21 21) u52 52) u85 85) u116 116)
  have u64 := (R (R (R (R Z6471 u21 21) u52 52) u85 85) u116 116)
  have u128 := (R (R (R (R Z6472 u21 21) u52 52) u85 85) u116 116)
  have u10 := (R (R (R (R (R Z7232 u21 21) u52 52) u74 74) u85 85) u116 116)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s24099 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z4713,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,⟨Z1201,Z5822,Z1201,Z1201⟩,(R u48 Z2048 48),Z3120⟩,⟨⟨Z334,Z4946,Z334,Z334⟩,⟨Z1402,(R (R Z6981 u21 21) u85 85),Z1402,Z1402⟩,(R Z2241 u99 99),Z3333⟩,⟨⟨Z562,Z5116,Z562,Z562⟩,⟨(R u32 Z1578 32),(R (R Z7411 u21 21) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2387 112),Z3593⟩,⟨⟨Z883,Z5366,Z883,Z883⟩,⟨Z1899,(R (R Z7649 u21 21) u85 85),Z1899,Z1899⟩,Z2801,Z3854⟩⟩,⟨⟨⟨Z161,Z4758,Z161,Z161⟩,⟨(R u96 Z1244 96),(R (R Z6736 u21 21) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3163⟩,⟨⟨(R Z375 u16 16),Z4998,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u96 Z1446 96),(R (R Z7107 u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2279 112),Z3417⟩,⟨⟨Z622,Z5170,Z622,Z622⟩,⟨(R u32 Z1636 32),Z7472,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2429 112),Z3644⟩,⟨⟨Z967,Z5407,Z967,Z967⟩,⟨Z1951,(R (R (R (R Z7673 u21 21) u52 52) u85 85) u116 116),Z1951,Z1951⟩,(R (R Z2865 u52 52) u64 64),Z3875⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4860,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,(R (R Z6825 u21 21) u85 85),Z1307,Z1307⟩,(R u10 Z2151 10),(R Z3207 u128 128)⟩,⟨⟨(R u65 Z446 65),Z5040,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1499,Z7297,Z1499,Z1499⟩,Z2327,Z3454⟩,⟨⟨Z668,Z5214,Z668,Z668⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z7568 u21 21) u85 85),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R u112 Z2478 112),Z3703⟩,⟨⟨(R Z1037 u116 116),Z5442,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1971,Z7693,Z1971,Z1971⟩,(R (R Z2993 u114 114) u121 121),Z4009⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4915,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1360,Z6921,Z1360,Z1360⟩,Z2199,(R Z3259 u128 128)⟩,⟨⟨Z519,Z5074,Z519,Z519⟩,⟨(R u96 Z1546 96),Z7345,(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2346,Z3503⟩,⟨⟨(R Z747 u16 16),Z5291,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1859,(R (R Z7619 u52 52) u116 116),Z1859,Z1859⟩,Z2738,Z3767⟩,⟨⟨(R Z1145 u85 85),Z5603,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2019,Z7765,Z2019,Z2019⟩,(R u115 Z3045 115),Z4405⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4734,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u32 Z1210 32),Z5839,(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 Z2064 112),(R Z3130 u57 57)⟩,⟨⟨Z346,Z4953,Z346,Z346⟩,⟨Z1409,Z7033,Z1409,Z1409⟩,(R u48 Z2248 48),Z3351⟩,⟨⟨(R u10 Z567 10),Z5136,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u32 Z1582 32),(R (R Z7426 u21 21) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2401,Z3614⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5378,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R (R (R Z7661 u21 21) u52 52) u85 85) u116 116),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R Z2813 u51 51),Z3860⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4766,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1255,(R (R Z6773 u52 52) u116 116),Z1255,Z1255⟩,Z2116,(R Z3182 u64 64)⟩,⟨⟨Z380,Z5013,Z380,Z380⟩,⟨(R u96 Z1456 96),(R (R (R (R Z7112 u21 21) u52 52) u85 85) u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2286 112),Z3428⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5177,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1645 96),Z7484,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2433 112),Z3654⟩,⟨⟨Z989,Z5418,Z989,Z989⟩,⟨Z1956,(R (R (R (R Z7677 u21 21) u52 52) u85 85) u116 116),Z1956,Z1956⟩,Z2876,Z3879⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4866,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u10 Z1317 10),(R (R Z6833 u52 52) u116 116),(R u10 Z1317 10),(R u10 Z1317 10)⟩,Z2167,Z3222⟩,⟨⟨(R u65 Z452 65),Z5046,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1508,(R (R Z7320 u21 21) u85 85),Z1508,Z1508⟩,Z2333,Z3460⟩,⟨⟨(R u10 Z676 10),Z5242,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z7574 u21 21) u85 85),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z3735⟩,⟨⟨Z1112,Z5525,Z1112,Z1112⟩,⟨Z1977,Z7708,Z1977,Z1977⟩,Z2999,Z4093⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4921,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1376,(R (R Z6934 u21 21) u85 85),Z1376,Z1376⟩,Z2205,Z3317⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5082,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),Z7359,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2351 48),Z3531⟩,⟨⟨Z762,Z5302,Z762,Z762⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z7636 u21 21) u85 85),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,Z2754,Z3774⟩,⟨⟨Z1167,Z5686,Z1167,Z1167⟩,⟨(R Z2026 u99 99),Z7808,(R Z2026 u99 99),(R Z2026 u99 99)⟩,(R (R Z3077 u52 52) u64 64),Z4501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4741,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u32 Z1221 32),Z5848,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2071 112),Z3141⟩,⟨⟨Z350,Z4971,Z350,Z350⟩,⟨(R u32 Z1420 32),(R (R Z7062 u52 52) u116 116),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2255 48),Z3378⟩,⟨⟨Z600,Z5149,Z600,Z600⟩,⟨(R u96 Z1602 96),(R (R Z7430 u21 21) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2405 48),Z3618⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5393,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z7665 u21 21) u85 85),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z2822,Z3864⟩⟩,⟨⟨⟨Z185,Z4789,Z185,Z185⟩,⟨(R (R Z1280 u9 9) u57 57),(R (R Z6787 u52 52) u116 116),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,(R (R Z2135 u97 97) u121 121),Z3191⟩,⟨⟨Z391,Z5019,Z391,Z391⟩,⟨Z1473,(R (R Z7116 u21 21) u85 85),Z1473,Z1473⟩,Z2308,Z3434⟩,⟨⟨Z654,Z5188,Z654,Z654⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7498,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u112 Z2437 112),Z3665⟩,⟨⟨(R Z1014 u52 52),Z5433,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1960,(R (R Z7681 u21 21) u85 85),Z1960,Z1960⟩,Z2946,Z3883⟩⟩,⟨⟨⟨Z262,Z4887,Z262,Z262⟩,⟨Z1338,(R (R Z6870 u52 52) u116 116),Z1338,Z1338⟩,(R Z2184 u74 74),(R Z3236 u64 64)⟩,⟨⟨(R u10 Z475 10),Z5059,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1516 u85 85),(R (R Z7336 u21 21) u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,Z2338,Z3465⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z5256,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),Z7590,(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,(R (R u115 (R Z2626 u99 99) 115) u116 116),Z3758⟩,⟨⟨Z1134,Z5564,Z1134,Z1134⟩,⟨Z1993,(R (R Z7720 u52 52) u116 116),Z1993,Z1993⟩,Z3018,Z4197⟩⟩,⟨⟨⟨Z310,Z4930,Z310,Z310⟩,⟨Z1389,(R (R Z6972 u21 21) u85 85),Z1389,Z1389⟩,Z2227,Z3321⟩,⟨⟨Z545,Z5094,Z545,Z545⟩,⟨(R u96 Z1560 96),Z7375,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2363 48),Z3555⟩,⟨⟨(R Z771 u80 80),Z5314,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1874,(R (R Z7640 u21 21) u85 85),Z1874,Z1874⟩,(R (R Z2781 u114 114) u117 117),Z3829⟩,⟨⟨Z1184,Z5713,Z1184,Z1184⟩,⟨(R u48 Z2032 48),(R (R Z7821 u52 52) u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3094,Z4633⟩⟩⟩,⟨⟨⟨⟨Z141,Z4749,Z141,Z141⟩,⟨(R u96 Z1236 96),Z5871,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2083,(R Z3155 u117 117)⟩,⟨⟨Z354,Z4992,Z354,Z354⟩,⟨(R u32 Z1432 32),Z7078,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2269 112),Z3395⟩,⟨⟨(R Z616 u80 80),Z5155,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u96 Z1606 96),Z7434,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u48 Z2409 48),Z3637⟩,⟨⟨Z941,Z5401,Z941,Z941⟩,⟨Z1934,(R (R Z7669 u21 21) u85 85),Z1934,Z1934⟩,(R Z2837 u117 117),Z3870⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4797,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R Z1302 u81 81) u121 121),(R (R Z6821 u21 21) u85 85),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,(R u10 Z2143 10),Z3202⟩,⟨⟨(R Z403 u80 80),Z5034,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1488 u21 21),(R (R Z7159 u52 52) u116 116),(R Z1488 u21 21),(R Z1488 u21 21)⟩,Z2315,Z3445⟩,⟨⟨Z664,Z5202,Z664,Z664⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7510 u21 21) u85 85),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u112 Z2472 112),Z3679⟩,⟨⟨Z1021,Z5437,Z1021,Z1021⟩,⟨Z1967,(R (R Z7685 u21 21) u85 85),Z1967,Z1967⟩,Z2984,Z3973⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4909,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1351,(R (R Z6889 u21 21) u85 85),Z1351,Z1351⟩,(R Z2188 u74 74),Z3251⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z5065,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u32 Z1522 32),(R (R Z7340 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2342,Z3493⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z5276,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u35 Z1820 35),(R (R Z7606 u52 52) u116 116),(R u35 Z1820 35),(R u35 Z1820 35)⟩,(R u49 Z2692 49),Z3762⟩,⟨⟨Z1140,Z5571,Z1140,Z1140⟩,⟨Z2007,Z7752,Z2007,Z2007⟩,Z3031,Z4333⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4936,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1398,(R (R Z6977 u21 21) u85 85),Z1398,Z1398⟩,(R Z2236 u99 99),Z3325⟩,⟨⟨Z557,Z5108,Z557,Z557⟩,⟨(R u32 Z1573 32),(R (R Z7384 u52 52) u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2377 112),Z3572⟩,⟨⟨(R Z775 u80 80),Z5338,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z7645 u21 21) u85 85),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,Z2787,Z3847⟩,⟨⟨(R Z1196 u85 85),Z5772,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u48 Z2041 48),(R (R Z3104 u116 116) u128 128),Z4669⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4717,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z1203 32),Z5826,(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2050 48),Z3121⟩,⟨⟨Z335,Z4948,Z335,Z335⟩,⟨Z1403,Z6985,Z1403,Z1403⟩,Z2242,Z3335⟩,⟨⟨Z563,Z5122,Z563,Z563⟩,⟨(R u32 Z1579 32),Z7419,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2388 112),Z3594⟩,⟨⟨Z894,Z5374,Z894,Z894⟩,⟨Z1901,(R (R Z7650 u21 21) u85 85),Z1901,Z1901⟩,Z2807,Z3855⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4760,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1245 96),(R (R Z6742 u52 52) u116 116),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z3179 u64 64)⟩,⟨⟨(R Z377 u16 16),Z5000,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u96 Z1450 96),(R (R Z7108 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2280 112),Z3420⟩,⟨⟨Z628,Z5171,Z628,Z628⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R Z7474 u52 52) u116 116),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,(R u112 Z2430 112),Z3647⟩,⟨⟨(R u115 Z969 115),Z5413,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1953,(R (R (R (R Z7674 u21 21) u52 52) u85 85) u116 116),Z1953,Z1953⟩,(R (R Z2866 u52 52) u64 64),Z3876⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4861,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1312,(R (R Z6826 u21 21) u85 85),Z1312,Z1312⟩,(R u10 Z2156 10),(R Z3208 u128 128)⟩,⟨⟨(R u65 Z447 65),Z5041,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1502,Z7300,Z1502,Z1502⟩,Z2328,Z3455⟩,⟨⟨Z669,Z5228,Z669,Z669⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z7570 u21 21) u85 85),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u112 Z2481 112),Z3704⟩,⟨⟨(R Z1040 u116 116),Z5481,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1972,Z7695,Z1972,Z1972⟩,(R (R Z2994 u114 114) u121 121),Z4017⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4917,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1371,Z6922,Z1371,Z1371⟩,(R u35 Z2200 35),(R Z3260 u128 128)⟩,⟨⟨Z522,Z5078,Z522,Z522⟩,⟨(R u96 Z1547 96),(R (R Z7347 u52 52) u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2347,Z3505⟩,⟨⟨(R Z748 u16 16),Z5292,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1865 u99 99) u116 116),Z7627,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,Z2748,Z3769⟩,⟨⟨(R Z1146 u85 85),Z5666,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2023,(R (R Z7803 u52 52) u116 116),Z2023,Z2023⟩,(R Z3048 u121 121),Z4417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4735,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1212 32),Z5840,(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 Z2065 112),(R Z3131 u57 57)⟩,⟨⟨Z347,Z4959,Z347,Z347⟩,⟨Z1411,Z7053,Z1411,Z1411⟩,(R u48 Z2249 48),Z3352⟩,⟨⟨(R u10 Z568 10),Z5137,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u96 Z1599 96),(R (R Z7427 u21 21) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2402 48),Z3615⟩,⟨⟨Z920,Z5380,Z920,Z920⟩,⟨(R Z1919 u97 97),(R (R Z7662 u21 21) u85 85),(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R u115 Z2818 115),Z3861⟩⟩,⟨⟨⟨Z173,Z4767,Z173,Z173⟩,⟨(R Z1275 u9 9),Z6779,(R Z1275 u9 9),(R Z1275 u9 9)⟩,(R (R Z2130 u97 97) u121 121),(R Z3184 u64 64)⟩,⟨⟨Z382,Z5014,Z382,Z382⟩,⟨(R u96 Z1457 96),(R (R Z7113 u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2287 112),Z3430⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5179,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1648 96),Z7485,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2434 112),Z3656⟩,⟨⟨Z990,Z5423,Z990,Z990⟩,⟨Z1957,(R (R Z7678 u21 21) u85 85),Z1957,Z1957⟩,(R Z2890 u128 128),Z3880⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4876,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u10 Z1327 10),(R (R Z6842 u52 52) u116 116),(R u10 Z1327 10),(R u10 Z1327 10)⟩,Z2170,(R Z3233 u64 64)⟩,⟨⟨(R Z455 u74 74),Z5052,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1511,(R (R Z7332 u21 21) u85 85),Z1511,Z1511⟩,Z2334,Z3462⟩,⟨⟨(R Z695 u16 16),Z5248,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u35 Z1770 35),(R (R Z7575 u21 21) u85 85),(R u35 Z1770 35),(R u35 Z1770 35)⟩,(R u115 (R u113 Z2612 113) 115),Z3739⟩,⟨⟨Z1114,Z5544,Z1114,Z1114⟩,⟨(R u35 Z1984 35),(R (R Z7712 u52 52) u116 116),(R u35 Z1984 35),(R u35 Z1984 35)⟩,Z3005,Z4097⟩⟩,⟨⟨⟨Z300,Z4923,Z300,Z300⟩,⟨Z1380,(R (R Z6959 u21 21) u85 85),Z1380,Z1380⟩,(R u35 Z2209 35),Z3318⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5086,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),Z7360,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2352 48),Z3540⟩,⟨⟨Z764,Z5308,Z764,Z764⟩,⟨(R (R Z1869 u99 99) u116 116),(R (R (R (R Z7637 u21 21) u52 52) u85 85) u116 116),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,Z2774,Z3823⟩,⟨⟨(R Z1172 u21 21),Z5687,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R Z2028 u99 99),Z7811,(R Z2028 u99 99),(R Z2028 u99 99)⟩,(R (R Z3078 u52 52) u64 64),Z4509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4743,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1229 96),Z5849,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2073 112),Z3147⟩,⟨⟨Z351,Z4972,Z351,Z351⟩,⟨(R u32 Z1424 32),Z7066,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2259 48),Z3384⟩,⟨⟨Z601,Z5150,Z601,Z601⟩,⟨(R u96 Z1603 96),(R (R Z7431 u21 21) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2406 48),Z3619⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5395,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1924,(R (R Z7666 u21 21) u85 85),Z1924,Z1924⟩,Z2823,Z3866⟩⟩,⟨⟨⟨Z186,Z4791,Z186,Z186⟩,⟨Z1281,(R (R Z6800 u52 52) u116 116),Z1281,Z1281⟩,Z2136,Z3192⟩,⟨⟨Z392,Z5029,Z392,Z392⟩,⟨Z1478,(R (R Z7117 u21 21) u85 85),Z1478,Z1478⟩,Z2312,Z3436⟩,⟨⟨Z659,Z5192,Z659,Z659⟩,⟨Z1712,(R (R Z7502 u21 21) u85 85),Z1712,Z1712⟩,(R u48 Z2456 48),Z3668⟩,⟨⟨Z1016,Z5434,Z1016,Z1016⟩,⟨Z1962,(R (R Z7682 u21 21) u85 85),Z1962,Z1962⟩,(R (R Z2968 u50 50) u57 57),Z3884⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4888,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1340,(R (R Z6872 u52 52) u116 116),Z1340,Z1340⟩,(R Z2185 u74 74),Z3248⟩,⟨⟨(R u10 Z478 10),Z5060,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1519,(R (R (R (R Z7337 u21 21) u52 52) u85 85) u116 116),Z1519,Z1519⟩,Z2339,Z3467⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z5257,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R Z7591 u52 52) u116 116),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,(R u49 Z2682 49),Z3759⟩,⟨⟨Z1137,Z5565,Z1137,Z1137⟩,⟨(R u35 Z1995 35),(R (R Z7721 u52 52) u116 116),(R u35 Z1995 35),(R u35 Z1995 35)⟩,(R (R Z3023 u51 51) u57 57),Z4221⟩⟩,⟨⟨⟨Z320,Z4931,Z320,Z320⟩,⟨Z1390,(R (R Z6974 u21 21) u85 85),Z1390,Z1390⟩,Z2228,Z3322⟩,⟨⟨Z548,Z5096,Z548,Z548⟩,⟨(R u96 Z1561 96),Z7376,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2364 48),Z3559⟩,⟨⟨(R Z772 u80 80),Z5330,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1879,(R (R Z7641 u21 21) u85 85),Z1879,Z1879⟩,(R (R Z2782 u114 114) u117 117),Z3830⟩,⟨⟨Z1191,Z5761,Z1191,Z1191⟩,⟨(R u48 Z2035 48),(R (R Z7842 u52 52) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z3100 u116 116) u128 128),Z4645⟩⟩⟩,⟨⟨⟨⟨Z158,Z4751,Z158,Z158⟩,⟨(R u96 Z1238 96),Z6715,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2084,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z356,Z4994,Z356,Z356⟩,⟨(R u96 Z1440 96),Z7080,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2273 112),Z3397⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z5160,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨(R u96 Z1607 96),Z7437,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u48 Z2410 48),Z3639⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5402,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1943,(R (R Z7670 u21 21) u85 85),Z1943,Z1943⟩,Z2840,Z3872⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4800,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R Z1304 u81 81) u121 121),(R (R Z6822 u21 21) u85 85),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,Z2144,Z3204⟩,⟨⟨(R Z404 u80 80),Z5035,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1489,(R (R Z7161 u52 52) u116 116),Z1489,Z1489⟩,Z2318,Z3446⟩,⟨⟨Z665,Z5206,Z665,Z665⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7511 u21 21) u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u112 Z2473 112),Z3697⟩,⟨⟨Z1023,Z5438,Z1023,Z1023⟩,⟨Z1968,(R (R Z7686 u21 21) u85 85),Z1968,Z1968⟩,Z2985,Z3981⟩⟩,⟨⟨⟨Z287,Z4911,Z287,Z287⟩,⟨(R Z1354 u74 74),(R (R Z6895 u52 52) u116 116),(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2189,Z3252⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z5067,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u32 Z1523 32),(R (R Z7341 u21 21) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2343,Z3495⟩,⟨⟨Z724,Z5285,Z724,Z724⟩,⟨(R u35 Z1822 35),Z7610,(R u35 Z1822 35),(R u35 Z1822 35)⟩,(R u49 Z2693 49),Z3763⟩,⟨⟨Z1141,Z5575,Z1141,Z1141⟩,⟨Z2013,(R (R Z7755 u52 52) u116 116),Z2013,Z2013⟩,Z3032,Z4353⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4938,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1399,(R (R Z6978 u21 21) u85 85),Z1399,Z1399⟩,(R Z2237 u99 99),Z3326⟩,⟨⟨Z559,Z5109,Z559,Z559⟩,⟨(R u32 Z1574 32),(R (R Z7386 u52 52) u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2378 112),Z3575⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5356,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R (R (R Z7646 u21 21) u52 52) u85 85) u116 116),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z2795,Z3848⟩,⟨⟨(R Z1197 u85 85),Z5817,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u48 Z2044 48),Z3105,Z4673⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4725,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1206 32),Z5827,(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u112 Z2058 112),Z3125⟩,⟨⟨Z336,Z4950,Z336,Z336⟩,⟨Z1407,(R (R Z7010 u52 52) u116 116),Z1407,Z1407⟩,(R u48 Z2243 48),Z3337⟩,⟨⟨Z564,Z5130,Z564,Z564⟩,⟨(R u32 Z1580 32),(R (R Z7423 u21 21) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2389 112),Z3596⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5375,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1906,(R (R Z7651 u21 21) u85 85),Z1906,Z1906⟩,(R Z2810 u51 51),Z3856⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4761,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1247 96),Z6764,(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2110,(R Z3180 u64 64)⟩,⟨⟨(R Z378 u16 16),Z5001,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u96 Z1451 96),(R (R Z7110 u21 21) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2281 112),Z3424⟩,⟨⟨Z634,Z5172,Z634,Z634⟩,⟨(R u96 Z1643 96),(R (R Z7475 u52 52) u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2431 112),Z3649⟩,⟨⟨(R u115 Z971 115),Z5414,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1954,(R (R (R (R Z7675 u21 21) u52 52) u85 85) u116 116),Z1954,Z1954⟩,Z2869,Z3877⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4862,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u10 Z1315 10),(R (R Z6827 u21 21) u85 85),(R u10 Z1315 10),(R u10 Z1315 10)⟩,Z2164,(R Z3210 u128 128)⟩,⟨⟨(R u65 Z449 65),Z5043,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1504,(R (R Z7301 u52 52) u116 116),Z1504,Z1504⟩,Z2329,Z3456⟩,⟨⟨Z670,Z5234,Z670,Z670⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z7571 u21 21) u85 85),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3706⟩,⟨⟨(R Z1041 u116 116),Z5488,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1974,(R (R Z7706 u52 52) u116 116),Z1974,Z1974⟩,(R (R Z2996 u114 114) u121 121),Z4053⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4919,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1374,Z6925,Z1374,Z1374⟩,(R u35 Z2203 35),(R Z3261 u128 128)⟩,⟨⟨Z531,Z5080,Z531,Z531⟩,⟨(R u96 Z1548 96),Z7355,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2348,Z3506⟩,⟨⟨(R Z749 u16 16),Z5296,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1866 u99 99),(R (R Z7633 u21 21) u85 85),(R Z1866 u99 99),(R Z1866 u99 99)⟩,Z2749,Z3771⟩,⟨⟨Z1148,Z5680,Z1148,Z1148⟩,⟨(R Z2024 u99 99),(R (R Z7804 u52 52) u116 116),(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z3052,Z4485⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4737,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u32 Z1218 32),Z5841,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2067 112),Z3134⟩,⟨⟨Z348,Z4960,Z348,Z348⟩,⟨(R u32 Z1418 32),(R (R Z7056 u21 21) u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2253 48),Z3372⟩,⟨⟨(R u10 Z581 10),Z5138,(R u10 Z581 10),(R u10 Z581 10)⟩,⟨(R u96 Z1600 96),(R (R (R (R Z7428 u21 21) u52 52) u85 85) u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2403 48),Z3616⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5390,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z7663 u21 21) u85 85),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R u115 Z2819 115),Z3862⟩⟩,⟨⟨⟨Z174,Z4777,Z174,Z174⟩,⟨(R (R Z1278 u9 9) u57 57),(R (R Z6781 u21 21) u85 85),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,(R (R Z2133 u97 97) u121 121),Z3189⟩,⟨⟨Z383,Z5015,Z383,Z383⟩,⟨(R u96 Z1458 96),(R (R Z7114 u21 21) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2292,Z3432⟩,⟨⟨Z648,Z5181,Z648,Z648⟩,⟨(R u96 Z1649 96),Z7487,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2435 112),Z3658⟩,⟨⟨Z991,Z5431,Z991,Z991⟩,⟨Z1958,(R (R Z7679 u21 21) u85 85),Z1958,Z1958⟩,(R (R Z2891 u116 116) u128 128),Z3881⟩⟩,⟨⟨⟨Z247,Z4883,Z247,Z247⟩,⟨Z1335,(R (R Z6857 u52 52) u116 116),Z1335,Z1335⟩,Z2176,(R Z3234 u64 64)⟩,⟨⟨(R u10 Z471 10),Z5053,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1513 u85 85),(R (R Z7333 u21 21) u85 85),(R Z1513 u85 85),(R Z1513 u85 85)⟩,Z2335,Z3463⟩,⟨⟨Z705,Z5250,Z705,Z705⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),(R (R Z7577 u21 21) u85 85),(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,(R u115 (R u113 Z2614 113) 115),Z3741⟩,⟨⟨(R Z1119 u21 21),Z5547,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u35 Z1989 35),(R (R Z7718 u52 52) u116 116),(R u35 Z1989 35),(R u35 Z1989 35)⟩,Z3006,Z4109⟩⟩,⟨⟨⟨Z308,Z4927,Z308,Z308⟩,⟨Z1385,Z6969,Z1385,Z1385⟩,Z2218,Z3319⟩,⟨⟨Z539,Z5087,Z539,Z539⟩,⟨(R u96 Z1558 96),(R (R Z7371 u52 52) u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2360 48),Z3543⟩,⟨⟨Z767,Z5309,Z767,Z767⟩,⟨Z1871,(R (R Z7638 u21 21) u85 85),Z1871,Z1871⟩,Z2776,Z3824⟩,⟨⟨Z1173,Z5692,Z1173,Z1173⟩,⟨(R Z2029 u99 99),Z7814,(R Z2029 u99 99),(R Z2029 u99 99)⟩,Z3081,Z4605⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4744,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 Z1232 96),Z5852,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2074 112),(R (R Z3152 u117 117) u121 121)⟩,⟨⟨Z352,Z4973,Z352,Z352⟩,⟨(R u32 Z1430 32),(R (R Z7070 u21 21) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2260 48),Z3385⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z5151,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u96 Z1604 96),(R (R Z7432 u21 21) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2407 48),Z3620⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5396,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1930,(R (R (R (R Z7667 u21 21) u52 52) u85 85) u116 116),Z1930,Z1930⟩,(R u115 Z2830 115),Z3868⟩⟩,⟨⟨⟨Z187,Z4792,Z187,Z187⟩,⟨Z1283,(R (R Z6818 u21 21) u85 85),Z1283,Z1283⟩,(R u10 Z2140 10),Z3193⟩,⟨⟨Z395,Z5030,Z395,Z395⟩,⟨Z1479,(R (R Z7152 u52 52) u116 116),Z1479,Z1479⟩,Z2313,Z3437⟩,⟨⟨Z660,Z5196,Z660,Z660⟩,⟨Z1723,(R (R (R (R Z7506 u21 21) u52 52) u85 85) u116 116),Z1723,Z1723⟩,(R u48 Z2461 48),Z3670⟩,⟨⟨Z1017,Z5435,Z1017,Z1017⟩,⟨Z1963,(R (R Z7683 u21 21) u85 85),Z1963,Z1963⟩,(R (R Z2970 u50 50) u57 57),Z3885⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4904,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1342,(R (R Z6873 u52 52) u116 116),Z1342,Z1342⟩,(R Z2186 u74 74),Z3249⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z5061,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u32 Z1520 32),(R (R Z7338 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2340,Z3488⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z5270,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1818,Z7594,Z1818,Z1818⟩,(R u49 Z2686 49),Z3760⟩,⟨⟨Z1138,Z5566,Z1138,Z1138⟩,⟨(R u35 Z1996 35),(R (R Z7722 u52 52) u116 116),(R u35 Z1996 35),(R u35 Z1996 35)⟩,(R (R Z3025 u51 51) u57 57),Z4225⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4933,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1394,(R (R Z6975 u21 21) u85 85),Z1394,Z1394⟩,Z2231,Z3323⟩,⟨⟨Z555,Z5105,Z555,Z555⟩,⟨Z1570,Z7380,Z1570,Z1570⟩,(R u112 Z2375 112),Z3560⟩,⟨⟨(R Z773 u80 80),Z5331,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1885,(R (R Z7642 u21 21) u85 85),Z1885,Z1885⟩,(R (R Z2783 u114 114) u117 117),Z3831⟩,⟨⟨Z1194,Z5768,Z1194,Z1194⟩,⟨(R u48 Z2038 48),Z7845,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3101 u128 128),Z4649⟩⟩⟩,⟨⟨⟨⟨Z159,Z4752,Z159,Z159⟩,⟨(R u96 Z1241 96),(R (R Z6719 u21 21) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R (R Z2105 u9 9) u33 33),(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z357,Z4995,Z357,Z357⟩,⟨(R u96 Z1444 96),(R (R Z7083 u21 21) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2274 112),Z3399⟩,⟨⟨Z618,Z5166,Z618,Z618⟩,⟨(R u96 Z1608 96),(R (R Z7462 u52 52) u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u48 Z2411 48),Z3641⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5404,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1945,(R (R Z7671 u21 21) u85 85),Z1945,Z1945⟩,(R (R Z2861 u52 52) u64 64),Z3873⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4819,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1305 u81 81) u121 121),(R (R (R (R Z6823 u21 21) u52 52) u85 85) u116 116),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,(R u10 Z2145 10),(R Z3205 u128 128)⟩,⟨⟨(R Z405 u80 80),Z5036,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1490 u21 21),(R (R Z7295 u21 21) u85 85),(R Z1490 u21 21),(R Z1490 u21 21)⟩,Z2319,Z3451⟩,⟨⟨Z666,Z5208,Z666,Z666⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7525 u52 52) u116 116),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u112 Z2474 112),Z3699⟩,⟨⟨Z1027,Z5439,Z1027,Z1027⟩,⟨Z1969,(R (R Z7687 u21 21) u85 85),Z1969,Z1969⟩,Z2988,Z3985⟩⟩,⟨⟨⟨Z289,Z4913,Z289,Z289⟩,⟨(R Z1356 u74 74),Z6899,(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R u35 Z2191 35),Z3257⟩,⟨⟨Z512,Z5071,Z512,Z512⟩,⟨(R u32 Z1534 32),(R (R Z7342 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2344,Z3496⟩,⟨⟨Z735,Z5286,Z735,Z735⟩,⟨(R Z1844 u52 52),Z7614,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u49 Z2698 49),Z3764⟩,⟨⟨(R Z1142 u85 85),Z5576,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2017,(R (R Z7757 u52 52) u116 116),Z2017,Z2017⟩,(R u115 Z3033 115),Z4361⟩⟩,⟨⟨⟨Z330,Z4940,Z330,Z330⟩,⟨Z1400,(R (R Z6979 u21 21) u85 85),Z1400,Z1400⟩,(R Z2239 u99 99),Z3327⟩,⟨⟨Z560,Z5113,Z560,Z560⟩,⟨(R u32 Z1575 32),Z7394,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2385 112),Z3579⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5357,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7647 u21 21) u85 85),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2796,Z3849⟩,⟨⟨(R Z1198 u85 85),Z5819,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u48 Z2045 48),Z3108,Z4681⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1209 32),Z5837,(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2061 112),(R Z3126 u57 57)⟩,⟨⟨Z344,Z4951,Z344,Z344⟩,⟨Z1408,Z7032,Z1408,Z1408⟩,(R u48 Z2247 48),Z3339⟩,⟨⟨Z565,Z5132,Z565,Z565⟩,⟨(R u32 Z1581 32),(R (R Z7424 u21 21) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2390 112),Z3613⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5376,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1912,(R (R Z7660 u21 21) u85 85),Z1912,Z1912⟩,(R Z2812 u51 51),Z3858⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4762,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1254,(R (R Z6767 u21 21) u85 85),Z1254,Z1254⟩,Z2113,(R Z3181 u64 64)⟩,⟨⟨(R Z379 u16 16),Z5002,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u96 Z1452 96),(R (R Z7111 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2285 112),Z3427⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5174,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1644 96),(R (R Z7477 u52 52) u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2432 112),Z3651⟩,⟨⟨(R Z983 u81 81),Z5417,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1955,(R (R (R (R Z7676 u21 21) u52 52) u85 85) u116 116),Z1955,Z1955⟩,Z2870,Z3878⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4864,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1316,(R (R Z6828 u21 21) u85 85),Z1316,Z1316⟩,Z2165,Z3211⟩,⟨⟨(R u65 Z450 65),Z5045,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1505,(R (R Z7308 u21 21) u85 85),Z1505,Z1505⟩,Z2332,Z3458⟩,⟨⟨Z671,Z5236,Z671,Z671⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R (R Z7572 u21 21) u52 52) u85 85) u116 116),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R u49 Z2501 49),Z3733⟩,⟨⟨Z1095,Z5498,Z1095,Z1095⟩,⟨Z1976,Z7707,Z1976,Z1976⟩,(R (R Z2997 u114 114) u121 121),Z4073⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4920,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1375,(R (R Z6926 u52 52) u116 116),Z1375,Z1375⟩,(R u35 Z2204 35),(R Z3262 u128 128)⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5081,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),Z7358,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2350 48),Z3510⟩,⟨⟨Z761,Z5301,Z761,Z761⟩,⟨(R (R Z1867 u99 99) u116 116),(R (R Z7635 u21 21) u85 85),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,Z2750,Z3773⟩,⟨⟨Z1165,Z5685,Z1165,Z1165⟩,⟨(R Z2025 u99 99),(R (R Z7806 u52 52) u116 116),(R Z2025 u99 99),(R Z2025 u99 99)⟩,(R (R Z3073 u52 52) u64 64),Z4489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4739,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u32 Z1219 32),Z5842,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2070 112),Z3135⟩,⟨⟨Z349,Z4969,Z349,Z349⟩,⟨(R u32 Z1419 32),Z7057,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2254 48),Z3375⟩,⟨⟨(R Z590 u16 16),Z5141,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u96 Z1601 96),(R (R Z7429 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2404 48),Z3617⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5391,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7664 u21 21) u85 85),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,(R u115 Z2820 115),Z3863⟩⟩,⟨⟨⟨Z184,Z4785,Z184,Z184⟩,⟨(R (R Z1279 u9 9) u57 57),Z6783,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,(R (R Z2134 u97 97) u121 121),Z3190⟩,⟨⟨Z385,Z5017,Z385,Z385⟩,⟨Z1466,(R (R Z7115 u21 21) u85 85),Z1466,Z1466⟩,Z2295,Z3433⟩,⟨⟨Z651,Z5182,Z651,Z651⟩,⟨(R u96 Z1652 96),(R (R Z7489 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2436 112),Z3663⟩,⟨⟨Z992,Z5432,Z992,Z992⟩,⟨Z1959,(R (R Z7680 u21 21) u85 85),Z1959,Z1959⟩,(R (R Z2892 u116 116) u128 128),Z3882⟩⟩,⟨⟨⟨Z261,Z4885,Z261,Z261⟩,⟨Z1337,(R (R Z6863 u52 52) u116 116),Z1337,Z1337⟩,Z2179,(R Z3235 u64 64)⟩,⟨⟨(R u10 Z472 10),Z5056,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1514 u85 85),(R (R Z7335 u21 21) u85 85),(R Z1514 u85 85),(R Z1514 u85 85)⟩,Z2337,Z3464⟩,⟨⟨Z706,Z5251,Z706,Z706⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R Z7582 u52 52) u116 116),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,(R u115 (R u113 Z2616 113) 115),Z3756⟩,⟨⟨Z1133,Z5559,Z1133,Z1133⟩,⟨(R u35 Z1990 35),(R (R Z7719 u52 52) u116 116),(R u35 Z1990 35),(R u35 Z1990 35)⟩,Z3009,Z4117⟩⟩,⟨⟨⟨Z309,Z4929,Z309,Z309⟩,⟨Z1388,(R (R Z6971 u21 21) u85 85),Z1388,Z1388⟩,Z2219,Z3320⟩,⟨⟨Z544,Z5089,Z544,Z544⟩,⟨(R u96 Z1559 96),Z7373,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2361 48),Z3553⟩,⟨⟨Z768,Z5312,Z768,Z768⟩,⟨Z1873,(R (R Z7639 u21 21) u85 85),Z1873,Z1873⟩,Z2780,Z3826⟩,⟨⟨Z1180,Z5704,Z1180,Z1180⟩,⟨Z2030,(R (R Z7819 u52 52) u116 116),Z2030,Z2030⟩,Z3082,Z4613⟩⟩⟩,⟨⟨⟨⟨(R Z139 u99 99),Z4745,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u96 Z1235 96),Z5862,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2076 112),(R (R Z3153 u117 117) u121 121)⟩,⟨⟨Z353,Z4975,Z353,Z353⟩,⟨(R u32 Z1431 32),Z7074,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2261 48),Z3393⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z5153,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨(R u96 Z1605 96),(R (R Z7433 u21 21) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u48 Z2408 48),Z3632⟩,⟨⟨Z936,Z5397,Z936,Z936⟩,⟨Z1931,(R (R Z7668 u21 21) u85 85),Z1931,Z1931⟩,Z2833,Z3869⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4793,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1286,(R (R Z6819 u21 21) u85 85),Z1286,Z1286⟩,Z2141,Z3194⟩,⟨⟨(R Z401 u80 80),Z5032,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1485,Z7156,Z1485,Z1485⟩,Z2314,Z3439⟩,⟨⟨Z663,Z5201,Z663,Z663⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7508 u21 21) u85 85),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3675⟩,⟨⟨Z1018,Z5436,Z1018,Z1018⟩,⟨Z1966,(R (R Z7684 u21 21) u85 85),Z1966,Z1966⟩,(R (R Z2971 u50 50) u57 57),Z3886⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4907,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1348,Z6885,Z1348,Z1348⟩,(R Z2187 u74 74),Z3250⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z5063,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u32 Z1521 32),(R (R Z7339 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2341,Z3489⟩,⟨⟨(R Z721 u80 80),Z5271,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u35 Z1819 35),Z7605,(R u35 Z1819 35),(R u35 Z1819 35)⟩,(R u49 Z2687 49),Z3761⟩,⟨⟨Z1139,Z5570,Z1139,Z1139⟩,⟨Z2006,(R (R Z7748 u52 52) u116 116),Z2006,Z2006⟩,(R u115 Z3030 115),Z4229⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4935,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1397,(R (R (R (R Z6976 u21 21) u52 52) u85 85) u116 116),Z1397,Z1397⟩,Z2234,Z3324⟩,⟨⟨Z556,Z5107,Z556,Z556⟩,⟨Z1572,Z7381,Z1572,Z1572⟩,(R u112 Z2376 112),Z3561⟩,⟨⟨(R Z774 u80 80),Z5333,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1892 u33 33),(R (R Z7644 u21 21) u85 85),(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R (R Z2785 u114 114) u117 117),Z3842⟩,⟨⟨(R Z1195 u85 85),Z5770,(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u48 Z2039 48),(R (R Z3103 u116 116) u128 128),Z4661⟩⟩⟩,⟨⟨⟨⟨Z160,Z4754,Z160,Z160⟩,⟨(R u96 Z1242 96),(R (R Z6725 u52 52) u116 116),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3158⟩,⟨⟨Z360,Z4996,Z360,Z360⟩,⟨(R u96 Z1445 96),(R (R Z7095 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2275 112),Z3412⟩,⟨⟨Z621,Z5168,Z621,Z621⟩,⟨Z1624,Z7470,Z1624,Z1624⟩,(R u112 Z2428 112),Z3642⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5406,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1946,(R (R Z7672 u21 21) u85 85),Z1946,Z1946⟩,(R Z2864 u64 64),Z3874⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4842,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1306 u81 81) u121 121),(R (R Z6824 u21 21) u85 85),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,(R u10 Z2146 10),(R Z3206 u128 128)⟩,⟨⟨(R u65 Z443 65),Z5038,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1498,Z7296,Z1498,Z1498⟩,Z2326,Z3452⟩,⟨⟨Z667,Z5209,Z667,Z667⟩,⟨Z1749,(R (R Z7567 u21 21) u85 85),Z1749,Z1749⟩,(R u112 Z2477 112),Z3701⟩,⟨⟨Z1029,Z5440,Z1029,Z1029⟩,⟨Z1970,(R (R Z7691 u52 52) u116 116),Z1970,Z1970⟩,Z2991,Z3993⟩⟩,⟨⟨⟨Z293,Z4914,Z293,Z293⟩,⟨(R Z1359 u74 74),(R (R Z6920 u21 21) u85 85),(R Z1359 u74 74),(R Z1359 u74 74)⟩,Z2192,(R Z3258 u128 128)⟩,⟨⟨Z518,Z5072,Z518,Z518⟩,⟨(R u32 Z1535 32),Z7343,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2345,Z3500⟩,⟨⟨Z738,Z5289,Z738,Z738⟩,⟨Z1857,Z7615,Z1857,Z1857⟩,Z2734,Z3765⟩,⟨⟨(R Z1144 u85 85),Z5586,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2018,(R (R Z7758 u52 52) u116 116),Z2018,Z2018⟩,(R u115 Z3034 115),Z4389⟩⟩,⟨⟨⟨Z333,Z4944,Z333,Z333⟩,⟨Z1401,(R (R Z6980 u21 21) u85 85),Z1401,Z1401⟩,(R Z2240 u99 99),Z3328⟩,⟨⟨Z561,Z5114,Z561,Z561⟩,⟨(R u32 Z1576 32),Z7404,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2386 112),Z3589⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5361,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7648 u21 21) u85 85),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2797,Z3852⟩,⟨⟨(R Z1200 u85 85),Z5821,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u48 Z2047 48),Z3115,Z4689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24099 ok24099)
