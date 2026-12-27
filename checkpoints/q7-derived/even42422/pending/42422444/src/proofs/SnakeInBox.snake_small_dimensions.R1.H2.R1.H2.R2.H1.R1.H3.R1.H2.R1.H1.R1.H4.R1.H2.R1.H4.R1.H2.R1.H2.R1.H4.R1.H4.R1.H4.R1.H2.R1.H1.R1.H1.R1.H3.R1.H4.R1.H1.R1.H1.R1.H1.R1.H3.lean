import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s33583 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 981891932693938220) (lf 1335435) (lf 1335435)) (node (lf 3288719401) (lf 9224011624975863758860) (lf 3288719401) (lf 3288719401)) (node (lf 64327135158293) (lf 7748542319452104507412) (lf 64327135158293) (lf 64327135158293)) (node (lf 1056881) (lf 1098993765584617514) (lf 1056881) (lf 1056881))) (node (node (lf 927837191354318991) (lf 1144030866671910996) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639543) (lf 107761535320076) (lf 8120639543) (lf 8120639543)) (node (lf 6376087639) (lf 7453367395972985421850) (lf 6376087639) (lf 6376087639)) (node (lf 3277107) (lf 9224263857341322543172) (lf 3277107) (lf 3277107))) (node (node (lf 15944730714125) (lf 6862999529118679597084) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228243487) (lf 9224110705267177717774) (lf 4228243487) (lf 4228243487)) (node (lf 69826572574799) (lf 7305793448880598712356) (lf 69826572574799) (lf 69826572574799)) (node (lf 3211625) (lf 9224471026222716846154) (lf 3211625) (lf 3211625))) (node (node (lf 128104447402149) (lf 9298113889528636407886) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 9076870019049658892302) (lf 1663051) (lf 1663051)) (node (lf 140204444672183) (lf 9076680881059448520742) (lf 140204444672183) (lf 140204444672183)) (lf 878297595049787416))) (node (node (node (lf 10403029131) (lf 918833290969448500) (lf 10403029131) (lf 10403029131)) (node (lf 16174686377) (lf 693631311784656908) (lf 16174686377) (lf 16174686377)) (node (lf 65426781003847) (lf 9003083046053221351444) (lf 65426781003847) (lf 65426781003847)) (node (lf 3457297) (lf 1126035154961088554) (lf 3457297) (lf 3457297))) (node (node (lf 46732801187861) (lf 6862873421732043227152) (lf 46732801187861) (lf 46732801187861)) (node (lf 9150418326558640242840) (lf 9076707888363561631756) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1990885) (lf 111061009776666) (lf 1990885) (lf 1990885)) (node (lf 3178821) (lf 135253084520516) (lf 3178821) (lf 3178821))) (node (node (lf 1302559) (lf 6862999530218191224862) (lf 1302559) (lf 1302559)) (node (lf 466977) (lf 1071934784022069262) (lf 466977) (lf 466977)) (node (lf 13577380161132323209296) (lf 9224263839749136498724) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3277175) (lf 134156391448686) (lf 3277175) (lf 3277175))) (node (node (lf 1342104577880981547) (lf 738675003700289562) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 44535388921925) (lf 7305649324896429572116) (lf 44535388921925) (lf 44535388921925)) (node (lf 1121531563521933496) (lf 127554489745446) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 837759151358033948))) (node (node (node (lf 112709673787531) (lf 981891933365026870) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568025198314593222676) (lf 747674507313201164) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8120901657) (lf 9224110711864247484442) (lf 8120901657) (lf 8120901657)) (node (lf 3473693) (lf 1107994367903711282) (lf 3473693) (lf 3473693))) (node (node (lf 14362591384) (lf 8043618164838932889616) (lf 14362591384) (lf 14362591384)) (node (lf 137451705696443) (lf 5682263785514463297550) (lf 137451705696443) (lf 137451705696443)) (node (lf 1908841) (lf 9224480007033692536858) (lf 1908841) (lf 1908841)) (node (lf 3293515) (lf 8781596043866528170054) (lf 3293515) (lf 3293515))) (node (node (lf 29140078370853) (lf 7600869300864496861228) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459212463857270853) (lf 107761669537806) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2007157) (lf 135250937036836) (lf 2007157) (lf 2007157)) (lf 3473789)) (node (node (lf 103365905588388) (lf 909818392851595302) (lf 103365905588388) (lf 103365905588388)) (node (lf 113813078204559) (lf 882786895388819476) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204578660539) (lf 409642) (lf 140204578660539) (lf 140204578660539)) (lf 810737553727979550))) (node (node (node (lf 5301854223) (lf 981896879892283468) (lf 5301854223) (lf 5301854223)) (node (lf 34638307680295) (lf 1107962482066276364) (lf 34638307680295) (lf 34638307680295)) (node (lf 138003407855819) (lf 10335109146) (lf 138003407855819) (lf 138003407855819)) (node (lf 3522857) (lf 1071984262045827122) (lf 3522857) (lf 3522857))) (node (node (lf 50031738740763) (lf 6346391615862070296604) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 7748326143371455447054) (lf 12685107357) (lf 12685107357)) (node (lf 1080992018976014504) (lf 909817289648717860) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3359067) (lf 115462277578826) (lf 3359067) (lf 3359067))) (node (node (lf 1324087980348211239) (lf 7822347327737772490804) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5839118407) (lf 9002920913168100835342) (lf 5839118407) (lf 5839118407)) (node (lf 9298276040563618513108) (lf 882796790993535014) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 810737552788455440)) (node (node (lf 91277957943850287122137102) (lf 1108000964973576225) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965201) (lf 1071938082557018132) (lf 7583965201) (lf 7583965201)) (node (lf 2089087) (lf 1044943972181000234) (lf 2089087) (lf 2089087)) (lf 918826693899681832)))) (node (node (node (node (lf 581647) (lf 1144008874291871788) (lf 581647) (lf 581647)) (node (lf 7583703085) (lf 666609713483513868) (lf 7583703085) (lf 7583703085)) (node (lf 14295916741) (lf 9076707892761608142868) (lf 14295916741) (lf 14295916741)) (node (lf 3350935) (lf 1071984262045827114) (lf 3350935) (lf 3350935))) (node (node (lf 82209907429036952849072140) (lf 1080983768276009050) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 7748524300655548481548) (lf 8120639529) (lf 8120639529)) (node (lf 6376054863) (lf 9002893898167406329882) (lf 6376054863) (lf 6376054863)) (node (lf 3359031) (lf 8781560013969997512772) (lf 3359031) (lf 3359031))) (node (node (lf 10478020867438799912972) (lf 9371927859933582409756) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12819325103) (lf 7748380186566983991310) (lf 12819325103) (lf 12819325103)) (node (lf 13503584176538449985582) (lf 107763145932836) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3285391) (lf 9076843034835289964626) (lf 3285391) (lf 3285391))) (node (node (lf 128105521160359) (lf 639588115115261964) (lf 128105521160359) (lf 128105521160359)) (node (lf 1486237360290627659) (lf 6051225691885624573972) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1144050661371822262) (lf 8781541983078813581350) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 918823944382414872))) (node (node (node (lf 13624369291) (lf 963869287243235380) (lf 13624369291) (lf 13624369291)) (node (lf 168228903354419) (lf 8781343810401557757964) (lf 168228903354419) (lf 168228903354419)) (node (lf 135804116164807) (lf 6125057707475405668378) (lf 135804116164807) (lf 135804116164807)) (node (lf 3293461) (lf 1044942872669356082) (lf 3293461) (lf 3293461))) (node (node (lf 117108525703317) (lf 6420178585559972954128) (lf 117108525703317) (lf 117108525703317)) (node (lf 67624193450035) (lf 8781596011980690964492) (lf 67624193450035) (lf 67624193450035)) (node (lf 1925315) (lf 9002956948562189631514) (lf 1925315) (lf 1925315)) (node (lf 3293509) (lf 9224444001326417690692) (lf 3293509) (lf 3293509))) (node (node (lf 10671579279) (lf 7822257243650597011486) (lf 10671579279) (lf 10671579279)) (node (lf 1564857) (lf 882783596854001678) (lf 1564857) (lf 1564857)) (node (lf 13577380161131920359472) (lf 9002920925262728740900) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3449251) (lf 137455329034356) (lf 3449251) (lf 3449251))) (node (node (lf 1417261) (lf 10335035418) (lf 1417261) (lf 1417261)) (node (lf 13758980293) (lf 8781388850795878055956) (lf 13758980293) (lf 13758980293)) (node (lf 2056315) (lf 134151559610406) (lf 2056315) (lf 2056315)) (lf 954852741669879836))) (node (node (node (lf 112711552868493) (lf 954865386523361338) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915996881045) (lf 8560036924712169029644) (lf 103915996881045) (lf 103915996881045)) (node (lf 67626341195851) (lf 7305658335394219212826) (lf 67626341195851) (lf 67626341195851)) (node (lf 3490079) (lf 13556596786) (lf 3490079) (lf 3490079))) (node (node (lf 1253401) (lf 6862891440528599253016) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 7453151216593801478158) (lf 1548349) (lf 1548349)) (node (lf 66527500509225) (lf 7305658340891777351716) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440975) (lf 127556637229126) (lf 3440975) (lf 3440975))) (node (node (lf 99517413531813) (lf 8855247897879028072492) (lf 99517413531813) (lf 99517413531813)) (node (lf 178126521466949) (lf 9224254820455253835790) (lf 178126521466949) (lf 178126521466949)) (node (lf 68727329169461) (lf 9224471005331995918372) (lf 68727329169461) (lf 68727329169461)) (lf 3383707)) (node (node (lf 1433647) (lf 137447141163041) (lf 1433647) (lf 1433647)) (node (lf 113813011087502) (lf 1044916484390076436) (lf 113813011087502) (lf 113813011087502)) (node (lf 9372081034554964132026) (lf 137447141163050) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 900827138461597726))) (node (node (node (lf 96216999387275) (lf 1144026466477916236) (lf 96216999387275) (lf 96216999387275)) (node (lf 11437512784544570728486) (lf 909804095509250060) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1126020317460381850) (lf 1125984577425588250) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260715) (lf 16375513138) (lf 3260715) (lf 3260715))) (node (node (lf 87421711769739) (lf 7600770212876601507868) (lf 87421711769739) (lf 87421711769739)) (node (lf 16980091061) (lf 9002704740385986658318) (lf 16980091061) (lf 16980091061)) (node (lf 8255299691) (lf 1071946878649974820) (lf 8255299691) (lf 8255299691)) (node (lf 3408225) (lf 127556905664586) (lf 3408225) (lf 3408225))) (node (node (lf 100066833784994) (lf 9150548929844295155764) (lf 100066833784994) (lf 100066833784994)) (node (lf 113263121064130) (lf 115458251046926) (lf 113263121064130) (lf 113263121064130)) (node (lf 9298262528114529304756) (lf 1044926379994791974) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 927848735286345744)) (node (node (lf 131403519221903) (lf 6124958620587021942796) (lf 131403519221903) (lf 131403519221903)) (node (lf 185823237144659) (lf 7453367392674450538516) (lf 185823237144659) (lf 185823237144659)) (node (lf 115457138711701987074490430) (lf 1107994367903711274) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 981891932425502760)))) (node (node (node (node (lf 13490135185) (lf 927848737299611694) (lf 13490135185) (lf 13490135185)) (node (lf 11879702701) (lf 7748299120674179547148) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 9002956945263654748180) (lf 117112149942421) (lf 117112149942421)) (node (lf 3514795) (lf 16375513130) (lf 3514795) (lf 3514795))) (node (node (lf 97316511015053) (lf 1135026963804553306) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639129) (lf 9002902897670079692812) (lf 12416639129) (lf 12416639129)) (node (lf 6375989279) (lf 7748524308352129875994) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 115461874925636) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186381) (lf 7527046288075924013086) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819292319) (lf 9224119712466432475150) (lf 12819292319) (lf 12819292319)) (node (lf 140203907735727) (lf 9224254832549881741348) (lf 140203907735727) (lf 140203907735727)) (node (lf 3482023) (lf 137453047332946) (lf 3482023) (lf 3482023))) (node (node (lf 12416524453) (lf 891789696731193356) (lf 12416524453) (lf 12416524453)) (node (lf 113813212455051) (lf 7748326146669990330388) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528440393833) (lf 8781559997477323096102) (lf 66528440393833) (lf 66528440393833)) (lf 1134996726496591896))) (node (node (node (lf 42333143965709) (lf 1116991674574110772) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579237) (lf 738667308058443788) (lf 31339638579237) (lf 31339638579237)) (node (lf 135254360342726) (lf 7305649328194964455450) (lf 135254360342726) (lf 135254360342726)) (node (lf 3424537) (lf 1107993268392067122) (lf 3424537) (lf 3424537))) (node (node (lf 954862087519273109) (lf 7526983229984559317008) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 67623924949035) (lf 9224416948942327840780) (lf 67623924949035) (lf 67623924949035)) (node (lf 1089999767986520226) (lf 9224416956638909235226) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3424585) (lf 8560199086184591867974) (lf 3424585) (lf 3424585))) (node (node (lf 104464276209806) (lf 7822320299542938452008) (lf 104464276209806) (lf 104464276209806)) (node (lf 1515697) (lf 9529868302) (lf 1515697) (lf 1515697)) (node (lf 16175136944) (lf 8781596025174830497828) (lf 16175136944) (lf 16175136944)) (lf 3244411)) (node (node (lf 24741897609229) (lf 882795691481792545) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 747678905359712276) (lf 1695823) (lf 1695823)) (node (lf 68727731871803) (lf 9076870032243798425638) (lf 68727731871803) (lf 68727731871803)) (lf 1080953531236483100))) (node (node (node (lf 918828892453707914) (lf 981891933633462330) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 846777897163456660) (lf 882782497342308364) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 67626072629275) (lf 8781397861293667696666) (lf 67626072629275) (lf 67626072629275)) (node (lf 3227941) (lf 1126010965704917042) (lf 3227941) (lf 3227941))) (node (node (lf 10330573028833030774804) (lf 6641539518842936737816) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8389107771) (lf 9002677718788222386190) (lf 8389107771) (lf 8389107771)) (node (lf 136905372803301) (lf 91270471270436) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195219) (lf 134153707094086) (lf 3195219) (lf 3195219))) (node (node (lf 1026915284316102818) (lf 7527109346167288709164) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 954875284611965122) (lf 108861181181966) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1675407238955171892) (lf 891803990382428198) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3506559)) (node (node (lf 34637770743847) (lf 909835985037639750) (lf 34637770743847) (lf 34637770743847)) (node (lf 5436465229) (lf 1107966880112787476) (lf 5436465229) (lf 5436465229)) (node (lf 14020102025499227619388) (lf 1044942872669356074) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 954852741804097566))) (node (node (node (lf 113811198713999) (lf 1135020366734786638) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819292327) (lf 1071933684510507020) (lf 12819292327) (lf 12819292327)) (node (lf 1794205) (lf 945840589646479386) (lf 1794205) (lf 1794205)) (node (lf 3506477) (lf 1126035154961088562) (lf 3506477) (lf 3506477))) (node (node (lf 102815008776331) (lf 9371657643955939688476) (lf 102815008776331) (lf 102815008776331)) (node (lf 9298010295745849426076) (lf 738668407033200654) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8255266859) (lf 882795691481907236) (lf 8255266859) (lf 8255266859)) (node (lf 3514795) (lf 130855440597066) (lf 3514795) (lf 3514795))) (node (node (lf 31338833174565) (lf 8855419042361449857082) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259987013) (lf 9224317870850037137422) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826975031351) (lf 1107976775717503014) (lf 69826975031351) (lf 69826975031351)) (lf 1134996725959720976)) (node (node (lf 131404458745999) (lf 7305550241306580729868) (lf 131404458745999) (lf 131404458745999)) (node (lf 1089988771796639938) (lf 7453376399873705295892) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 140204511772910) (lf 13556596778) (lf 140204511772910) (lf 140204511772910)) (lf 878300894926897196)))) (node (node (node (node (lf 13423018128) (lf 1135002774548742190) (lf 13423018128) (lf 13423018128)) (node (lf 11879686313) (lf 9002677717688710758412) (lf 11879686313) (lf 11879686313)) (node (lf 16443416725) (lf 9003056024455457079316) (lf 16443416725) (lf 16443416725)) (node (lf 3244301) (lf 1108016358136594474) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 5756068777307456864272) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 8560199054298754662412) (lf 16711622837) (lf 16711622837)) (node (lf 663585) (lf 9002902905366661087258) (lf 663585) (lf 663585)) (node (lf 3473729) (lf 9076843027138708570180) (lf 3473729) (lf 3473729))) (node (node (lf 10537312397) (lf 8043555122140730982430) (lf 10537312397) (lf 10537312397)) (node (lf 17114325151) (lf 909805195020812302) (lf 17114325151) (lf 17114325151)) (node (lf 1144046262788374702) (lf 108862657576996) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3309941) (lf 130857453863016) (lf 3309941) (lf 3309941))) (node (node (lf 15637881001) (lf 891794094777704468) (lf 15637881001) (lf 15637881001)) (node (lf 8634004080183119200394) (lf 6125057704176870785044) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905775554793) (lf 115459861659686) (lf 136905775554793) (lf 136905775554793)) (lf 774708756574732316))) (node (node (node (lf 1207006484530069517) (lf 927848737836482614) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 64324987412517) (lf 8560027917512914272268) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385289) (lf 90170288537626) (lf 5973385289) (lf 5973385289)) (node (lf 3293467) (lf 1044943972181000242) (lf 3293467) (lf 3293467))) (node (node (lf 14429708441) (lf 8043492064049366286352) (lf 14429708441) (lf 14429708441)) (node (lf 94905178124558541550600218) (lf 137448349712396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443547845) (lf 137449289236506) (lf 16443547845) (lf 16443547845)) (node (lf 3162443) (lf 9076707920249398837318) (lf 3162443) (lf 3162443))) (node (node (lf 270353) (lf 7822203208151649861676) (lf 270353) (lf 270353)) (node (lf 1663171) (lf 1125977980355887118) (lf 1663171) (lf 1663171)) (node (lf 16846348531) (lf 127554355527716) (lf 16846348531) (lf 16846348531)) (lf 3375485)) (node (node (lf 11068316686594672459788) (lf 11006910500) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 61028197523471) (lf 91269397528596) (lf 61028197523471) (lf 61028197523471)) (node (lf 140204713140443) (lf 108856349179946) (lf 140204713140443) (lf 140204713140443)) (lf 774708756708950046))) (node (node (node (lf 25840603766799) (lf 1135009371618508858) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098981675319459988) (lf 1044912086343565324) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14698569883) (lf 84665751126042) (lf 14698569883) (lf 14698569883)) (node (lf 3211559) (lf 1098993765584617522) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 6641602569237720039448) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 693632410759413774) (lf 8389107757) (lf 8389107757)) (node (lf 132506789159081) (lf 9224119724561060380708) (lf 132506789159081) (lf 132506789159081)) (node (lf 3342675) (lf 9224444002425929318470) (lf 3342675) (lf 3342675))) (node (node (lf 30239724216359) (lf 9298276000423524368428) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 7748542316153569624078) (lf 1630279) (lf 1630279)) (node (lf 136905641205973) (lf 11140415526) (lf 136905641205973) (lf 136905641205973)) (lf 734172510832263184)) (node (node (lf 61027123585067) (lf 1071967769371164705) (lf 61027123585067) (lf 61027123585067)) (node (lf 7583965261) (lf 909808493555761172) (lf 7583965261) (lf 7583965261)) (node (lf 139105067245757) (lf 1107993268392067114) (lf 139105067245757) (lf 139105067245757)) (lf 1134996726899245086))) (node (node (node (lf 113811198828687) (lf 981901280086278228) (lf 113811198828687) (lf 113811198828687)) (node (lf 1107989974287311014) (lf 7305793435686459179020) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 2072781) (lf 1098962979258777626) (lf 2072781) (lf 2072781)) (node (lf 3522863) (lf 108864805060676) (lf 3522863) (lf 3522863))) (node (node (lf 981886983952629915) (lf 6862963500321660567580) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228341791) (lf 7748371179367729233934) (lf 4228341791) (lf 4228341791)) (node (lf 16846250187) (lf 11006263332) (lf 16846250187) (lf 16846250187)) (node (lf 3228003) (lf 9003083075740035301450) (lf 3228003) (lf 3228003))) (node (node (lf 10920940896786848227364) (lf 8855392028460266979400) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 13490512069) (lf 134149948997646) (lf 13490512069) (lf 13490512069)) (node (lf 1684415537855774774) (lf 8560172046994641551398) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 878288798956634136)) (node (node (lf 1071961176731410574) (lf 78074720927756) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 48933972369477) (lf 8781541973183208931348) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204243271870) (lf 1126010965704917034) (lf 140204243271870) (lf 140204243271870)) (lf 954857689941966892))))) (node (node (node (node (node (lf 1597579) (lf 1080958479508570156) (lf 1597579) (lf 1597579)) (node (lf 3288719377) (lf 5682263784414951669772) (lf 3288719377) (lf 3288719377)) (node (lf 64327135043605) (lf 111060607123476) (lf 64327135043605) (lf 64327135043605)) (node (lf 3187075) (lf 1108000964973576234) (lf 3187075) (lf 3187075))) (node (node (lf 927837191354310794) (lf 981902377450422358) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825639465) (lf 8781532961585907662860) (lf 3825639465) (lf 3825639465)) (node (lf 6376087631) (lf 7748515301152875118618) (lf 6376087631) (lf 6376087631)) (node (lf 3309875) (lf 7748542345840383574084) (lf 3309875) (lf 3309875))) (node (node (lf 85835946946058649289785356) (lf 8043591149838238384156) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8523341871) (lf 747675606287958030) (lf 8523341871) (lf 8523341871)) (node (lf 69826572574767) (lf 7453367401470543560740) (lf 69826572574767) (lf 69826572574767)) (node (lf 3309929) (lf 9224480033421971603530) (lf 3309929) (lf 3309929))) (node (node (lf 11879653543) (lf 9298276019115222040654) (lf 11879653543) (lf 11879653543)) (node (lf 50033081294923) (lf 9224443971639603740686) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905775308983) (lf 9224254833649393369126) (lf 136905775308983) (lf 136905775308983)) (lf 810737553325326360))) (node (node (node (lf 13624254603) (lf 927840490224205876) (lf 13624254603) (lf 13624254603)) (node (lf 16174686353) (lf 7305604284502109274124) (lf 16174686353) (lf 16174686353)) (node (lf 12617996333166656897094) (lf 9076870022348193775636) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3490065) (lf 891820483057057842) (lf 3490065) (lf 3490065))) (node (node (lf 1243039680132481045) (lf 5829873768000938803216) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1531963) (lf 9224281840953506480140) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 9002920919765170602010) (lf 1876163) (lf 1876163)) (node (lf 3195205) (lf 137452107808836) (lf 3195205) (lf 3195205))) (node (node (lf 10551960982613844549658) (lf 8043591150937750011934) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 401441) (lf 1098956382188945422) (lf 401441) (lf 401441)) (node (lf 13577380161132323209264) (lf 7748542328248197529636) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3309943) (lf 135255903092846) (lf 3309943) (lf 3309943))) (node (node (lf 1342130966160048171) (lf 84671052791834) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 42336231399437) (lf 7453223277486374420500) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905708437688) (lf 9003056034351061729318) (lf 136905708437688) (lf 136905708437688)) (lf 900809546141335580))) (node (node (node (lf 95118293049483) (lf 1135007172595253302) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973625493) (lf 7231871351402665394188) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 747682203357724698) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 1126008766681628722) (lf 3490077) (lf 3490077))) (node (node (lf 14362787992) (lf 5829873772398985314328) (lf 14362787992) (lf 14362787992)) (node (lf 1126004373065261210) (lf 666610812995141646) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 66528037642313) (lf 747687700915863588) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342667) (lf 9002956972751445442630) (lf 3342667) (lf 3342667))) (node (node (lf 160531650773029) (lf 7822230229749414133804) (lf 160531650773029) (lf 160531650773029)) (node (lf 1459212463857270853) (lf 8781532962685419290638) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 68727597867093) (lf 137449960325156) (lf 68727597867093) (lf 68727597867093)) (lf 3506557)) (node (node (lf 96768634421388) (lf 111059332055082) (lf 96768634421388) (lf 96768634421388)) (node (lf 131405532717199) (lf 891794094777778196) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372081034555501134042) (lf 130849266090026) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 837759151492251678))) (node (node (node (lf 43433863667727) (lf 1080976071694614604) (lf 43433863667727) (lf 43433863667727)) (node (lf 65425170161715) (lf 1125976880844193804) (lf 65425170161715) (lf 65425170161715)) (node (lf 120410684874907) (lf 1071941381091835930) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162411) (lf 1099005860212703282) (lf 3162411) (lf 3162411))) (node (node (lf 1270046982769180699) (lf 6420178592157042720796) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16980091067) (lf 8559982882616152113166) (lf 16980091067) (lf 16980091067)) (node (lf 1117020815994978472) (lf 945846087204552740) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3391835) (lf 8781596046065551425610) (lf 3391835) (lf 3391835))) (node (node (lf 100617059377319) (lf 9150512901047276126260) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468220762757857351) (lf 9076707889463073259534) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9298276040563618513076) (lf 891803990382493734) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 837759150552727568)) (node (node (lf 91277957943849737030778894) (lf 5460875833932270125068) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728595) (lf 1098959680723894292) (lf 1728595) (lf 1728595)) (node (lf 69827243729007) (lf 13288128554) (lf 69827243729007) (lf 69827243729007)) (lf 954855490918711336)))) (node (node (node (node (lf 581671) (lf 810743601377476654) (lf 581671) (lf 581671)) (node (lf 3288670225) (lf 666609714020384780) (lf 3288670225) (lf 3288670225)) (node (lf 16443416787) (lf 9224281845351552991252) (lf 16443416787) (lf 16443416787)) (node (lf 3416479) (lf 1099005860212703274) (lf 3416479) (lf 3416479))) (node (node (lf 10035389090458612408334) (lf 1080983770423492698) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8120639513) (lf 8560181039900245147660) (lf 8120639513) (lf 8120639513)) (node (lf 8523604055) (lf 9076680874462378754074) (lf 8523604055) (lf 8523604055)) (node (lf 3408183) (lf 9002920942854914785348) (lf 3408183) (lf 3408183))) (node (node (lf 86322065875085) (lf 6641602572536254922782) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325087) (lf 91268994875406) (lf 12819325087) (lf 12819325087)) (node (lf 140203907735787) (lf 8781532974780047196196) (lf 140203907735787) (lf 140203907735787)) (node (lf 3408241) (lf 130855977467986) (lf 3408241) (lf 3408241))) (node (node (lf 15637749927) (lf 666609719321985036) (lf 15637749927) (lf 15637749927)) (node (lf 1486246156383649867) (lf 693635709294297108) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1117028513516011702) (lf 7748542329347709157414) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 954870333587488792))) (node (node (node (lf 909811796654784651) (lf 981883685752750132) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 168229171789875) (lf 9076491715581447454732) (lf 168229171789875) (lf 168229171789875)) (node (lf 14430134471) (lf 738675004102967322) (lf 14430134471) (lf 14430134471)) (node (lf 3326229) (lf 13153894450) (lf 3326229) (lf 3326229))) (node (node (lf 117110136316053) (lf 6641539514444890226704) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638576050203) (lf 9076743917160580661260) (lf 34638576050203) (lf 34638576050203)) (node (lf 1925283) (lf 9224317877447106904090) (lf 1925283) (lf 1925283)) (node (lf 3342661) (lf 9224471022924181962820) (lf 3342661) (lf 3342661))) (node (node (lf 12819095707) (lf 9371783745845017919518) (lf 12819095707) (lf 12819095707)) (node (lf 1564849) (lf 891790796242960398) (lf 1564849) (lf 1564849)) (node (lf 132507192074417) (lf 9076707901557701165092) (lf 132507192074417) (lf 132507192074417)) (node (lf 3506553) (lf 9224471046013926146158) (lf 3506553) (lf 3506553))) (node (node (lf 26941055131685) (lf 1125984577425514522) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980237) (lf 9002749779680795328532) (lf 13758980237) (lf 13758980237)) (node (lf 69827377979483) (lf 135251071254566) (lf 69827377979483) (lf 69827377979483)) (lf 954870333855924252))) (node (node (node (lf 774704907479523466) (lf 954870335869190202) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 134702859460773) (lf 91268860657676) (lf 134702859460773) (lf 134702859460773)) (node (lf 67626072694859) (lf 7453232287984164061210) (lf 67626072694859) (lf 67626072694859)) (node (lf 3522847) (lf 1071967769371164722) (lf 3522847) (lf 3522847))) (node (node (lf 1261056276323049492) (lf 6198817661073102192664) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 4094124085) (lf 7748299121773691174926) (lf 4094124085) (lf 4094124085)) (node (lf 1621361844068098120) (lf 7453232293481722200100) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3457359) (lf 9003056051943247773766) (lf 3457359) (lf 3457359))) (node (node (lf 125906229469349) (lf 9150395803058917769260) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840344261) (lf 7453376396575170412558) (lf 125907840344261) (lf 125907840344261)) (node (lf 1675407239156768852) (lf 9224480012531250675748) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3408255)) (node (node (lf 26941189349415) (lf 945863679390810145) (lf 26941189349415) (lf 26941189349415)) (node (lf 130855776895118) (lf 9932455956) (lf 130855776895118) (lf 130855776895118)) (node (lf 9298289549712696230074) (lf 891820483057057834) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 918823944785068062))) (node (node (node (lf 113809185431691) (lf 954876383787122766) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416639143) (lf 945832893065084940) (lf 12416639143) (lf 12416639143)) (node (lf 1794261) (lf 882790193923768346) (lf 1794261) (lf 1794261)) (node (lf 3309867) (lf 16778215474) (lf 3309867) (lf 3309867))) (node (node (lf 102815008792731) (lf 7895918118056491204636) (lf 102815008792731) (lf 102815008792731)) (node (lf 12684992669) (lf 9076491716680959082510) (lf 12684992669) (lf 12684992669)) (node (lf 7449960523) (lf 1098968476816850980) (lf 7449960523) (lf 7449960523)) (node (lf 3440993) (lf 8781695125257353756746) (lf 3440993) (lf 3440993))) (node (node (lf 100067236438178) (lf 9372062981116543303732) (lf 100067236438178) (lf 100067236438178)) (node (lf 117661167575234) (lf 8781596013080202592270) (lf 117661167575234) (lf 117661167575234)) (node (lf 9298276040562678857908) (lf 11140481062) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 954870333050617872)) (node (node (lf 105015105872015) (lf 639588115719241740) (lf 105015105872015) (lf 105015105872015)) (node (lf 185823505580115) (lf 7748515297854340235284) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204578889967) (lf 1126008766681628714) (lf 140204578889967) (lf 140204578889967)) (lf 1134999476013858856)))) (node (node (node (node (lf 13490266257) (lf 954870335063883822) (lf 13490266257) (lf 13490266257)) (node (lf 11879702697) (lf 8559955859918876213260) (lf 11879702697) (lf 11879702697)) (node (lf 134704470319253) (lf 9076743921558627172372) (lf 134704470319253) (lf 134704470319253)) (node (lf 3547567) (lf 16509747242) (lf 3547567) (lf 3547567))) (node (node (lf 11879456911) (lf 1144034163059310682) (lf 11879456911) (lf 11879456911)) (node (lf 16711622839) (lf 9076689873965052117004) (lf 16711622839) (lf 16711622839)) (node (lf 8523603999) (lf 8560181047596826542106) (lf 8523603999) (lf 8523603999)) (node (lf 3375425) (lf 8781596042767016542276) (lf 3375425) (lf 3375425))) (node (node (lf 10537361549) (lf 7600833264370896437278) (lf 10537361549) (lf 10537361549)) (node (lf 17114325175) (lf 78068681359374) (lf 17114325175) (lf 17114325175)) (node (lf 132507191861423) (lf 7453376408669798318116) (lf 132507191861423) (lf 132507191861423)) (node (lf 3506545) (lf 9224444009022999085138) (lf 3506545) (lf 3506545))) (node (node (lf 128105521160357) (lf 891789700690919436) (lf 128105521160357) (lf 128105521160357)) (node (lf 120410416439435) (lf 84672327663636) (lf 120410416439435) (lf 120410416439435)) (node (lf 113643749955258445950812216) (lf 9002920926362240368678) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 734173611149213724))) (node (node (node (lf 42334217805837) (lf 1135006073083625524) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638579221) (lf 7231862344203410636812) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973401685) (lf 7453223280784909303834) (lf 5973401685) (lf 5973401685)) (node (lf 3490073) (lf 1126007667169984562) (lf 3490073) (lf 3490073))) (node (node (lf 116560313385109) (lf 7600770206279531741200) (lf 116560313385109) (lf 116560313385109)) (node (lf 67623924949019) (lf 130851279847436) (lf 67623924949019) (lf 67623924949019)) (node (lf 16443580645) (lf 130852219371546) (lf 16443580645) (lf 16443580645)) (node (lf 3457353) (lf 111063962566726) (lf 3457353) (lf 3457353))) (node (node (lf 270367) (lf 8855392010868080934952) (lf 270367) (lf 270367)) (node (lf 104466222612656) (lf 1071934784022134798) (lf 104466222612656) (lf 104466222612656)) (node (lf 16577896691) (lf 9002956954059747770404) (lf 16577896691) (lf 16577896691)) (lf 3277179)) (node (node (lf 33538124898317) (lf 891802890870751265) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028197556295) (lf 7231871355800711905300) (lf 61028197556295) (lf 61028197556295)) (node (lf 69827243499579) (lf 9224443984833743274022) (lf 69827243499579) (lf 69827243499579)) (lf 1116982328255512604))) (node (node (node (lf 918828892453732493) (lf 1080966176089964602) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1098981675520925860) (lf 891789696731267084) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12765696389844702937114) (lf 9002758790178584969242) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260709) (lf 1044950569250865202) (lf 3260709) (lf 3260709))) (node (node (lf 1253525) (lf 6862900447727854010392) (lf 1253525) (lf 1253525)) (node (lf 4094074909) (lf 9224038647673139658766) (lf 4094074909) (lf 4094074909)) (node (lf 136904835899561) (lf 8781397866791225835556) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227987) (lf 135253218738246) (lf 3227987) (lf 3227987))) (node (node (lf 1026919682362613922) (lf 8043618180232095678508) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1026932878649893058) (lf 8781541969884674048014) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 139104933028083) (lf 909818389160345638) (lf 139104933028083) (lf 139104933028083)) (lf 3539327)) (node (node (lf 25841409253391) (lf 13288611910) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465225) (lf 1125981278890704916) (lf 5436465225) (lf 5436465225)) (node (lf 1711438235534573628) (lf 13153894442) (lf 1711438235534573628) (lf 1711438235534573628)) (lf 954870333990141982))) (node (node (node (lf 96217938911371) (lf 1144027568137027662) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802505322663) (lf 1098955282677383180) (lf 135802505322663) (lf 135802505322663)) (node (lf 1745101) (lf 1044919782925025306) (lf 1745101) (lf 1745101)) (node (lf 3359023) (lf 7453376426261984362564) (lf 3359023) (lf 3359023))) (node (node (lf 120409073901723) (lf 6346436651858344083484) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 738668407570071566) (lf 1564735) (lf 1564735)) (node (lf 7181262891) (lf 891802890870865956) (lf 7181262891) (lf 7181262891)) (node (lf 3539297) (lf 134153975529546) (lf 3539297) (lf 3539297))) (node (node (lf 57727112241189) (lf 9298140900131284402234) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532535098593321030) (lf 127552879132686) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1684415537923154006) (lf 1125991174495420454) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 734172511369134104)) (node (node (lf 855780697969049742) (lf 7453124193896525578252) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1089990970819895490) (lf 7748524305053594992660) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1148555360443678910) (lf 1071967769371164714) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 837764099630121004)))) (node (node (node (node (lf 13423149200) (lf 819754099167117364) (lf 13423149200) (lf 13423149200)) (node (lf 11879686289) (lf 9224038646573628030988) (lf 11879686289) (lf 11879686289)) (node (lf 134704470204565) (lf 130851816718356) (lf 134704470204565) (lf 134704470204565)) (node (lf 3293453) (lf 1126030756914511914) (lf 3293453) (lf 3293453))) (node (node (lf 29139004497941) (lf 5829855753602429288464) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416524441) (lf 111060070252556) (lf 12416524441) (lf 12416524441)) (node (lf 12987084340326780502048) (lf 9076689881661633511450) (lf 12987084340326780502048) (lf 12987084340326780502048)) (node (lf 3506497) (lf 9224416979728653418564) (lf 3506497) (lf 3506497))) (node (node (lf 12684861589) (lf 7379481342685233922078) (lf 12684861589) (lf 12684861589)) (node (lf 516157) (lf 945833992576647182) (lf 516157) (lf 516157)) (node (lf 1080995317913600174) (lf 8781541981979301953572) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3342709) (lf 134155988795496) (lf 3342709) (lf 3342709))) (node (node (lf 8560118009301034123428) (lf 891794098737430548) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8634058123378647646346) (lf 738671705568083988) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136905775456441) (lf 8781596026274342125606) (lf 136905775456441) (lf 136905775456441)) (lf 783715955829489692))) (node (node (node (lf 1207006484530167821) (lf 954870335600754742) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 64324987412501) (lf 90169349013516) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901717) (lf 8781388854094412939290) (lf 8120901717) (lf 8120901717)) (node (lf 3375389) (lf 13288128562) (lf 3375389) (lf 3375389))) (node (node (lf 14429905049) (lf 9297870661063897497616) (lf 14429905049) (lf 14429905049)) (node (lf 138001394393243) (lf 9003083041655174840332) (lf 138001394393243) (lf 138001394393243)) (node (lf 16443547813) (lf 9224443978236673507354) (lf 16443547813) (lf 16443547813)) (node (lf 3195211) (lf 9224281872839343685702) (lf 3195211) (lf 3195211))) (node (node (lf 1351843) (lf 6862999537914772619308) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 7305793436785970806798) (lf 1728707) (lf 1728707)) (node (lf 16577880275) (lf 9224416962136467374116) (lf 16577880275) (lf 16577880275)) (lf 3391869)) (node (node (lf 97318390243469) (lf 91262820859937) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 8781397857995132813332) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140204713140411) (lf 111055640870954) (lf 140204713140411) (lf 140204713140411)) (lf 878296495940796446))) (node (node (node (lf 43432789811215) (lf 1144016570873266234) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 9395585036) (lf 1499191) (lf 1499191)) (node (lf 16846119115) (lf 882790193923702810) (lf 16846119115) (lf 16846119115)) (node (lf 3326247) (lf 1108000964973576242) (lf 3326247) (lf 3326247))) (node (node (lf 32437673631771) (lf 7822194189957278826520) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107741) (lf 693632411296284686) (lf 8389107741) (lf 8389107741)) (node (lf 136904835670185) (lf 90163309264932) (lf 136904835670185) (lf 136904835670185)) (node (lf 3424597) (lf 9224471024023693590598) (lf 3424597) (lf 3424597))) (node (node (lf 3154452519) (lf 8043618181331607306286) (lf 3154452519) (lf 3154452519)) (node (lf 47834058006599) (lf 8560199055398266290190) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905641074869) (lf 1071947978161602598) (lf 136905641074869) (lf 136905641074869)) (lf 734173610343907344)) (node (node (lf 61026049810447) (lf 1071967770646528074) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436448785) (lf 945837291111596052) (lf 5436448785) (lf 5436448785)) (node (lf 16980598973) (lf 1126007667169984554) (lf 16980598973) (lf 16980598973)) (lf 774711505823563816))) (node (node (node (lf 783713206245908618) (lf 1080980471888609364) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1515577) (lf 7453367388276404027404) (lf 1515577) (lf 1515577)) (node (lf 1679517) (lf 1107970178647736346) (lf 1679517) (lf 1679517)) (node (lf 3162419) (lf 8781541999571487998020) (lf 3162419) (lf 3162419))) (node (node (lf 981886983818403978) (lf 7600833263271384809500) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8523341883) (lf 90169483231246) (lf 8523341883) (lf 8523341883)) (node (lf 137454927306954) (lf 1071946878650040356) (lf 137454927306954) (lf 137454927306954)) (node (lf 3260771) (lf 9076870052035007725642) (lf 3260771) (lf 3260771))) (node (node (lf 97318121824421) (lf 9150539933640156676168) (lf 97318121824421) (lf 97318121824421)) (node (lf 15638012103) (lf 135249460641806) (lf 15638012103) (lf 15638012103)) (node (lf 140204444672243) (lf 107763280150566) (lf 140204444672243) (lf 140204444672243)) (lf 774708756306296856)) (node (node (lf 1071961176664227982) (lf 8781289767206029213708) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610195) (lf 9002902902068126203924) (lf 64327403610195) (lf 64327403610195)) (node (lf 1056895) (lf 1044950569250865194) (lf 1056895) (lf 1056895)) (lf 954870334929666092))))) (node (node (node (node (node (lf 13020446858) (lf 1116987276527599660) (lf 13020446858) (lf 13020446858)) (node (lf 7583703087) (lf 6051198665889813790732) (lf 7583703087) (lf 7583703087)) (node (lf 12544308436063486623764) (lf 8781559987581718446100) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3252619) (lf 1126015363751493674) (lf 3252619) (lf 3252619))) (node (node (lf 1187857) (lf 981902379597906006) (lf 1187857) (lf 1187857)) (node (lf 8120639541) (lf 9076680866765797359628) (lf 8120639541) (lf 8120639541)) (node (lf 8523604059) (lf 107762474844186) (lf 8523604059) (lf 8523604059)) (node (lf 3326259) (lf 8560199085085080240196) (lf 3326259) (lf 3326259))) (node (node (lf 10478020867438799962132) (lf 8043618171436002656284) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8523341855) (lf 747675606824828942) (lf 8523341855) (lf 8523341855)) (node (lf 62129856700463) (lf 7748515306650433257508) (lf 62129856700463) (lf 62129856700463)) (node (lf 3211631) (lf 127557442535506) (lf 3211631) (lf 3211631))) (node (node (lf 128104984289447) (lf 9150666041026793046100) (lf 128104984289447) (lf 128104984289447)) (node (lf 58829174317131) (lf 9224470993237368012814) (lf 58829174317131) (lf 58829174317131)) (node (lf 140204310192311) (lf 7453376409769309945894) (lf 140204310192311) (lf 140204310192311)) (lf 837759151089598488))) (node (node (node (lf 10403045515) (lf 954862087988478004) (lf 10403045515) (lf 10403045515)) (node (lf 32439284441139) (lf 7748326142271943819276) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104422856315822162) (lf 9224443974938138624020) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3178773) (lf 909834881834975282) (lf 3178773) (lf 3178773))) (node (node (lf 1243039680132513813) (lf 6198817656675055681552) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 33539064487979) (lf 8560235083095773691916) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 115459056353306) (lf 1876131) (lf 1876131)) (node (lf 3227973) (lf 9003083072441500418116) (lf 3227973) (lf 3227973))) (node (node (lf 86441664369572614550798350) (lf 7379535385880762466334) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 96718788214909369626001440) (lf 1107963581577904142) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 13577380161132323012656) (lf 111061680865316) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3408249) (lf 137454926381166) (lf 3408249) (lf 3408249))) (node (node (lf 1342130966965354539) (lf 891797393312587802) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 44535388872717) (lf 7748371182666264117268) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905708339384) (lf 9224416963235979001894) (lf 136905708339384) (lf 136905708339384)) (lf 918823944650850332))) (node (node (node (lf 95118293082253) (lf 918836589504331834) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702591025317) (lf 7305658327697637818380) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232909905995) (lf 747682203894595610) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522845) (lf 945866977925742642) (lf 3522845) (lf 3522845))) (node (node (lf 117659959279768) (lf 6346382606463792283672) (lf 117659959279768) (lf 117659959279768)) (node (lf 137451571470490) (lf 666610813532012558) (lf 137451571470490) (lf 137451571470490)) (node (lf 66528037642281) (lf 747687701452734500) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490125) (lf 9076743949046417866822) (lf 3490125) (lf 3490125))) (node (node (lf 160532187643941) (lf 7896017206044386557996) (lf 160532187643941) (lf 160532187643941)) (node (lf 178125984563269) (lf 9002893891570336563214) (lf 178125984563269) (lf 178125984563269)) (node (lf 68727597867061) (lf 9003083054849314373668) (lf 68727597867061) (lf 68727597867061)) (lf 3539325)) (node (node (lf 103365905588364) (lf 344097) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405532684431) (lf 909808493555695636) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372081034555501134010) (lf 134148203626538) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 878304192522305566))) (node (node (node (lf 9961593105864873607183) (lf 1117004868713644108) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 65424633258023) (lf 882782497342373900) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855771) (lf 1098962979258712090) (lf 138003407855771) (lf 138003407855771)) (node (lf 3195179) (lf 1126027458379579442) (lf 3195179) (lf 3195179))) (node (node (lf 1270064576834273307) (lf 6641539521041959993372) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685058221) (lf 84671925010446) (lf 12685058221) (lf 12685058221)) (node (lf 1117024664621220008) (lf 1044925280483098660) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3318163) (lf 9076743951245441122378) (lf 3318163) (lf 3318163))) (node (node (lf 819750800968704162) (lf 9298086853637220974644) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 118211393167559) (lf 9224281842053018107918) (lf 118211393167559) (lf 118211393167559)) (node (lf 9298276040563618382004) (lf 909818389160411174) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 878304191582781456)) (node (node (lf 97318524477583) (lf 5682236762817187397644) (lf 97318524477583) (lf 97318524477583)) (node (lf 50033618231379) (lf 1125981278890770452) (lf 50033618231379) (lf 50033618231379)) (node (lf 115457138711704186634616894) (lf 1071965570347876394) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 954870334661230632)))) (node (node (node (node (lf 144040721170446) (lf 837765199141748782) (lf 144040721170446) (lf 144040721170446)) (node (lf 7583703081) (lf 7305577262904345001996) (lf 7583703081) (lf 7583703081)) (node (lf 14295916693) (lf 115458653700116) (lf 14295916693) (lf 14295916693)) (node (lf 3449251) (lf 1126027458379579434) (lf 3449251) (lf 3449251))) (node (node (lf 10035389090458612408332) (lf 1117012565295038554) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12416639157) (lf 108861046964236) (lf 12416639157) (lf 12416639157)) (node (lf 6376054815) (lf 9224254827052323602458) (lf 6376054815) (lf 6376054815)) (node (lf 3506487) (lf 9076707919149887209540) (lf 3506487) (lf 3506487))) (node (node (lf 103914386186389) (lf 6862963501421172195358) (lf 103914386186389) (lf 103914386186389)) (node (lf 17114325179) (lf 8781397854696597929998) (lf 17114325179) (lf 17114325179)) (node (lf 132507192090831) (lf 9002893903664964468772) (lf 132507192090831) (lf 132507192090831)) (node (lf 3441009) (lf 134154512400466) (lf 3441009) (lf 3441009))) (node (node (lf 11879653541) (lf 693631310643806220) (lf 11879653541) (lf 11879653541)) (node (lf 1486246157188956235) (lf 693635709831168020) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1144050111280234678) (lf 8560199068592405823526) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 981874339165716504))) (node (node (node (lf 1155085) (lf 981891933230809140) (lf 1155085) (lf 1155085)) (node (lf 168229171806259) (lf 9224065668171392303116) (lf 168229171806259) (lf 168229171806259)) (node (lf 16577650899) (lf 738675004639838234) (lf 16577650899) (lf 16577650899)) (node (lf 3375385) (lf 1071964470836232242) (lf 3375385) (lf 3375385))) (node (node (lf 98966516727957) (lf 6862900443329807499280) (lf 98966516727957) (lf 98966516727957)) (node (lf 67624193450027) (lf 9224317869750525509644) (lf 67624193450027) (lf 67624193450027)) (node (lf 1990851) (lf 127553684439066) (lf 1990851) (lf 1990851)) (node (lf 3211591) (lf 9224480030123436720196) (lf 3211591) (lf 3211591))) (node (node (lf 105014032031887) (lf 9371927861033094037534) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548473) (lf 909805195020877838) (lf 1548473) (lf 1548473)) (node (lf 16175186096) (lf 9224281854147646013476) (lf 16175186096) (lf 16175186096)) (lf 3187075)) (node (node (lf 26941055131661) (lf 1125984577896005658) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758931085) (lf 9224110708565712601108) (lf 13758931085) (lf 13758931085)) (node (lf 69827377979451) (lf 137450094542886) (lf 69827377979451) (lf 69827377979451)) (lf 963859940924637212))) (node (node (node (lf 918820095555379338) (lf 963872585778118714) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 134702859460757) (lf 8781397853597086302220) (lf 134702859460757) (lf 134702859460757)) (node (lf 50033349713947) (lf 7748380193164053757978) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178789) (lf 1098989367538040882) (lf 3178789) (lf 3178789))) (node (node (lf 10330573028833030774804) (lf 6346391613663047041048) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4094124077) (lf 81373390077966) (lf 4094124077) (lf 4094124077)) (node (lf 1621361844068098088) (lf 7748380198661611896868) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3539279) (lf 9224416980828165046342) (lf 3539279) (lf 3539279))) (node (node (lf 125906229502117) (lf 9297969755648862617644) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377215173) (lf 7748524301755060109326) (lf 125908377215173) (lf 125908377215173)) (node (lf 1675407239156768820) (lf 91262820892710) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3441023)) (node (node (lf 26941189349391) (lf 1098986069003108385) (lf 26941189349391) (lf 26941189349391)) (node (lf 130855776862350) (lf 1071938082556952596) (lf 130855776862350) (lf 130855776862350)) (node (lf 9372076526007534436538) (lf 909834881834975274) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 918841536971112478))) (node (node (node (lf 96217938927759) (lf 963883583041880142) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802102669479) (lf 1044912086343630860) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794253) (lf 891797393312727066) (lf 1794253) (lf 1794253)) (node (lf 3326251) (lf 1126030756914511922) (lf 3326251) (lf 3326251))) (node (node (lf 102814874558603) (lf 8855148809891132719132) (lf 102814874558603) (lf 102814874558603)) (node (lf 16980091053) (lf 9224065669270903930894) (lf 16980091053) (lf 16980091053)) (node (lf 7449960491) (lf 1107975676205809700) (lf 7449960491) (lf 7449960491)) (node (lf 3473761) (lf 9076843030437243453514) (lf 3473761) (lf 3473761))) (node (node (lf 1384489) (lf 8043618185729653817398) (lf 1384489) (lf 1384489)) (node (lf 117661570228418) (lf 9002956941965119864846) (lf 117661570228418) (lf 117661570228418)) (node (lf 2023543) (lf 1071947978161668134) (lf 2023543) (lf 2023543)) (lf 981874338628845584)) (node (node (lf 131404458746023) (lf 639588116256112652) (lf 131404458746023) (lf 131404458746023)) (node (lf 185823505596499) (lf 8560172037099036901396) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204578824383) (lf 945866977925742634) (lf 140204578824383) (lf 140204578824383)) (lf 783720904101576748)))) (node (node (node (node (lf 13490266265) (lf 981880387217866798) (lf 13490266265) (lf 13490266265)) (node (lf 11879702673) (lf 81373255860236) (lf 11879702673) (lf 11879702673)) (node (lf 16443416773) (lf 9224317874148572020756) (lf 16443416773) (lf 16443416773)) (node (lf 3358983) (lf 16778215466) (lf 3358983) (lf 3358983))) (node (node (lf 11879456909) (lf 1135039058432458864) (lf 11879456909) (lf 11879456909)) (node (lf 12416622761) (lf 9224263826554996965388) (lf 12416622761) (lf 12416622761)) (node (lf 778273) (lf 108861986488346) (lf 778273) (lf 778273)) (node (lf 3408193) (lf 9224317900536851087428) (lf 3408193) (lf 3408193))) (node (node (lf 12684861595) (lf 7822194193255813709854) (lf 12684861595) (lf 12684861595)) (node (lf 12819226783) (lf 882783596853936142) (lf 12819226783) (lf 12819226783)) (node (lf 140203773255855) (lf 7748524313849688014884) (lf 140203773255855) (lf 140203773255855)) (node (lf 3178869) (lf 9076897078030818508882) (lf 3178869) (lf 3178869))) (node (node (lf 15637749925) (lf 9396297740) (lf 15637749925) (lf 15637749925)) (node (lf 8634058124478226456770) (lf 9002704743684521541652) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 113643749955258445145505848) (lf 9076707902657212792870) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 878288799225069596))) (node (node (node (lf 1206988891270283277) (lf 1144013272338382900) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 33538661834789) (lf 7305649320498383061004) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973401673) (lf 7748371185964799000602) (lf 5973401673) (lf 5973401673)) (node (lf 3244315) (lf 909835981346619442) (lf 3244315) (lf 3244315))) (node (node (lf 116560313417877) (lf 7822131135164449013776) (lf 116560313417877) (lf 116560313417877)) (node (lf 67623924883483) (lf 134149814779916) (lf 67623924883483) (lf 67623924883483)) (node (lf 15638241477) (lf 134150754304026) (lf 15638241477) (lf 15638241477)) (node (lf 3490121) (lf 8781560015069509140550) (lf 3490121) (lf 3490121))) (node (node (lf 270365) (lf 9150539916047970631720) (lf 270365) (lf 270365)) (node (lf 1614019) (lf 1098956382189010958) (lf 1614019) (lf 1614019)) (node (lf 16846332147) (lf 9076743930354720194596) (lf 16846332147) (lf 16846332147)) (lf 3309947)) (node (node (lf 26941055082509) (lf 891802894830452772) (lf 26941055082509) (lf 26941055082509)) (node (lf 43435743043599) (lf 7453232284685629177876) (lf 43435743043599) (lf 43435743043599)) (node (lf 13946297033705294348346) (lf 9224480013630762303526) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 1134996726765027356))) (node (node (node (lf 1171471) (lf 1080971125435793466) (lf 1171471) (lf 1171471)) (node (lf 1098981675520925844) (lf 909804095509184524) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14698569931) (lf 9076545766473557393434) (lf 14698569931) (lf 14698569931)) (node (lf 3309861) (lf 14093533234) (lf 3309861) (lf 3309861))) (node (node (lf 1515673) (lf 8855148807692109463576) (lf 1515673) (lf 1515673)) (node (lf 8389107765) (lf 6051225688587089690638) (lf 8389107765) (lf 8389107765)) (node (lf 136905372803273) (lf 9002758795676143108132) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277139) (lf 137452242026566) (lf 3277139) (lf 3277139))) (node (node (lf 1026919682631049378) (lf 9150539918246993887276) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026937276696404162) (lf 9076689875064563744782) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 139104664576213) (lf 945847186716180518) (lf 139104664576213) (lf 139104664576213)) (lf 734170311808974864)) (node (node (lf 61026049810471) (lf 1107994368642302022) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965263) (lf 882786895388885012) (lf 7583965263) (lf 7583965263)) (node (lf 1711438235534524476) (lf 1071964470836232234) (lf 1711438235534524476) (lf 1711438235534524476)) (lf 981874339568369694))) (node (node (node (lf 113810124955787) (lf 963886881576763476) (lf 113810124955787) (lf 113810124955787)) (node (lf 16577454263) (lf 1107962482066341900) (lf 16577454263) (lf 16577454263)) (node (lf 2072789) (lf 10335174682) (lf 2072789) (lf 2072789)) (node (lf 3457327) (lf 7748524331441874059332) (lf 3457327) (lf 3457327))) (node (node (lf 837756402579759242) (lf 6641602571436743295004) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4228341815) (lf 7305649321597894688782) (lf 4228341815) (lf 4228341815)) (node (lf 16846282987) (lf 909817289648783396) (lf 16846282987) (lf 16846282987)) (node (lf 3162467) (lf 135253487173706) (lf 3162467) (lf 3162467))) (node (node (lf 10920724719606218145828) (lf 9371927876426256826426) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12101532535098593321028) (lf 8781695092272004923406) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1684415537923153974) (lf 7453367402570055188518) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 878287699444989976)) (node (node (lf 1071961176731410598) (lf 7748272099076415275020) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1089990970954113218) (lf 8560181044298291658772) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140204511772862) (lf 1098989367538040874) (lf 140204511772862) (lf 140204511772862)) (lf 918828892922937388)))) (node (node (node (node (lf 13423149208) (lf 837768497676632116) (lf 13423149208) (lf 13423149208)) (node (lf 16174686381) (lf 6051225687487578062860) (lf 16174686381) (lf 16174686381)) (node (lf 1098995421161226388) (lf 134150351650836) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326221) (lf 1108019656671526954) (lf 3326221) (lf 3326221))) (node (node (lf 46731190542357) (lf 6346364587667236257808) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622825) (lf 8781559983183671934988) (lf 16711622825) (lf 16711622825)) (node (lf 2900074) (lf 9224263834251578359834) (lf 2900074) (lf 2900074)) (node (lf 3522881) (lf 130855037943876) (lf 3522881) (lf 3522881))) (node (node (lf 12684861581) (lf 7527055295275178770462) (lf 12684861581) (lf 12684861581)) (node (lf 516129) (lf 1044913185855193102) (lf 516129) (lf 516129)) (node (lf 1144045712696787118) (lf 9002902910864219226148) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3211639) (lf 137454523727976) (lf 3211639) (lf 3211639))) (node (node (lf 32438747504683) (lf 945837291111456788) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478159274122) (lf 738671706104954900) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905641238713) (lf 9002956955159259398182) (lf 136905641238713) (lf 136905641238713)) (lf 810737553593761820))) (node (node (node (lf 86321394720907) (lf 963877534855512118) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987297813) (lf 9002749775282748817420) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385241) (lf 9002749782979330211866) (lf 5973385241) (lf 5973385241)) (node (lf 3391773) (lf 1071965570347876402) (lf 3391773) (lf 3391773))) (node (node (lf 14429905055) (lf 6641602564839673528336) (lf 14429905055) (lf 14429905055)) (node (lf 138001528610971) (lf 9224443970540092112908) (lf 138001528610971) (lf 138001528610971)) (node (lf 15369543845) (lf 9076897047244492931098) (lf 15369543845) (lf 15369543845)) (node (lf 3244363) (lf 8560235114981610897478) (lf 3244363) (lf 3244363))) (node (node (lf 1368227) (lf 7379508371979579588652) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 7453367389375915655182) (lf 1613893) (lf 1613893)) (node (lf 16846315731) (lf 130852890460196) (lf 16846315731) (lf 16846315731)) (lf 3416479)) (node (node (lf 103915460010125) (lf 91268122558502) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929432590) (lf 9002758786880050085908) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140204578857179) (lf 115454224252970) (lf 140204578857179) (lf 140204578857179)) (lf 783715955963707422))) (node (node (node (lf 43433863553039) (lf 981894680869027912) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772796967) (lf 1071933684510441484) (lf 31339772796967) (lf 31339772796967)) (node (lf 14698504347) (lf 891797393312661530) (lf 14698504347) (lf 14698504347)) (node (lf 3424553) (lf 1126015363751493682) (lf 3424553) (lf 3424553))) (node (node (lf 50029859676187) (lf 8043618169236979400728) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107381) (lf 7231817309306648477710) (lf 12685107381) (lf 12685107381)) (node (lf 1117024664621449416) (lf 882795691481841700) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3359063) (lf 9224480031222948347974) (lf 3359063) (lf 3359063))) (node (node (lf 3691323431) (lf 8043618184630142189620) (lf 3691323431) (lf 3691323431)) (node (lf 5302198343) (lf 111060204470286) (lf 5302198343) (lf 5302198343)) (node (lf 139104664461525) (lf 1107976775717437478) (lf 139104664461525) (lf 139104664461525)) (lf 878288798419763216)) (node (node (lf 61026049777679) (lf 14093533217) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965257) (lf 1044916484390141972) (lf 7583965257) (lf 7583965257)) (node (lf 16980549821) (lf 909835981346619434) (lf 16980549821) (lf 16980549821)) (lf 810740302842593320))) (node (node (node (lf 927828394321764490) (lf 1117009268907638868) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825655849) (lf 7748515293456293724172) (lf 3825655849) (lf 3825655849)) (node (lf 2072733) (lf 1125984577425653786) (lf 2072733) (lf 2072733)) (node (lf 3195187) (lf 9002902928456405270596) (lf 3195187) (lf 3195187))) (node (node (lf 981886983952621706) (lf 9297933718055750565916) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228309039) (lf 8781388847497343172622) (lf 4228309039) (lf 4228309039)) (node (lf 1957999) (lf 1107975676205875236) (lf 1957999) (lf 1957999)) (node (lf 3309923) (lf 9224444004624952574026) (lf 3309923) (lf 3309923))) (node (node (lf 101716168335525) (lf 9150539935839179931724) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638012101) (lf 137448483930126) (lf 15638012101) (lf 15638012101)) (node (lf 136905775538391) (lf 8781532975879558823974) (lf 136905775538391) (lf 136905775538391)) (lf 878296495538143256)) (node (node (lf 1450033) (lf 9002650696090946486284) (lf 1450033) (lf 1450033)) (node (lf 64327135158341) (lf 9076689878363098628116) (lf 64327135158341) (lf 64327135158341)) (node (lf 1056893) (lf 14093533226) (lf 1056893) (lf 1056893)) (lf 963864889196724268))))) (node (node (node (node (node (lf 319503) (lf 1135001675037114412) (lf 319503) (lf 319503)) (node (lf 3288703017) (lf 6124985642184786214924) (lf 3288703017) (lf 3288703017)) (node (lf 12544308436063486509076) (lf 9002920916466635718676) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3318163) (lf 15570108458) (lf 3318163) (lf 3318163))) (node (node (lf 10035244966473436872716) (lf 1135024764781297750) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 3825541145) (lf 7453376395475658784780) (lf 3825541145) (lf 3825541145)) (node (lf 6376087583) (lf 8781532969282489057306) (lf 6376087583) (lf 6376087583)) (node (lf 3424565) (lf 111063828348996) (lf 3424565) (lf 3424565))) (node (node (lf 10478020867438799962124) (lf 9371783744745506291740) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819325111) (lf 7453232281387094294542) (lf 12819325111) (lf 12819325111)) (node (lf 69826438094895) (lf 8560172045895129923620) (lf 69826438094895) (lf 69826438094895)) (node (lf 3244399) (lf 8781695129655400267858) (lf 3244399) (lf 3244399))) (node (node (lf 12416524455) (lf 9372026973210245202010) (lf 12416524455) (lf 12416524455)) (node (lf 58829979623499) (lf 9224480000436622770190) (lf 58829979623499) (lf 58829979623499)) (node (lf 1144050661371822294) (lf 108862791794726) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 878304192119652376))) (node (node (node (lf 13624270987) (lf 954870335466537012) (lf 13624270987) (lf 13624270987)) (node (lf 1378133375436881971) (lf 84671790792716) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 12618104422856315822150) (lf 9224470996535902896148) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 3277077) (lf 945863679390810162) (lf 3277077) (lf 3277077))) (node (node (lf 99516339658901) (lf 6346391609265000529936) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638576115755) (lf 115458116829196) (lf 34638576115755) (lf 34638576115755)) (node (lf 1990891) (lf 8781596019677272358938) (lf 1990891) (lf 1990891)) (node (lf 3260741) (lf 9076870048736472842308) (lf 3260741) (lf 3260741))) (node (node (lf 10551960982613844549646) (lf 7527109338470707314718) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1564861) (lf 1125977980355821582) (lf 1564861) (lf 1564861)) (node (lf 111225898279995991730552880) (lf 8781559996377811468324) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3424633) (lf 135256305746036) (lf 3424633) (lf 3424633))) (node (node (lf 1342130966965370923) (lf 891797397272313882) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1495239061920055308) (lf 90169885884436) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 136905574121656) (lf 130853024677926) (lf 136905574121656) (lf 136905574121656)) (lf 927831143905607708))) (node (node (node (lf 112710479126669) (lf 927843788759089210) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702591025301) (lf 7748380185467472363532) (lf 134702591025301) (lf 134702591025301)) (node (lf 67626341195859) (lf 7231871359099246788634) (lf 67626341195859) (lf 67626341195859)) (node (lf 3359007) (lf 1044946171204288562) (lf 3359007) (lf 3359007))) (node (node (lf 14362787998) (lf 6420169582758764707864) (lf 14362787998) (lf 14362787998)) (node (lf 137451705688218) (lf 7305577264003856629774) (lf 137451705688218) (lf 137451705688218)) (node (lf 62129453998121) (lf 7231871364596804927524) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359055) (lf 9224317901636362715206) (lf 3359055) (lf 3359055))) (node (node (lf 160532187676709) (lf 8043591158634331406380) (lf 160532187676709) (lf 160532187676709)) (node (lf 178126521434181) (lf 9076680867865308987406) (lf 178126521434181) (lf 178126521434181)) (node (lf 66528305913909) (lf 9224443983734231646244) (lf 66528305913909) (lf 66528305913909)) (lf 3359103)) (node (node (lf 103365704188044) (lf 108856349179937) (lf 103365704188044) (lf 103365704188044)) (node (lf 130855776895174) (lf 945837291111530516) (lf 130855776895174) (lf 130855776895174)) (node (lf 9372081034555501002938) (lf 135247849472042) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 900809546275553310))) (node (node (node (lf 87420906365067) (lf 1135019267223158860) (lf 87420906365067) (lf 87420906365067)) (node (lf 65425170161703) (lf 891789696731332620) (lf 65425170161703) (lf 65425170161703)) (node (lf 138003407790235) (lf 1107970178647670810) (lf 138003407790235) (lf 138003407790235)) (node (lf 3244331) (lf 15972810802) (lf 3244331) (lf 3244331))) (node (node (lf 1270064576834289691) (lf 7379409283991684235292) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685058205) (lf 8781343811501069385742) (lf 12685058205) (lf 12685058205)) (node (lf 1925227) (lf 11006197796) (lf 1925227) (lf 1925227)) (node (lf 3375457) (lf 9224317903835385970762) (lf 3375457) (lf 3375457))) (node (node (lf 95668787273890) (lf 9150539922645040398388) (lf 95668787273890) (lf 95668787273890)) (node (lf 963883583378350274) (lf 8560235084195285319694) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 9150688575524852891828) (lf 945847186716246054) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 918823943845543952)) (node (node (lf 131403519221927) (lf 6051171644292049518604) (lf 131403519221927) (lf 131403519221927)) (node (lf 1522266157846528083) (lf 7305793440084505690132) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 115457138711704186097745982) (lf 1098987168514752554) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 981877088682983464)))) (node (node (node (node (lf 11342651537) (lf 918829992434565166) (lf 11342651537) (lf 11342651537)) (node (lf 7583703057) (lf 7453151215494289850380) (lf 7583703057) (lf 7583703057)) (node (lf 134704470319301) (lf 8781596016378737475604) (lf 134704470319301) (lf 134704470319301)) (node (lf 3482023) (lf 15972810794) (lf 3482023) (lf 3482023))) (node (node (lf 9731956877) (lf 1117012567442522202) (lf 9731956877) (lf 9731956877)) (node (lf 12416639145) (lf 8781541968785162420236) (lf 12416639145) (lf 12416639145)) (node (lf 8523604047) (lf 7453376403172240179226) (lf 8523604047) (lf 8523604047)) (node (lf 3359035) (lf 9224281871739832057924) (lf 3359035) (lf 3359035))) (node (node (lf 10537361557) (lf 7379472335485979164702) (lf 10537361557) (lf 10537361557)) (node (lf 12819292335) (lf 9002758783581515202574) (lf 12819292335) (lf 12819292335)) (node (lf 140203907735759) (lf 9076680879959936892964) (lf 140203907735759) (lf 140203907735759)) (node (lf 3457393) (lf 135254024044626) (lf 3457393) (lf 3457393))) (node (node (lf 128104984289445) (lf 882782497342234636) (lf 128104984289445) (lf 128104984289445)) (node (lf 1486246157188972619) (lf 7305604288900155785236) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 2039929) (lf 111061815083046) (lf 2039929) (lf 2039929)) (lf 981891931351760920))) (node (node (node (lf 24740957921293) (lf 1080962877555081268) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482805) (lf 738667307521572876) (lf 1482805) (lf 1482805)) (node (lf 16577650887) (lf 7231862351899992031258) (lf 16577650887) (lf 16577650887)) (node (lf 3408153) (lf 1098986069003108402) (lf 3408153) (lf 3408153))) (node (node (lf 116558702772373) (lf 7379409277394614468624) (lf 116558702772373) (lf 116558702772373)) (node (lf 32439015923739) (lf 127552744914956) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990819) (lf 8781695098869074690074) (lf 1990819) (lf 1990819)) (node (lf 3293511) (lf 7748542346939895201862) (lf 3293511) (lf 3293511))) (node (node (lf 12819095695) (lf 6641602578033813061672) (lf 12819095695) (lf 12819095695)) (node (lf 1548465) (lf 945833992576712718) (lf 1548465) (lf 1548465)) (node (lf 132507124957360) (lf 115459727441956) (lf 132507124957360) (lf 132507124957360)) (lf 3219847)) (node (node (lf 33538124898341) (lf 90163309215777) (lf 33538124898341) (lf 33538124898341)) (node (lf 112713499443340) (lf 747678904822841364) (lf 112713499443340) (lf 112713499443340)) (node (lf 68727732002875) (lf 9003083055948826001446) (lf 68727732002875) (lf 68727732002875)) (lf 981874339434151964))) (node (node (node (lf 918828891648401546) (lf 981886984287633466) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322458773) (lf 76969169731596) (lf 134702322458773) (lf 134702322458773)) (node (lf 67626072694811) (lf 91269800181786) (lf 67626072694811) (lf 67626072694811)) (node (lf 3195173) (lf 1107996566926999602) (lf 3195173) (lf 3195173))) (node (node (lf 1261056277933719577) (lf 6420178589958019465240) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 4094124061) (lf 8781316789903305113614) (lf 4094124061) (lf 4094124061)) (node (lf 1621361843598065704) (lf 8560036937906308562980) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3162451) (lf 130855172161606) (lf 3162451) (lf 3162451))) (node (node (lf 810742502202319010) (lf 9371756731943835041836) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 125908377247941) (lf 8560181040999756775438) (lf 125908377247941) (lf 125908377247941)) (node (lf 1675405039931916340) (lf 882796790993469478) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3473791)) (node (node (lf 61026184060971) (lf 909835981346619425) (lf 61026184060971) (lf 61026184060971)) (node (lf 1071970524325265550) (lf 1098959680723828756) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2072701) (lf 945863679390810154) (lf 2072701) (lf 2072701)) (lf 927848736225869854))) (node (node (node (lf 113810124972175) (lf 981897981551394894) (lf 113810124972175) (lf 113810124972175)) (node (lf 16577405111) (lf 9395650572) (lf 16577405111) (lf 16577405111)) (node (lf 2072795) (lf 909811792090644506) (lf 2072795) (lf 2072795)) (node (lf 3457325) (lf 1126034055449444402) (lf 3457325) (lf 3457325))) (node (node (lf 120407060603019) (lf 9150296715071022415900) (lf 120407060603019) (lf 120407060603019)) (node (lf 16980091037) (lf 6125057700878335901710) (lf 16980091037) (lf 16980091037)) (node (lf 8255266891) (lf 1125990074983727140) (lf 8255266891) (lf 8255266891)) (node (lf 3490145) (lf 9224416983027188301898) (lf 3490145) (lf 3490145))) (node (node (lf 26940786663461) (lf 9371909862027747311674) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 9076743918260092289038) (lf 1646665) (lf 1646665)) (node (lf 66528440148023) (lf 1098969576328544294) (lf 66528440148023) (lf 66528440148023)) (lf 981891930814890000)) (node (node (lf 131403384938639) (lf 7231763265011608305676) (lf 131403384938639) (lf 131403384938639)) (node (lf 981902380739748034) (lf 107762072190996) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 140204310388927) (lf 1044946171204288554) (lf 140204310388927) (lf 140204310388927)) (lf 810742501865848876)))) (node (node (node (node (lf 11275534480) (lf 981891932828155950) (lf 11275534480) (lf 11275534480)) (node (lf 16174686383) (lf 8781316788803793485836) (lf 16174686383) (lf 16174686383)) (node (lf 14295802005) (lf 127553281785876) (lf 14295802005) (lf 14295802005)) (node (lf 3178765) (lf 1099009158747635754) (lf 3178765) (lf 3178765))) (node (node (lf 96766755192972) (lf 1144052854756982908) (lf 96766755192972) (lf 96766755192972)) (node (lf 12416622745) (lf 7748542315054057996300) (lf 12416622745) (lf 12416622745)) (node (lf 729121) (lf 8781541976481743814682) (lf 729121) (lf 729121)) (node (lf 3440961) (lf 127556503011396) (lf 3440961) (lf 3440961))) (node (node (lf 103914386137229) (lf 7895981169550786134046) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325167) (lf 891790796242894862) (lf 17114325167) (lf 17114325167)) (node (lf 1144046262788374734) (lf 8560181053094384680996) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3277173) (lf 9224471030620763357266) (lf 3277173) (lf 3277173))) (node (node (lf 15637815465) (lf 882786895388745748) (lf 15637815465) (lf 15637815465)) (node (lf 8043708269824413548682) (lf 9224065672569438814228) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 113643749955257345633878072) (lf 9224281855247157641254) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 756694358065217564))) (node (node (node (lf 1207006483456327693) (lf 918834390481076278) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 29140480991253) (lf 7748371178268217606156) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401625) (lf 8560027925209495666714) (lf 5973401625) (lf 5973401625)) (node (lf 3277083) (lf 945864778902454322) (lf 3277083) (lf 3277083))) (node (node (lf 12282224793) (lf 7895918111459421437968) (lf 12282224793) (lf 12282224793)) (node (lf 94905178124558541550665754) (lf 135249326424076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638241445) (lf 135250265948186) (lf 15638241445) (lf 15638241445)) (node (lf 3539273) (lf 9002920943954426413126) (lf 3539273) (lf 3539273))) (node (node (lf 270361) (lf 6641611587432091074604) (lf 270361) (lf 270361)) (node (lf 1630403) (lf 1107963581577969678) (lf 1630403) (lf 1630403)) (node (lf 16443662547) (lf 9224317882944665042980) (lf 16443662547) (lf 16443662547)) (lf 3342715)) (node (node (lf 11068316686594672508940) (lf 11006148641) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 61028197556239) (lf 7748380189865518874644) (lf 61028197556239) (lf 61028197556239)) (node (lf 13946306040904549089338) (lf 107756703334442) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 1144003926019784732))) (node (node (node (lf 2080514063) (lf 1116994973108994106) (lf 2080514063) (lf 2080514063)) (node (lf 1098979476296204436) (lf 945832893065019404) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16846119123) (lf 9224119719063502241818) (lf 16846119123) (lf 16846119123)) (node (lf 3326245) (lf 1071972167417741362) (lf 3326245) (lf 3326245))) (node (node (lf 12416393365) (lf 9371657641756916432920) (lf 12416393365) (lf 12416393365)) (node (lf 4094009373) (lf 6125012664882062114830) (lf 4094009373) (lf 4094009373)) (node (lf 136905372803241) (lf 9076545771971115532324) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293523) (lf 9003083073541012045894) (lf 3293523) (lf 3293523))) (node (node (lf 1368103) (lf 9298113870836938735660) (lf 1368103) (lf 1368103)) (node (lf 1026937276964839618) (lf 9224263827654508593166) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 139104933028021) (lf 1044926379994726438) (lf 139104933028021) (lf 139104933028021)) (lf 878285499884830736)) (node (node (lf 34637770743823) (lf 945866977925742625) (lf 34637770743823) (lf 34637770743823)) (node (lf 5436448841) (lf 891794094777843732) (lf 5436448841) (lf 5436448841)) (node (lf 16980599029) (lf 1098986069003108394) (lf 16980599029) (lf 16980599029)) (lf 981891931754414110))) (node (node (node (lf 113811198697611) (lf 981901277938794580) (lf 113811198697611) (lf 113811198697611)) (node (lf 16577388711) (lf 1125976880844259340) (lf 16577388711) (lf 16577388711)) (node (lf 1745053) (lf 1071941381091901466) (lf 1745053) (lf 1745053)) (node (lf 3506479) (lf 8560181070686570725444) (lf 3506479) (lf 3506479))) (node (node (lf 981871590655615114) (lf 6715389547731715719196) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4228341807) (lf 7453223274187839537166) (lf 4228341807) (lf 4228341807)) (node (lf 16040943819) (lf 945846087204618276) (lf 16040943819) (lf 16040943819)) (node (lf 3195235) (lf 137452510462026) (lf 3195235) (lf 3195235))) (node (node (lf 10920940896786848227366) (lf 9372062984415078187066) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 128106595147973) (lf 130851414065166) (lf 128106595147973) (lf 128106595147973)) (node (lf 1684412239320891446) (lf 7748515307749944885286) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 734173610880778264)) (node (node (lf 1071953480082833550) (lf 8559928838321111941132) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1744981) (lf 108861583835156) (lf 1744981) (lf 1744981)) (node (lf 140204511707326) (lf 1107996566926999594) (lf 140204511707326) (lf 140204511707326)) (lf 927836092177694764)))) (node (node (node (node (lf 9597722763) (lf 900818892459933748) (lf 9597722763) (lf 9597722763)) (node (lf 11879653521) (lf 693631311247785996) (lf 11879653521) (lf 11879653521)) (node (lf 1761367) (lf 137448886583316) (lf 1761367) (lf 1761367)) (node (lf 3211535) (lf 1126034055449444394) (lf 3211535) (lf 3211535))) (node (node (lf 46732801155093) (lf 6420151563962208682000) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622809) (lf 9002920912068589207564) (lf 16711622809) (lf 16711622809)) (node (lf 1925349) (lf 7748542322750639390746) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 134153572876356) (lf 3547567) (lf 3547567))) (node (node (lf 846763051944411276) (lf 7822203200455068467230) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499745) (lf 9529802766) (lf 499745) (lf 499745)) (node (lf 1974385) (lf 9076689887159191650340) (lf 1974385) (lf 1974385)) (node (lf 3252619) (lf 9224471042715391262824) (lf 3252619) (lf 3252619))) (node (node (lf 58827831877675) (lf 1098959680723755028) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 7231862348601457147924) (lf 1679437) (lf 1679437)) (node (lf 136905708437736) (lf 9224317884044176670758) (lf 136905708437736) (lf 136905708437736)) (lf 819744752848519196))) (node (node (node (lf 95117487743115) (lf 981884785264377910) (lf 95117487743115) (lf 95117487743115)) (node (lf 93091568025198314593337364) (lf 747674506776330252) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120901705) (lf 9076536759274302636058) (lf 8120901705) (lf 8120901705)) (node (lf 3440925) (lf 1098987168514752562) (lf 3440925) (lf 3440925))) (node (node (lf 12215107736) (lf 7822203192758487072784) (lf 12215107736) (lf 12215107736)) (node (lf 104466222637210) (lf 9224470992137856385036) (lf 104466222637210) (lf 104466222637210)) (node (lf 1099005867796758692) (lf 9224470999834437779482) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3260747) (lf 115462009143366) (lf 3260747) (lf 3260747))) (node (node (lf 1351717) (lf 7527082324569524437036) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 7748515294555805351950) (lf 46734412161093) (lf 46734412161093)) (node (lf 1126035163149394130) (lf 134151425392676) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3441021)) (node (node (lf 846773498580074636) (lf 909818389160312865) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405532717255) (lf 81367216242708) (lf 131405532717255) (lf 131405532717255)) (node (lf 140204578857147) (lf 127550328553514) (lf 140204578857147) (lf 140204578857147)) (lf 878297595452440606))) (node (node (node (lf 3154370575) (lf 954875282128011340) (lf 3154370575) (lf 3154370575)) (node (lf 65424767508531) (lf 1098955282677317644) (lf 65424767508531) (lf 65424767508531)) (node (lf 16846119067) (lf 945840589646413850) (lf 16846119067) (lf 16846119067)) (node (lf 3506473) (lf 15570108466) (lf 3506473) (lf 3506473))) (node (node (lf 50031738724379) (lf 6198817663272125448220) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 7305604285601620901902) (lf 12685107373) (lf 12685107373)) (node (lf 1117024664621449384) (lf 891802890870800420) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3539287) (lf 8560235117180634153034) (lf 3539287) (lf 3539287))) (node (node (lf 3691372583) (lf 9150422829054728552500) (lf 3691372583) (lf 3691372583)) (node (lf 5839069255) (lf 8781559984283183562766) (lf 5839069255) (lf 5839069255)) (node (lf 139104664461493) (lf 1125991174495354918) (lf 139104664461493) (lf 139104664461493)) (lf 774708755769425936)) (node (node (lf 91277957943850287122169870) (lf 1098993765584617505) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436416017) (lf 9932521492) (lf 5436416017) (lf 5436416017)) (node (lf 139105000128700) (lf 945864778902454314) (lf 139105000128700) (lf 139105000128700)) (lf 837761900606865448))) (node (node (node (lf 927837190414786698) (lf 1135023665269669972) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825655833) (lf 8560172032700990390284) (lf 3825655833) (lf 3825655833)) (node (lf 1135026967093543068) (lf 7305793443383040573466) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 3227955) (lf 9076689904751377694788) (lf 3227955) (lf 3227955))) (node (node (lf 1286173) (lf 7822203199355556839452) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 9076536752677232869390) (lf 8523341879) (lf 8523341879)) (node (lf 69826572574827) (lf 1125990074983792676) (lf 69826572574827) (lf 69826572574827)) (node (lf 3342691) (lf 9076897073632771997770) (lf 3342691) (lf 3342691))) (node (node (lf 11342766245) (lf 9150539936938691559502) (lf 11342766245) (lf 11342766245)) (node (lf 127556839325892) (lf 9003083042754686468110) (lf 127556839325892) (lf 127556839325892)) (node (lf 140204444672215) (lf 9002893904764476096550) (lf 140204444672215) (lf 140204444672215)) (lf 783715955561054232)) (node (node (lf 3288719405) (lf 9076437672385918910476) (lf 3288719405) (lf 3288719405)) (node (lf 46734814781461) (lf 9224263830953043476500) (lf 46734814781461) (lf 46734814781461)) (node (lf 1056889) (lf 1071972167417741354) (lf 1056889) (lf 1056889)) (lf 981879287706239020))))))
set_option maxRecDepth 524288 in
private def p33583 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x56c0a146d7893a3dc437e86f90dca1c7c36b873121020fb2855c4ef09e237c2854c4ed1c29429e21090a58896428e1c78f3b9f9e0fb2383c49d1e761c1a0fdc1dd03b635420fbc1f7065607ea284c4e90a1119ce3a48672a143096c116509f8c9a050a84ec44d1ed13f362218f688d8316dc7e686c0a13704a480950998b2215da390c7090e411cce3848732a0373cfc7da4f6789d63d9a326c49d2036193284bc44307d9425627485e31e8d424e2288f68a12313bc228838e9e8f16dc7a38730a11f113c842508d836206927dec5b71f7a0fb2845c129018d422612d8f708cdb19b42db86910e6d421e21090858df60fb2841c4f11e953ebe2d685ab1f5d14262f185088e0b1cbc38246ff8dfe1272840c5710b6d41fe2798f769fa713cc7e9507d81ba254a83dc1d31e7941e615a8f6ca0ef0dc41a2455d88a20a1e2778f5a81a304d404e828701a115562aa855d096141d610d809681af035c05945278c02149a839c2050a4941c610d81c4a0df0b6c2e9502f896a40ba836c4d509ae006a835c13307a2018c820c49b2082049a834c135059e037c08250678bfa15242ea5065847208f45eb46218a6e0cec20983f2819b0a2c220849b0c420332831c093031a006a830c1d11f8140a681483468c471c4c3788622a0bf083c1f08088a0bb12cc2584fb789763eda308c13505b618448215017826a405a82ac33720a9416e09d8004a0b31d0c321c6f10c85415e29984b0925b0de400e4909897212c2483c92d1212241c07088f0925b24b449580dd12e941561bc83529e830cdc258464b866e14dc7a046138c26192a34cc6990a51414e1bc801a925b037c06d892ca0a30ad40d2504f86f20062305c1350c15413621d8135051602743054355897a0d52825c325019e1a5c318c7290c61412634b83248d131d243444671826a03742438671020d1cae39586338de218ca823c2050a5141160138004a0870b6c08450218a8a4082820c6470dcd188631887290dd5183e30786208c8f1d24323503f8af240f633e871d8e5e1c7281dc17f206140e61f48f8f045140de06980c2a06b0d7c1a3503388964052818c13b0976054a817c37d06a53d361a4863d8c7a0512302c6051e9940b635083488deb1bd424e4f77893a3ddc1c5502b868a40a631e81428e1f183c38746b3807e00122b5c7110d6515962b584a10ac919863098660a04f008c0025025826e0342811c20f07c214a2810c2d50ba9407e392873b8e7a1cea301c49d0c061bd2354c6ab0cae051a31ec6550c5f1b94354460b820a18f4305862f01a140761a286a1893a1a8480dc72d0de9406606980bea02f0b6c08286118c8618443a185d4a02b0ac47c85013804a03f27b1c3a31ec540462159008a01f0094002500d847a051a805c4d70b4d402619b836ca00f19c4084500581da0012801c021009d40062fd85b3093617943a386e69fff0b847fec30706653cc619883291e613fee25b81529ff308440e24ff7804200127fac33508d611b41ab46958d2a0c9279ec49d1e7a068a7f9c33506a91c9e19b80048ddf008402546c58c261bca306c60d0e4d19c624d863d0e7a1ba2081cfdb02050e9e30886ef093506e616c81b9074e19c437886c48e8f1d243a34ff19a6e11346964fef81ce3fb636986358e3e18d27f5c2b3149d3fa61598db69fcf12d41aa4fe589b6169a0a4c21905ca05240df4fe389b61582343c7290d0d3f8629c84b09fbf0b941294fdd85ca08641994fdb8c860c94308869a9fb30c1c15f4fbf866a3efa7ebc7090cd13f562798bca9fa70e2c7e8cf5f03493f3e35e86d29f9b1b9439a4fc585b63f127e5c5eb0b191a3e3a4868e9f9313d42584367866e0d9a2f4c5fb091e17a27e3c5fb0bd13f162fe832502121a547e1c73d0c793f0630085270d330c9438787110d313efe20883f29f7b1b4c7ddc71f0e613ee625d84b08dbb1d2436e46c78e921b1a303c6d70aa2181c38c4fb7849e055237bc6f709391abe37286ae9f6b074c0d34fb387623da2304c6090cd93ec62798faf871e3d7c0d3465b8c12196a30fc72f0c3d3eb621580c68d7b1c7c35e46678cce050c30286509f570ff47ca46578c12195a7d4c4ed1e95180e301864d028d198e7bf86629f4f0ff47d2c3eb1f470d247d0cf550d9d189639686249f3f04040724f9d883e0fb27cdc22b1f333e3c1f54f978dca1b5a37dc6fb09393e5624e83eb0df71bec36ac7090da93e4e0ea81a29f230fb41168f8f8dae1b943414f8d84ca3dc624e8f7104593e2e08080a49f1309941164f878df612727c2c2391f073de47c0c1470cf63dfe396864c9efb3de47bdcf7109393de611c822a8c2f1cb430b4f779e761af27bac23b1ee712741158f718df63dbe38486809edb3cfc0d2407f803e01fa7b5c39f1eb53da67ac838e9ecf12741d986fd1ecb3d741c74f63871a3d867ab83449ebf19ac7aec6e50d813d6e7ac838c9e6b13b479a4f599e8e1af235dc6ad0d753d5e35c8f558e5a1a827a9c01f011e01fa7a8c10100753d3e00f80048d5b1cbc3564f4d8cce06927a5c49d1e7a069a7a4c71f0ccd3d1e3028f458df212727a1c4a9094e3d0621583f49e6b3cd479fc49d1e7b199c79dc71f0df1196639786589e73075479bc4ed034d3cd60ea81a69e670ecc1c74f31827a07ca106c3dd041a131c2934f2f82c6066a796c36506fd) (ReplayFast.packedGroup 6 0x2c73b51cb88ca459a8c7c465231d47260058e22a38f002c53c51c580162cea8e1c2dd057d470619d8ff6a37f0cec80751bd85ca084419951bb8b9a46e623785c4a36f06a48dac195096e05428d9c26502c146c613282288a9b16442a651af87fa2ef28d6c25b02a6054411781a904521a040d151ab81a602ca0c0c18102cd46a62268f45093a1af47cb90fca34f41bc38f51a5883e40228d1c13b066a403a8d0c24302a509161229030a33f0fdc8cec44307d541ce839919b8cd61a0c8615199883e0fa28cbc4b7032a0dec270519587d20dbc20f836a8b9317243615193883e15e2870d0e1071d4646215845722cd463e2159166a31b14f422b83f2a317171418985f8a3130a4c2d1517f809e45fc02646058c0a19428c3c39f06a146160d291838d0208aa8c0c2af1f1145fe17581c09eeb0abc7ba517d85463e328bdc44307e60fdc1a4517980122bba8bbc4c90aed45d62078ff2a2e70de48b8c42b06d545be1d89010a2db10341f9451f8b22147a882c36f220945ae6bb81d3167d45a620783f0a2cf14f41fa50f5876243d2869c10b1eae02bc05a82bb057a434a864d0c91fad0d061f486d30d9e1af47aa838b21c60d028b2c4f520b9458e0c4826b02d1458608880f4a2bf08bc114515d87663dda8adc38f1f9f3f3c1f5515983de455e0c58166a2ab13d4484418583ce06140b35153822603da8a8c40107d1417629a905ca1f3113487c514f9f9e0e3a7f3c37d1fcd45361a280390c3a1aaa2e4c6090345171e2e785e1094f172425385c6a297076c0d151498daa0fa28a3c39f205d45161d98362a28709947eb514186f60da289fc3b10242020a89ec37b06d544ee1bb836aa2730fdc8035137873e0fdc1ab513589c2137414e85a2a267034c00e5131847208a2897c37906d51d463a885e6a25b023c00d50739f2e3d7422690af07d60e7c1fb9072a2571a6c7e19068a2530de41b4512784b605b40b451258b22153a891d1150dd1401e803849ca24305fc0b4511f825201ea88ecf451f0e3d247b790c2a23705fc0a85119889a3d6a88ac2bb22291ba629a84f50b9a172c2f685d9066515ae374856b06e5445e11d8228a22b0af419947258e4a1cec2e8511383ce05ec0b351118a9e1bac33d510f875a0d5a886c17f029d442e0bf8166a21308bc11551078bc21472882d02106d1440e1108530a203096c0b550ff9e8a3d240d181c90dea3dfc0b3816d028543f638f838f20df107c83750fb889a0da41b583b1083e43e61c78fcf0e3d43de0f78166a1eb0da41b78344a1e70f141b450f1846e4352877c25b21db05ac0b481c902da437a875d0d5028e096c328816b1e9207240d150e9889a1c7c15786d31f22439e7a490e584b6069c0e4816aa1c70dbc870c3b106d1437e33381a2a1bb14d42eb85caa1b70ffc7d150d98caa19ac86750d7847243567c08228a1a70a5c19950d19ec20e2a867c143219b068c865c16d219307240b350c78042431619a800492130cd429a8908a1870abc860c22b034a08bc85fc1a902a942f62c886f70e3a15da85dc4f521730cdc7dc50b787fa0fa2835c30120d542d606980ae8ea30e9c3a850b386de0da228fc5730996178428f8516a0e712f41ab506f87624022823c337208704ec7fb502187620e2a803cf9707d1400637d871e8d771aec1c54fdd9f9e0e327d1cfa307d13f162a4822a9f7304ec29a8fb89eaf008408580fa8e930cdc7fb473d87163d5c1a0472f889a0abc1c7822d0e5b1a143614729889a0e3a38fc44d07d91c5e2bc83ed0bc2110c2e64715826a401a081c13502051c4617d9000819b04dc0664709826a3f12068c43d01a11c0630090728dfb17f483746f18bfe4082372c601208d1ad609a90428d3f0a547ee45978bfe165a2cac5ff0b29041e09a8106820b04d40824109826a04222f2c5fb0bc9179e2fd85e6810f04e404345938bfe164a046c1390119022609c80888a47180429145218c021482294c6010a51032e09b80ca819f04dc06745d18bfa17422eac5fd0ba9174e2fe85d28a4b180429246798d3e19e2322c69f0c891a4637886b48c931bc432446858d221a12315c6910c551876348861c8c731b9431c46298dca18a230dc6e50c351b2e38886ca8ceb1c4433a466f8e2219ba36dc7290db51ac639486b08dc71cf4371400d8e920032370c7490dc11bce38487168c6f1c2431b46278e12189a30cc71f0c311bb639787008dd71cb438a449d8dfa127224dc6f309351ba6376849a8dcf1bac24d469b8dd2126a30ac6e709350c9634d8324801b185400650b1866a3d3a091c133024504960998124811704e404541278266049a854c4e921513fee09d8ffaa0cf0b54833505f8272417a811c60120453f9e19a8fe686a70cd41a9439986720e621a8c33506a10d5e19a835687e30cec1f843ef86760fba857c4f307190836300820c86d70cdc1b54369866e0da21f9c33b07e50fd619d83f4872b0ce41ca439d86720e720b3c13d02cd0e5e19c839687370ce41cd4169827a05a20b5c13d02d5059609e816482a304ec0a841538276054a0a7c13b029d055609d8154a05f0cd4817469782ee0c9434b865d8e521972362c22d0d02069234ec32509361b1434e46938d260c92856c3250d3e1a727ebc22d034e1a067eb8680a10304a403e4731803e023c027436d866e0f141b646f98346)) (q (ReplayFast.packedGroup 6 0x848a9472f89e61cba388c4850e214b2e0bf92caa53312ec94c4355897a0d527d7c4ef1f5d03362ff80cca2d314dc8b44089841e0222344c2050d114ba614792e8a62304ec988535789ea3f82942c2d92509405e2fe9016a68711049a153558972106c7f9530189ea4c029a9c44125b54a2e27c928a9f9714e47e5528f8a724a3a9a8c4f30715402e14e900aa68b0c349a2534f863217d299cc29f0b4d3ede09d8fb6a4730cdc91c408987c202243119338a69b09dc0b5534b842207ca9a4c297015609529a3c2050a4d1a26282852682c7084c187816303e518b6198832f04a1033e06782690d1218b29a2c5c10bed4d0e1458594a0971104145904aa6831924093533f8e7e18c4067533d8a7a12c234cc20f07c21a62481c0db1205181e11c860707d149962c89264a67706c430151f18b96129c29c91f0a3f313b48fc470789d21c1a983c3c3260d4ce61078524a66f178c2bc5335856213c47b653338b62114a26ec4b30b321372998c4b30b32137a79dcf3b07194cbe2258f5aa4df124c93747258e4a165a996d0ad0e8a1752995c1d522854ca621091508d770ecc7f9835706de0e7c35d9144a64f02841a4532588da4372991c36920120dbc20f8fa097574c8c5d583ff1a194c8e1fe8401173d4c860d8814291cf04d409c8133114600444734035826a04e401a531f84ee4ab298ec2e504a14c6e977844f1fdd4c66052931781be08aa98ac67f0da608ac1f5822f26270fdc05a531183861fd2987c3fd22494c36276849ca5330c1c0aa929920614c2e29e82c6a6130ffc1f5530789ee0e72982c1b11f16051c981c6270ca5136e26d837ea60317ac28b4fbd89d23ef297fc2371f033e0411552fd846e3dca97dc23704554be62cc85629fa342bc2798fd0a5ef041409186470c754bd6249830502494bce16d85d0a5e30a541468168a5df113c1f652ed804a04a484d92eb88e203d20e3d075002d070e0e1832f038d45361d1914ca5d30cc4196828d038a053a8eec4eb23b94b9e10783e10a4d4b9619b83390a1e0f1a971c4ad094615842b382e9052a0cca970c335066e0dfa96fc33b066e10c296ec33706720f2296dc28b0b254b6622783ea837706ec0de8332a5af0ff47d0c3e91f420d1a96ac3130b0a17e2969c02707820e621aac33706ca0d4c2398354a5a313dc1e18398a59f09c40b552cd82fe446c885911302a607b496591bc830305fc25b818102a6446c0b4830f051a46f2965d2c12593025c00b52c78bbe11bc2fc85cca58b0c6409852c3a21a0a3489052c1852205a295fc4bb20ad01c610a8071012d4af618b91f0a577145c95cc51d042e14c295bc3a30689456e225915aa56b112c1f552b38322054293cc3eb24f24492958c19102a54abe0bf92aaa55b07bc0b552ab82a20b940a952a9885e030a953c2dd02a94a961738050a547169c2c452a185c2012a94fc29b017d4a761b88346a537108487c516788c2459a94cc28f252f086416f8332a52b11442db529388060d1a948c36507914836278920ca51f17ac2c3528d8a32440c0b3528b88c20e6a944c58323114a1e216853b07e13f9614e8fe4a50b00cc08390590ba54a0e1048524a5030c4c2c285f4a4ff045c05642c788da11cc1f942c585620ad45c64259858a0c9c163425784b20cb412b527d88420d8a4bbc56f12ed420e1589082a4f705b484f50278672409a93ccf970e3149de1588f72a4eb1a14115463d8c7a0d1a7cec4431f3949ce047804aa4e310047ca526f860a179a936c23b1ef549ae470891901be2432934c08f0031499e0b684cea4cb1bb438e84cf224e15da931cf9707d5493e7a286bd249d3ece20f8fb32011498615a81a6a1030094840525f85623f5a92ec25b0b11496e22882b51f61496625284a3201d495e7bf8144a4ab19340a25253889a0faa928c3fd068d493e8b7838ea49b3dbc114524b8042042c028524987fe40b2923c10b0169491625284a300093ef62f18fbca487076c7a552418052118c1cd521f8052487a91fc62f068d48f62109006a4770fdc1a35239827a12c291bc609034d48d60358004a46708e47bd523182fe0072917c6eb0de948b615881a6a45708f40a2522983624032913c345244b3e841f44979898a25e2911c4f31fad172627985c907151c1e38385088ae716442b9522188560fd290fc3390009487627681a28d531aa41a2521b86de480a90cc16d0352050a336c66d034d485e3998668a42b0ff4803521389d648461d18f768ccf199c0d25023a046188c82f520f87ee1a8635083469ecb3d94335520d85623dc2905c44b07d948262259084a40f15d43908f869ef73dec1145205885e4022901c42f06d548060098368a3ff13ac7bb51fd856213c47c646338c66033a8fdc6f70dda133a040c0bd010147e60ea8f3ca1ff06c487f43758d220dd28fbc1b1213d47d615886c4a3e70dc480e51f18a2a17e28f7c2930b4947b610a8ff7012d47ae04b821f003947a617581c4831306240b451e7842e14b28f2c1f703f2084c0b451e3862a04c28f0c53d08ca0fca266c5910999477e0e49100a11307240ce9088a3bb0ecc1c551db82a2054c0d4822f2309450e1579142a3b30b442e891d78e761a528afc25b22bd47561fb844307e5474e12d8168a3a3072412d8fd6a11342240b55109a21205528e7c41f22cd473625b84b09cef) (ReplayFast.packedGroup 6 0xacc7c654ed855e0acc677533d89f24cf2a75c007158d53a60038adea9cf001c5954d1d84763472a72c67b0dd64492a71d205018a01e49a654e1885e0db286fc1d521bd537e32b94caa9bb2cc40038d6aa9b73d140ed8f4924c153662ff904aa9af1284217858aa9ab13cc157844d21d2107c80483b10e5e477c7d854d384d64edaa68cd3d09763c82a67cafb09762de2a66c2af246f3dc437f815f246d031613b842f240605a400a80c4a9970ffca4a54c9800e2b52a63c00715855316a508d26a9874f1ca60c4ed1de152fe1d18aa6a1b306c486c54bd8cae1a149d1525782da495aa5dc4eb0dfd52e62018bc6a1b30e8c88290d8a96f13cc9e354b596e612cc5bc4f3783b63cdaa59cec909663b42a58d10509392e3e5c7945f846e517a991c3c52645469e22691a6a95f0e8c1a451a789d6469aa56d4310459505ea3e9416a9570e7ca3d54a989d60edc7b454a789d613cc70750e3868a438c7bb51a7a94a3e5c8d38f68a94b13ac24e5059a0b21bf2a51c4670735528627693c6a93f11ec0255201811e0132272c4e5227919d633a86408e7b0ac4116408186da0f140f792ad21ee480404043418682107c1b5900906de0ec439e549d86f643eaa4dcf970e453ce61578f38a9330c3c0f94fef9fde0faaa4bc22f1ef5525636c86ab232951f61ff93e2a6f70ffca3e836f26f5524e0ed81a6a6bf0acc6f552d3a5a60f049af5435a86a3212a48c40107d5523e11182210035523614985a6a917096c89054899d0e12f4692548780122beaa2fc6ff1ef6195ca2f5429a8521bfaa0ed0ef21e14f1627993c49e37507425c84b51e3552168938226a27f072489f54838762020aa40c2af28121a063408f78a8ff349425d8ef2a8fb0ffc350547b944e1cc4572547986ba0d12a3bc147033e08aaa3ac4f328e7113424e8f691f2e51c61b0871ea823339c25d8e109a73504469c546f9b4212cc6d4546d9f2e4e52a35ce070966384269ccd3f096634e2a34cee9096e3492202c6db08095146a288f04982f30742598c16a8cf3ba42598ef29fbb11347ee946587fa494aa31c00915ed51860058ccaa8bf449ca12545d947612f4540544ba89630e2a2dcd09097234faa2cc00b1999515e72f84b31cd1515625c8a80a8a732b42598cb4a8a312cc786544f8bd61732a26c1732641512e25e8c84a89333e425e8e2aa88f08f473454458c4a19eaa21c3ff174d510610f8096a8670ffca19543f87fe0ff460e543d897628eaa1dc21d0a6128661ff83fd143150e611c82af03623e02866d0cd264150de1ff8dd2979f08e411b8bcea53b0ff494e5435897232d2a19c3fd179d50c6073942f8c721a0aa16c23b278150ae12d92aca853195ca12542788ce0e72a12c2370289508e11b8bcaa113069c84481a4a84307249a6541f855e3db2a0ece9f09663a5aa0dcddb191a0abc71954199ba613b474e5417846e4e52a0ac16b051e059aa09c2b32635504625d84b71e35503e0bf90f6a81b09dc890540b8322090c0a75409855e0692a03c4431f2947460b491d102cd501624f92baa80742a479284f11c1d500600b836f02da40aa9ffc27702d11936276864ca7fb0ffc11b8f4ca7f708dc7bd5303847a100498147378d0a1cda981c0a3260648aa9fcc65724554fde2018f0ca7eb13b46fe53f3842a0cca980cecf09da378a95cc49f0bd64ae498053f187fa0ffc5fd53ef83521cc29f6d2c72315013e025847b009d4fae06993e9a3c602fa9f3c655220b18bc7ae9105068913968a0818b02ce05a494484e4a7cb19549f1c62f1f2e46568ca8346a7c3042c05753df885644f29eec21d0446013a9edc2e503814f6612982e7015d4f5e9788332a7ab03fc07253d386e213c435053d185ba094a7e7c44d1f9d4f3e0b68144a79b0a5c05753cb823202ba9e4c4ed0dfd4eee7c38f690daa0d841f64923a1da096c36249218942127c2c285cd0b860b8c7ec4903862e1622480c30727752396480890311ca037c491490381c2240a480c90112ba037449053c7855e439637f8f710c1243929e2c2af1ef94f0e9df8b5f09da2c629e0c2af04554efe27584f316414ef67fb8130a53f09ac94f8168a7770c240b553b98bd6170a9dbc18702d1257e2c8895ea76b0134175804ea7670fc423583f4a757062c0b453a5823202d2272c36527561392568d3a515a208dc59a44e586ca1394289852ca7631aac1a453af84b605929d6c145249b493432953ab842e13929d4c6ab274f195c3429392a74b08e411e8ac4a74708e49c953a1883e44f29cfc4f309394e767bf8f550dd605141a384c90a9d4e6e22682af1f354e662f58588a72f11341c653958caa1a0c9c9c14502da474c1145391894209dc2f581690b12134c14e85a6a71f0ad479c537ba6f60daa9c6c00b16954e2e32a8144a713002c5a8538788d611cc1cd538589e60e3a9c1cb5d270313cc58f537f877e40229bec23923614c2e1df9010a5174c2c945537b883e401a9bcc239028a4dde7bf867b1ef14dd61d892049f9f3f3c1c6537386e21a829b8cb7d09de2d729b7c44b09de3e529b6c3bf22814dae20f825b0b1e162a9b4c2af1ef14d9e1df9204a6cb0acc2278f90a6c70acc2278f9aa6c30efc1cc935f88da0e729aecb1f09e22df29adc1a900a11aee27586baa6b305fc964504b826e412a34cc1390d3119b6278866ca2a7))) (q (q (ReplayFast.packedGroup 6 0x1b8434386db047e101c157833f131a453499945e7826e04e4099889b2c0204e409981371136271424c832306420c7424a88cd2c16234c0ce88cf02c60c3c10a81f903e6232c27e8157135e0ccc17388d1028205d432e910d13421d3438682b50bce4a0c46b851111a926be0998137119a271414692c311a205044d082af135d58060229074a03f067446749dfac02047a4e6c017051e1c024e5d01f0b2d26de4658141136d267e19f83e51395267605d847107dd265e4cb89cb133a100c4ef4997933e265c20089cc933f0ff41ff899eaad70c44ab5470185d60ccc10c8700ac2308648f4560f8436087c0a7560d81d6582e1708fd88e03086c00b466f81a602b2104c40b2bf906de104866f0e1e06dc0ea87009ffb0a347fe5609855e460ca045445880208eca229116aa2b1004a8a560783da4b3ab02c3f70165071e06981c6ac0702b4b00c47701654c5e98b83eaabff2b845ac845116e13fc67f89517aa2e11342278e8eaa2f3a542288e829fe33234641844b190130ce7f88c41186a112c6194ff19fe211442278d229897312c6cf8c4d08a2362a625d517089e112c6255517aa2e315a8d7c51323cd1c1605086108a131c142844bb7976e35dc6bf840117652edeaff91af176d57fe20183ff1b391d4e14b80be8cf319e43a942238446025aafec53707e557ee29a94e2a77313d49dc55f981a609421c6c3a3071957de18582c0abeb046423f55f3862209e28aec4eb22b957c612c95ef85820c2c07b55ed86ae11b41f955eb9fe611cc1a955e9827a35626cdc1d303b6366aaf3c13d000952e61fe94b8a063093c81855e58782509aaf1c029185541ae248906a89bb12cc26e46998c021a628fac4f123e95306a5394c0a67b0ce499e52cb86624b2a308c5fd0c214be625992f8a0a313c4828559589665652930c13d23811a26278926087ab0f5434454a38052528aa13c029284d57860148c42abbf042c07a55dd852e094aaedc3f7248d486690c8730abb30cdc7a755d780464d82aeac4f31d654afe09d92beaba70b7c15f55d189da4f243049408ab8303fcae055cf86f6138a874c4f321d1417619c813d20b957360e4825b2445417627c905cab9734a42798ceaa4470abc91143f987420fe2ae4cce1049e2f12ae3c19502a513761bd84dcab8b4e9ca4a536b87fa08e42a783e926d608a2ae1c599251d570611780b4ab7f13c40d355bd827a411619c9044ab770f041b455b999b2001c58052d3804e4b4a97cc53325f156de210955189d60ecc24e90070d5e451419f8f76870f55441c3514987fa452299dc4ed267556d627984ed1d6956ce0058d58ab63110c98455af89e63492ad6c4f3299956ae0058cc2a8db51b498455a989d651caad3c37108423e82a51c4f92945509e27c94268543066415055a589da3b3a81ec5690ac208bc2c78229207a15da15cc68f0571568e1ff9034ab430ffc9b7559f84e607ac0b554bda97a1b62acec00716ad566e5c184eb16c9566627b9056ab2f10847de46758cea0422acac5330b321582ac9c3a31eb556462268df8a06b1bd48038f552069563eac78ebb09e637aaac7c4f109de3772ac6c421076643e2ac5c44f1d75562621092ef09de1beaac3ccfb09d233faac2cd2d09d2349a1c3c3ff0db21aac37f9309070e0d22ac1c4eb09de39b2ac0c071003543f622686d90d8643f2abfc007162519b62f1866caafb1bec984557b89e613ac6e147378e6e16daabcc4ef0dfd55de0038b1aaaeb0fdc7c55573a9ca445aab8d4a119c555be27584f31bfd55b60038af0aad70a3c13c5569863217e2ab3c4ef2351559627694ccaac71b441f4533789d24cdaab0cf6f09da3e1aaafc3fd297a5252aaec5c30b960c3415f555b800e2c7a7f6cfed1f3d4cae276932aaab3001c56c54c1a98237c2a99c6852a65555e88e8d52aaab0e8c525555385664b647c78f88aaa308dc9d3554f9abe13a46ad55058a665412873c2b11e8a439c906554d846e08a434294caaa973e5c9844a39874628e2a22d44501455526aa48e0509d237faaa4c4f109da3c4aaa3cd2309de34daaa2d5451bda13bc702554589e213cc773554383624c843319408aa8313c42768f24a15754e48558e14aa7f54eca9ec4ef09d63c92a9dcef709d23bc2a9cc4f109e63bdaa9bc2b31c2954d657684e915cd54ce1fe9494aa630e8c1a051d183164742a97c3a303623f428cac3fd232954b628385b6aa5718d407255298472544297ec2b125f9549e36e8426aa4b08dca6586570d0a5094a91c15d0451548611b83ff26c53ece2258fb32411547e0038b68aa3b001c576551b89de112c7d5551982be069aa8bc44d1b2d545611d9362a1130ac4844551384364f6a599cd6d000e2ccaa82c59929fa5412926d24d284954469d386fea34b0f048d2908e9f3b0ad484a43979f3a0e5aa87c3c1201113762cc84dd09c6088429643f987f21a7299bcf870e424cdaa86c5332a09542e159822caa1318d47a255079f8e049c3098752aa0b16642b35503a5b253c636994f10db1540677d83c516c553fe228838ca9fb11d42b154fb8bae158a9ebd2af221605fc88d816902a6084418793d6a9f30f148a054f7a5e246f2a7ac30d0bf1092e1258154a9e7001c59754e38ad2158414c85a4999b33340038af8818b03149a694e323c54d8627b9360a9e33d2434290c2a9df) (ReplayFast.packedGroup 6 0x6c44c4431f898e04e409981351146126424b831f11e20c4c1b383d5041a238c27e8501842a07e21b3c7130d220dcc0b1c35b02c50c7e2638499092e0c8c28085270e261a441ae8372829f02a405b80a9008a04d409c81331146239c007809511be053c26084c70a6223b20a7c135008a04cc05481391146003c46f809511ce0c7c0a781350266237c24c849706460c840bb865f0d220d7c1b9431f8152011409a8133016e058e05d88ea829f055ca4c815b11c503c626084c911de160c2d240eb816e02a602280a9026a04dc3b9813911321dd400280eb118a086c01f809681d704dc09a80450ee61dd409988c3138a02a40028139113203ac04b832f042a231c0ce88c901e23f62075c135026e01143b987750266230c0548311277902a609a8137008a1dcc09c88990266230c3ba8067000901160a780a90622271409b8045051a0b9c199960d01d6086c049831f026103ae0a780a905ce04dc09c89c52c1a0c4414683330e9a1c042f34045829e02a44e2813702721744343813d01d60b8402281630eae1d720b1c04501d60b841b3404581d60b8419785d1029e01144e2813702721d540b186e08eb703a40984755829e01149644687829e0114054875b0d0e1d6c2e8814f0152271409b813905c20d9c3ab87550ebb179c039800486cf17440a780a9138a04dc036806706cd1d6e2e8814f008a271409b813901d60cbc17094990dc3025c2f340eb81521b842e8814f008a0c444e2813701d6277c199831f81d208fc18f82150e9b084c00b46e1829e01140548331065a0a3c96486878252277a075c0eb13bd0d9e11f831f863e0d9c00245e7913e22740ce88a08ba3053c02280a906220bac380833125d206fa0a7c0b70151011605480b7026e04e4022808f003e1d5c3aa8004808b02a4188814f012a01141998111026101164e280a9029e0254b06803d008a0c4409b823f0ba2001418f826b03e5174679883678ef606743bf431f8efa06743c0423f8f0a1e1c002414f81520c444e281370272273400b889d02c6227c0ce88a101d604c2076c38308a502a609b80ed0266053c0548021047d053e09c8133026e03b444d814f119a0bac838414f826604dc07687790eee02a44e2814f200a234c2f3901e829f06a418f89c525d204e4099813701da226c3bc87770152053c1738241119e067480288d2863f04cc09b80ed0ef21ddc05489c5063e0d9c46685d105c20b9c46988d1033a233c4db85e7a01e058a2e8c0a901da04cc09b87790eee40144e280ed026604dc18f8367119a04e444d88d3033a233c120828d051e26dc468436785d606fa18fc139026604dc076889b138a086c10a88cd119e067446980a9026604dc07687790eee4012076c0d301d9090618793f281db1b8400785d1048211dc076960f23d2053a076c0ed0dc200442e880a9063e11ec1a8431f817611ec238811507de0c7c10d81be863f04cc48b890f122224644cf8914848303b43708011001e174405d829105ce11ec238847706a20fbc1289071026624540a884bb132d03b63708011001e02ec14880a9138a04cc0d480ed05ce11ec238847706a20fbc128813b02a2128c25d900f200a265c8f6831e81db1b8400781a9029e00442e880a9138a04cc23d847706a20d9c3a68001000603b401291ed0bce090419f831e81df03bc00245d1815204e409985d101520a44343875b0222271409980951ffe0ccc187875d0f8a06743df475d826627140108ff7134206743de475b82661ee43dd8ff68d0f02a409c8133008a17463ad875d1fed02a605485d10266235c3e382eb008a41c22e8c0a90ba204dc09981a90d0e08fc17380a7023e11ec398468781521744343808f0f8f04e409987c68d0f11ec23b86870152271409c81330e9a1f1e3ad875d00091d360d48133001e00440a7835106ce1d343e3833f0f961f3400247c78fa61f44002474d8f8e1f240024687815204cc09b823f8ef21ddc00240a98ba2271409b81390266007c11f80a91136024c03488cf033a234c1708ffd13bd02a611f81a90ba2007c4e28133052202a40498069001e00447ff847b0482034c08f82e708ee053c1a8831f06ce0cfc2f3c925033a246a1b3c98f036226c218fc929033a247a120c91d033a249a054c139026602a423d88b0815304cc09c85d1047e271400f80a905c222b40ce88a900ee22cc01380bb116e11dc23888b5133a22e41f2838313ad02a624b8321063e04e4099811f0132029c054847b08fa22ac45a88b111761524833873f0d0e1b6c120840702820cfc4528015115d08fe2e8801f138a04dc09c813306ce226c45382eb08f608fc45843678ba2007c04991e90ba201ac04981370266233414880111ffe04cc486890f122604dc46689c513520abc05d891706ce0d6c4e345d18bce034c2f3874d0ba22714465803d012a23541488fff026626340ce89a18f861f14002498d8266235e3dc87bb000923563a688cb0bce00f404a88d7052204cc199830f11a9235e3a6811d119523563df87bd0009232e08f832f012d1d362f386e1817604cc09c88b708ee11c445a83ef11720f944ee45d18bce271409c813303520bac23d96010eb61d74458823f0086001211fc1390266047c2388099014e02a445c847d115622d445d823f1fb222b211fc549092e0c8418f8495027216c42e887390e7e)) (q (ReplayFast.packedGroup 6 0x4dc3fa843708d61ffc1fb822f1d0e0e940a386550ca618a43178f971ede1bcc1a3826704ae3bcc04c840d01563b843bd854f019a12041f44267895611d400093871c9204f46c78477026e1e6440382db07ee08bc2a084190ab6175460188050e7e028c21f91b10c1a4b6a09bc00108ee11cc235847509564e1c1fb813b026e095c20b840d015604ec12b80990002014411782670f5e1e943b9860b15362a045538a6f14b64e6c1d084450896289c0668ab901f61ecc15d829904a5182e09d84370362181e6f883a31ba510de68483a31a49099e09d825701320004028822f05ae099c095803310c21e2421b8d2f1a4a11342259059020910de01982d7036257a46f88dd31bfa3d3422681711f4610dc305412b845e000454d8aa714de296c3c3939b0c86289c3a180f7025603ec37e82dd0b520b02133c2d7026a04ec43388910f2200cc54d899515022a9c51d8ab514de1e1c1d084450c0e3f0c21b869a826f12ac23a8473000211dc028846b270e0fdc11785410832102c09b82c905ba437407d82670f76219c448885900661ef606f8a268f7704ec2ea87430c861e1c0198861108a1e5661985b1098b06c470a4267800203ec09d87af0f6a1e8461985b1183e385455c9305197104de2ad84190a8211d423b813d0276094413d8295052e0a3426287b50f661e5c3b9879f0bfa0b642ea8207026e1cfc3a290ad0c1a4d4c13382631ad5131609d841904a20a3414a862d0816156c2a084ab08ea11cc000847700a211ac9c383f7045e0b5c3dd85d50e86190c3c3803310c221943ca87e10982131429888628f7704f443387eb108600cc0ae8a4a8f2b04ec128832904f60a5c3c484410e4a16a42d882c1108918b609d862c8f0f2a6c5538a6f14b64e6c083420fa0d204143f980d90616470a045c20f01151e16197833104a91e0620895ec8eff1aac32b86a51e9206c4866403f81a6071c01f80168087034c056804305d6277a3bec00300023f223bcc027004627e23bac12901811d7606980c08eaf3bcc11c8d248d67060c0c383328c3f14e427a944e840b14dc20795ec810b0cdc09d91b5032a1acc032c37b0035011e0428121076201bc962813123c60bcc193832906560c441858097206e034c016841f008e0004001803f007a008c05680af08d60f2411783f7082e11d420c842b085e0d940b584a7003a05b410290ab00ca32848558ca5197214fe2258f6880cb14fc03292551a5d019687c83e90da21b3c30f8f7f028a2bdc66581d300c914fe6fe90f91bea48546e64205815e0fdc056822f013246d40a5853f096214c427382050eae37f487c8df926c636ea3abcc5f1886316463382650e45081610287570eee1dd4651875d19011dd63ba914f07cd1dd63ba8c4a8eef32ac1588c708eeb112ca8e4757856a0abc72e90f91ca108163ab87750eee08146258007242a57fa102c96d12e2241446e895b12e609fc10287088eef3fc44ad8fef22d51dd63ba8c8d19061ac464047758eba32948ad8cb88ebb485464f4757996a1d5c737931b1cb11d5ea7883e91e19011e04b8047066e416c3ab4047812e034c1e683c909ee011c23593ca8eaf034c08c80ad015e10641294047a70e0e6c02380ae8eab002c3a6c007162d1c8e05680af045e0fdc81c470389f24b4a2acc4a109ff488421584d388d60fc2266c27702d2162c269829d0ab2169a265c7230e0616443a684ff099a132c0b6836f02d20dac12d874f883e42623a6c5910e461c0c2b98575083e096c1b5816906de499a394c4ef08963cea386c027260d1c0627591188dc30ecc84846cba94e0e2a364c02725a118160d8860526411ade1d190ae8d6313bc852469183625202343c6391f3d198611c93ac8cbb3dfc91545e787fe3e822efc4eb0e5117460d88fd28b2b06c483c4551846e4932294c13d0e4d149e27981a289330e7c7e8449789da452a24acf650345114e1178f8087ab14e49dc43bd8d561a9c31786850de6127411585af0aa10dce25b95c6864712dc1914367864205ac18a833286473fec94b8154864305a4109816a863f060c0f28166863b177c2378208859f0ad41588c2c82f313d429641778622030a0b1c2d7059e25420a7c58b0be903c60788c8f2b163aba078c0f11d8e114464840f1889a112c64e40eb870602a634d86e308a5011605480b701d6011409a81390266228c3ca879301e201a400240f1826a011409980a90272228c00788df01d6024c3c988e70f2a271424c849706460c8424a88e302f223b407886c9063a05dc0b1814e82ef1e4c3ca805506e61adc330817703aa0ef40a740f1826604d402280a901d6239c09c88a3001e237c24c849706421834358836711d203c418f88f10ada160447784c90b290d9e09a81330f261e5409c923511450c76260853081e31ac43068045026a04cc47180a90272228c00788df01d6239c02a82910932125c190831d092a141c18f856d1f8e1d3c36583bd06b623ac07885830b2a23ba18fc16306e6130426491ef11dd05e609a813311c604e44518499092e0c8c19084c702f205dc0ea85270e261a44005837282f3131c3c987950cba1c341ea814fa46a23a2075c0a9008a271424c8323026a04e4099814f01d6228c473800f0446237c47684c7063e23a404b80710436238c47081790cba1c34294417986460c840bb817903a6) (q (ReplayFast.packedGroup 6 0xcac03f80ab02c611fc12c80f301b204ec25784a50272158414c82510132000402480510a820b5c082863b0c8e405c44b87d910324bd402a8059012e1dc2281c2dd06160b0418682f300fe02ac0b1847f04b203cc06c813b095e129409c85610532094404c8049100e1e6440487b905b6124c97b430b85ba012403f80ab02c611fc09c85410b52170422f82bf06560c2c1848557100e1e6440487b90fda4bcc39c874724de13f4281852d1005155e16e807f0156058c23f845f057e0c241798fd908b616a409d84af094a04e42b0829904a202bc02483570aae182c3d28867106e203c09a82d70dfa03342fe81ff0e8a1d9c856827d001e1f822abc07f0156058c23f845f08b6115c15180490002014411782d1827a0c945378a5b14962a6c55384f3001608ac546868521f9058e257807f0156129409c85610532012411784ab02760b9c23d847104a2043c08c8163057e096418685c282c712ac000839b094a0d5c25785cb02c6213c3f98845064a182c54d84511571058e252835702c6201c2ad840482c712ac2528001073642ac25783f306ae04ec0b184050c161e544304163895600041cd84af07e604ec3ff8603186504e603f8049015612bc09e8001095604ec12b809902720b9c23d8471021e0464053825307e60e6c194827b05320a5415f85cb02c6201c3ff877b0ff21fcc40287db189630cc2d8843d05a2150c0b9872482c712ac25785cb00020e6c252835702c610142ad85570e7e182c318885f0f1210f4812455b895600041cd860b10cd058e2528357108a058c3058ab48aaf12ac000839b059a101430585d30b622182222cea31ba60ac47154407825203d2202cab914de0ac452d432582760bd61038c388503002c07842678eee317a0b1c85910ae150c4244139827602ac85a8256825700042558443073a17dc1e1850f012e04c442987630f860f84017867081c3037c65f8c65056231e203fc0ab02760ba423e807f04ae4f34129407f88de12ac0008479073612bc05583f308fa0ba4024822f027615042ab85d700fe094404c80af025604e407080f7061603ea070d0ab000201442528357027a04ec12c8c3318963fc4140820704ce1e840b180e10f461e4c00a8311062a1e5c3cf81590f35099e16b80df108a215c42480330876099c0844281864a1e620b1c7a9067e1e9209cc4af015611bc1f984790bae0124174847d0a82155c03f813b04a20264057812b095600041cd82c101f604f46258c33066607f48558051045e058c3cc87b30f521e8410385ff08760b3407081390f2602dc05c879f0f5a162c14082f507ca15bc4f0904882c7058c192c7f9100a1fcc21d906904cf04e431f416382c6037c103ca270362318209cc60d027249520b1c2d7108a215c42480330876042431f86410c1a04e43ef821f0442084c3b18853101a0f6c0db4139851205cc2cb412b8ffe223443b88610f5e0b5c21d8033026a042431f86430c1a1b6c203833f10ba04e4160812b109d04e62ff82f3002a1f9c1038289064904ae19981fd02560a2400a87e6825717fc09e83250b260bd42b68279107d01fe000805109560e6c25783f306520a5414b828d048e0b0407d807f0ffe1e3443b88610f5e02740198a1480ff0004028807f0f321ecc3cb87730f3e1e842ff820705ea0b34825407f894a0d5c7f8807f025604e4432878902c6211406f904c827300cc1d1877b013a300a095c7f90066217a03fc07f02561ef4424412b800202741ff823f01be2892066c02f00621fd203fca0f143611445014049827601fc024847908fa111203fc2e5015604ec12b8fdf06620a5c9e581be80930b9405584af094a04ec2b0829904a2099c22180492bea1ad2024c13b27b601242ad80ab02760b9425784a50ac20a6412882670132101410d821104321ad4252910f026a12bc22183f30a8212ac308887f112a1dc440c860107c204ac443801b019a146c438807f00ba14145bb40cd9e5a22542609331204610c402e836510e1012623d855b0f621ed42fe80ab0f5204ec17284af094a158414c8251015e099c22180990a8204f400081c327b6443c02483ab0656084410c8759074a1e6c3cb813907c204ac3d686e70f46160c99882790f3e02e40ac80f70199160e3cd8759095e04f425585a51e5a160c2bf87a700fe1e7c2e1805d02b22c42373c36f0035156e09d821d27b5099e2ad826708f611b43d7426782760b9425780ab094a158414c82510d6a0464133455b82760b9425780ab094a158414c82510132150407f855b112211b413386b58276070a2adc0ff080a0b94000813b0d6a190432181c327b6183c3a182670656086c108821d25e611b43b68815111216a482f82c100aa016407d81310fa9101609d802d038504ae24083e50866101437340cd895e0b1c09e84ab057e4c9462540ab82760334095802d038602aa222c267038503ae24183d101d50e962d485b105821e8209bc13d0a2607d2095c47708e604ec13381c3025604dc3cc4267800204ec026951300a104ae235826708ee11d42558001270e0fdc09d81c3026e201c16d812a84cf12bc09d916d0412095a066c13b082a105c12b40ab826e11dc3cc84730fea00c43af846b0ffe0004028813d01560e8c1c18d7b1ba61fdc03887ed03a62d0403787b901ee037464240ab827612ac000938708e6) (ReplayFast.packedGroup 6 0x1fbc11c8d6a825704f452540f3809204f4000802d189e35ac5dc924701e611cc9ad40f3809208e4419879d05b6042432187430dfa0ac427880cd8d020692065c049027a2ee46d48419016902aeab0822a80ff1fac80b87968093058c06684ab0272012499282dd00fe12bc055813b094a158414c90b504a10126066846d02c602ac02480cb03be04ac2d887af01e60acc15a8101216a2efa079c0cd08da058c0248001060e03ec079820f805a0c92095c1df02c6033423680f3060e0124065820f025600b400080fb095e0b1c03f80ab094a04e42b087a1005e1d8c192884f000212ac228844f020203744d092c5269e01bc2bf8581073a030c0698c008257000407d87b71126216c06f85b10255083e0658163019a11b418381df0b5a16ac42741df81e601240008163019a11b418380fb095e0b1c09d812b03be213c3d0802f020203743b189a1061600042558e0517a61134023839d1bf1077e01683f8825704ec09540cb809200040b180cd08da0c1c07d80f300fe04ec3da88591122037c06588970b6604ae63481b11881032e03f80ab10fe033423688910002058c18380fb095e0b1c42c87b501be099c1f28887094a04e42b08299027615fc94085f5269e0c9cafc80be809300040b180cd08da0c1c07d80f3095e0b1c03f80ab094a04e42b080490f6a21fc42c889105ae037c0838267019618ec22383e50b66191c44388970afe17d49a782f302461f62024c163019a11b418380ab02560124424887701be16c4065412b8002058c066846d060e03ec25782c70f421ebc2d880cb05520eac09595911c0904ae1578e6a819700040b180cd08da0c1c07d8cb8809303cc16c80cd08da12bc03f80ab094a04e42b082990276083c02480cb04a20c9c09585b10b5a1f5444982f901b617d4083857f0c76220c323848d024504ae09d84af00fe02ac25281390ac20a6410780490196094419380f305b2058c066846d060e213c3e185ab090e037442d81070bea18ec2b6857f0dba21341f284330849032e09c85410195012609c85410092032e04c86108093083c079800102c60334236830701f612bc03f80ab094a04e42b08299009204ec1288327026204ac21182d9019600040838109036a027411f40cb800218fc31881df036a08fc04e843d019504ae0008163019a11b418380fb027612bc03f80ab094a04e42b0829904a20c9c09880f3009202e421181df027612bc03f80ab094a04e42b0829904a20c9c316820f01e60b642fe800102c60334236830701f60b1c0da884f109a16ac228844f0866216c0958a96836b06d47f5420f81e60b640008163019a11b418380fb095e0b1c03f80ab094a04e42b082990a82012409d92f30e721d0c36e8643020e042404c809d04a20c9c107884f01b61f54098842305530aa45314423800249ca107c13d0002037c06e823f134202e4426848107ca10cc211800b1b3d03ce066846d095e0b1c0b181390a8201fc02480ab100e1fe410780f2860f0004183420f809201fc40381630f320b6c066846d0ffe12bc05584a50272158414c8541000212ac09d85a9264a170c97982dd061a1d0c12882bf0c86026410780f681e7000407987f3060f0b74af840f38ffe1e6400082a301be16c407d92f318fa32ac63487390e860a9c1f286470c861ff4834809d0ef602e43dc8487024503360b1807f009202ac252835708fe03cc06687f50fe60c1c2ab84450746156c6e08e151be20acc22e8c608ab7156c7358e49056a117463a455b85620abc65c845d1ded155e22d845f098a181c1578c8507463282262ce2b07463922183c04900fe033440381630f320b6c07987f30002014409c8541080a16a497987430c86155c08342a9836a29dc1578a2c836b0ad41588a20819b03cc024807f0002058c02880ab08fe03343da886710b200cc0da41df8276081c50e41b5880a155c22f8324819b03cc024800102c6014409c8541045e04ec16c84c50f4a211406685d5080a0fe43a281b5056206c467c41b5826a0b642fe813b2bd2339c6e081b5055242b40b8825d2759033607984c5108a058c3d2822f015601fc09c854100020124028847f08860c1c2d4845708b6117c97987390ce60c9406d87cb258a01542ab80cd0ece01b4407819d03fe0bdc6f88dfd0e02077a2abca6f055e296a262c4a5009201fc000816300a202ac23f8357045e131422b845b08be182c168ca2714de296c15782d0898b04e42a0822f015601fc0b1800100920144252847f088603cc18385e106ae140c26287a1006629bc52d822b09e21cda262c4050c16117419282b3056a3702183c2d9095e12ac2e28307024213142ea87430c86140c2ab87b710b600cc202455785b216b43d08033020e29bca18822a8a070fe455c80330f41131642288690b5a0fe609d8405098a350a185c1b11a850c1e00080f5060e1e9442288690f9616b406d8cb8860f000407a82d9027a0c942ea87390e8e191c18387b70f261e8424982fb0b5a49bc2f28dad1cd64cac70a4307827a00cc2028a4b10b61f0c2498305000e049a079c4a5009201fc000816300a202ac23f8357027a0b7418582590582116422e80f305e60c3418383090a06155c3da87a90f4a1edc3cf87930f3617f416c8493026607fc3058a8114de292c54d8aa704ba0fe22abc50305ba0c2c1608309061a))))) (q (q (q (ReplayFast.packedGroup 6 0x20ac23a8825094a11e41ab80b5095600041cd84af07e604dc07d881d1fe2037c06541d1809211d405a846f04ce0744171813683a3012423a80b504ce11bc00080fb03a1099e2eb823f847e08dca23423f97be08e460e41d188ea11e4255800108de0e6c0e8421b97ca08e461341d181e608dc0508e6b18ea0ad442440f39726300c60f8451058a213a03fc4a508ea11e41ab8049016a12ac000846f073612bc1f98825105601fc07d881d01be021c7f880cb8eee0ffc5c940878bae32d46428403172501fe0248475104a02d4257846f07e611e4000813b05c604dc2eb81c100a21fbc0d88a15156a1004553406d8092000425580cb01e64e1c239846b00da01fc419879d0fba208441582db026a05bc0b881730436074412c813701b203dc16f80510fde06c454d81070706190400388230c1e021c4fc806f0ec1074602488330bfa12bc09e84ab0b52170c2e9830d0e821d1438790ad03a2202c0fa84fd0a22148c417421b80921e74195832f026e058e15f80d902c501fe03680f308d611cc2558001270e032c03f816f02e205cc0a08139100e1e643fa87ff0bfa0b5409a823f061a086c1978137057e16a406c85d30e861d1432190ad020e074401887ed042a1d7a11fc7ff100e12bc25588090b8616ac12c8e6b01b208dc11c901684370b542fe830d043613f411f88030a22143c3f687f703a6074424183d1070642b436683ba847f13f416a83d90a463f0438581d10e761fb42ea851504721fdc1c18e48843704f429681f510061fb41ec81d520c104e6000813b05be1ad402680e18436070203fc4af09561fac3cb82d500fe038408182df026e16a42e185d3061a1d0c15f864301b2041a09bc0012be1040e000805114dd038601681b10d6a1f6a036c0f308d6032c02484af000212ac2e580fb00da1f743f587970fbe1f9c06f85b118fa01fe11b823900fd01b6000846b01f612ac25785cb08e601240b7817100da01440708141100e1e643f987ff047e037c2d8823718f9038640e87ef03621012036c17102de11ac02480e100da20cc3ce881d05b604e4153813680db0384239846b02de05c4081800101f612ac25785cb270e08fc42c87a1109e211416a8267047201b45c68c6f18fa10342258c7080db1e8400080dd134204c4036815b101901b6000813b00da01340e14267826a17f400085d50c22405c3a2802d0062037485687631342074483a806d101908fe000846b01f612ac25785cb059604dc11c82af056232fc20c8b96826f000407d84ab095e172c0df81370bfa04e43d785b10ba627248eb41398bfa04d434a873b1f861bf415a8104826f1ed4448813501be41a44d18fda81c311ac0b781710206000407d84ab095e172c9c38049026e20cc3da8859112208dc11e80df18de31f4070844b081631c209bc17102de000423580fb08e601242fe812b026a0b6c09b881d1056037c2d886fd18fa1d1415390ac826f17f40b9817102de04f411b823d0baa1ce43a087450d8e1c3c85681d1037e213c422880d02724d2c10884fd00aa148c4298137108e120c1e88383077506fe15582ad18f904ae000846b01f612ac9c380490f3a1e843d78237047a16c47288c7d1cde11342058e5c820712ac25785cb00920bcc35a802d020604ac2fe81bf0f3a1e843d782d5046e08f42d889c9265906fe2fe8049026a0b6c34a873b1f86175437e8107047a0ad440e412b800203ec02488330f6a216444882d3046e04d406f89a31fb6041a081c00101f612ac25785cb009204ac41987b510b2224416980df020626b415889a28257000407d80490bfa1c243ce87a10f5e0b542d885d30e8a42b44e482af135503ce02480b501e604ac0df882504722f7a0dfc12b009202d45ef812b01e6012425784a50ad2032c11c88330f3a1f7416d85431062057440d928923121604414856d106a10cc245823921aa002c0d884270212191436f412b81e6012425784a50ad208f4419879d104a150c04e8401080620c43c19339053e3f9c2d192871d2103ce065804901e604ac3ee879701421f8a095c04902de05c409581bf1066028443f41bf826a012409e85fd05b6175439c87450dba42b417981bf046e0984412881b013a1e0c05d8291016e002c41482790f821234219856d084d06fe25784a50ad239a209cc13d042207d2095c049095e12942b4879d046e39a2079c049016a12bc2528569183901fe09d87eb0f2e01fc30880d9055e00b40d887df0fb60b7c15f832b037d032e02480cb01e608f4419879d047e0fdc23581391056036498280df0256207211fc5410132012409e88250a8602744188783053e4ce42d18fe7250e2eda09cc049106612bc09e8001095611cc235882b047e04e4235847300921e7400082df0d6a00b409580f702c657da11fc13d000201443f781df8362292a0b1c049104220cc16d85a9250a1bf43f787430d6a190c016810681e7032c09e80f302c608dc6b54163809220cc3ce82db0baa1d0c3218107005a06c435a87ee8273172c40e80fb0b62315a079c0cb009212bc252813d01b203cc11b82af0f3a2074080812b0ad236a2095c259095e04f400084ab08e611ac2e1830d057e0b7c0288a4a81e704f46b540cb81e6032c024813d000212ac6b58bb9047202d420683f7270e36649cd8d8e81e704ec06580f30386012409e812b0362) (ReplayFast.packedGroup 6 0x2e400888290ec20f940178a36829f012405a8825095e12942b4883300da000409d825905ae20ac1f9813701ee0b44193832d029e2eb46a484011a6d053e02480b50f3a209403684af027616ac41a814f0f0602745d3414f816e02e47f385a7029d0b5e03684a502763fd422c82d0855b01240df80b5104a12bc252856900da04ec40e82ad1fea0b4422b845905a70b3c16342d197563414699840317490b1e09d8cff29da3102156c049103a1e74419806d095e0004255813b105603ec2e580df0b6231020dfc06d009212bc00084ab027611ac23b82ad103a06fc07d85cb055e0ac462042ad809211dc3ce8473104201b4000813b02721fbc02882ab806628ea142c4af000212ac09d80fb0b9630ca133c049274907460038b28837f20743ce8833095e0004255882b01f6172c06f85b118f906de22881b681c3000409d847d00a2013417680e0836f0ad4427406d80da04240db81bf0832058a0dfc06d037e04220dbc06d021206dc0dfd4231b8106de0368109009212bc25280b508fa15a40b1cdc104723842084c049094a0004255810902c602d408c847b08e220841ab839b0c0e296a0b1c0490212209425784a502c638442b485d708f217745e5831d06ae50dc6fe41638092042441284af094a058c1f995ed08ae116412c881d036e100c5c58bd305662efa0dbcdb71bb60acc62d4163809204244128dfd08022f2a095d4b91b9e10045e0410980920004239847508ee11ac410879d021204ac3f780510066296a084c82b0f3a20cc2578001095620742e580fb01be16c46344103a866375a079cb95046e31e2065cc07046e3932043c66b00ff18e4072406d80da11ec255800108e20e6c257847707e612941ab804908fa15a409d807f047e043c08c81c3019608e43ab8f0d156a32d40d8844d0ffd01fe036847b09560004238839b095e11dc1f984a506ae012423e8569104a20ac03f8087055250fc9fb408780da11ec255800108e20e6c257847707e6012409d810f0232070c3f781b105a101fe7488e9f1d0e10042268bef021e3212036c049094a000409d806d010e01fc0798103016a209408482190386070488782df02c611b4410804d037e004c3c1881f013a0cfc5f74109809203cc0818825016a12bc252808700fe15a4419806d0fde06c408482c7036e3c3455a8c1d07fe443c74f41b7904a12942a188311fca3fcc154840308023a42084c4a500020d5c0288a81156a100c50a4103810e01fc02480f310660b6c036816d000212ac9c3847308d620844158163054604ac3f78051036206ac0db8103156a2a6c1c1882302121904321870f0e861bf42d4844b0b5604dc5538835064e10242fb8a8109fa143c1d08525105d04260849377245506de2558001270e0fdc16d8541081617543a186430f0d058e4158833095e0004255881d0b9603ec06f85b1197104ae25784ab05be04dc2e1830d02c503ce024812b015a021c03f806d027a0004255813b036e08fc9c3847308d610540e88051009a08640e082df011e437407d80f3046e53720e8c0cb046e0742095c08700fe01b402484af094a0004255812b04ce15a420c8415270e11cc0df81d197de300c0e88a1484cf021c03f806d00920004255813b036e08fc9c38473082e06fc06582390eae3a7c55a81d183620e8c98841bf8002003c026412b80da026411b800f047e021c03f8049095e129400084ab0ad210549c38473009a032e53781b1098a4c4204fc09f046e08f4731409f983208e45ee408780da01243ce80cb010e1ed404f84c109ae13643d987a3087e06fa04fc06d0196021c04f846b0f5e01243ce87b505aa04ac110813d0276066c194827b053a0a6c1d287b30ee6174c220933e813f1ed411080490f3a12bc252813d027615a43d4900b20ce1ecc39f8285087618c40df84c103360a6c3b9809f204904ae11080490f3a04f409d832d0336130426b84d90f661e8c21f81bf0f6a11d42ee812a837f0a1437885451395032e024879d010e1ed416a87b100da04f400084ab027606dc9c3847308d61e9406587af07b20c9c197832d033640bc26081bf0e161cec2e985d50b6208e43d084c505be040a0dfc13d0a421b9427e81f50f3506de25784a50ad204ae05a823e819701243ce80870f6a0b543d8806d019602b405a8419053611ac3d7812b026e1e842d88e6b04723ca2095c7a507b21ed4257813d000212ac2d485cb0b86174c186812b0e81032e3d887a507b201243ce80870f6a0b5403684af094a04f400084ab047e15042b485630baa11ac14e87410196172c2e1830d02574a5c19980510f32084c0d8879b036e292a065c46b095600049c3813701f604ac079408780921e7425784a5000212ac237847508f20fcc1cd87af016a1ea41ab8267047e177409b80fb1fe203cc11b83ff1ca901b602484af027a0004255813b00da11bc23a847907e60e6c05a807f0f3a1e5c3d7826702820a0c3cc82ed026e03ec3d08c4b059605cc04380cb0f621a64070875881970bb409d821d0381021e15381be80ff129423a847906ae012405a84af08de0fcc00081d1104a20ac03f832b065e032c2eb8087057e16ec07b8835055202743c180b70172206c414858d0ae20f9478742a997de50fc606408788de01244158475104a129423c8357016a000407d881d01be021a065c46f0092)) (q (ReplayFast.packedGroup 6 0xba447a82e312760cb41938011127a02c40298949011a004c4a785db08ea177423785f70b4e251c27e894b098603440378940811b023417682e901be253c009c0b105da0ba4008893d05de23d4171893b05920cbc23c847508de24fc4a189470872004a06fc3270bb617da046c46f011a130417682e9128e034627e82ed05d2004449e805312920f7405882ef11ea0b8c49d82c9065e11e423a893f12860cfc21c8013129e145449b934706ea1c4a046c4fd09820bb41748011127a014c4a480b105de23d4171893b128211bc4a3847500df250c21c83dd026a120c1d3849b0e26191410692e720d224bc45e800f0509014e05882ed05d2004449e82ef11ea04d4171893b065e014c4a5843f01a2253c046850f12820f4c23a8531098201bc4a2846f128e120c091849b1216191483480b9050901be1e9835b091215aa009c3d7026a037c2d980eb090a0aac4a0849b00aa19143098013020e242c018806f1179034617682e305d224ec17d8011127a014c4a5843f01620bbc47a8135065e11e4237893f0a5a251c1eb84fd0b6612143a8408d865e14b2029c32f011a0bb417487ef0fe2014c4a78105096214b427e850d128203b42ee80d081db123c17682e305d224ec17d82ef11ea15b42f4846f0e9611e44a386e3127e037c2d980ec820b0bb417487f10fde014c4a78011127a0bbc47a813505c624ec2a980d10ada15f44a2847908de10d449f894707ae1c42068c32d0b4502c617482ed0fde1fc430085fb0bfe25244a7805312950236268853080a70cb419385db0bba17dc2fa85a70a1615ec26884b080270be4092401185de0bb417488f505c624ec164832708f2176c23a846f127e251c06f81050c7e19047e186310c1e014c00888f51286236400980d1125d014e47a893f055a24ec4a380df128604d402988bd00620f6c04680b111b2280c50d898b087a16cc34d894f088e11242fb8a11141e082e27b9240811b0054046820b125d0ab61428015002224bc45e803107b6082c0464105820e04140188285002222f2091c5ff026a250c21d86150c8e24ec17c80db02450aae1eb869b1f86041c0168031012e22f2142c28511b202744a142858142026c46d4267803e1cc4175804c84670a7c2d1408b87c2022a107cd191bc606fe0d88a8c836f2c246cd8d54836b07740ea8b2682ef0b741848332827b3dbc36a873304560fac2a485b482770c3ca7b413986ce02fa09bc22f2c09042624f913481c310ac9c383ee81bb112c27982b122b60fac3698f491f7654b40d3406d800e2d52024c007164900ce0bb81308003000409d806d006611cc23a84770092038402880dd0212219c155880681bb12ac019847300920384000847700a24e1c06e806d02761e9467c8a3b086e105420b8d3f04762e9a084c06d0276339c09b8109095600cc000938707ee0374036813d0276334467c8d251a7e13cc11d8ba7082e103421b8d091a5e002c1a08d18826f01b409d8cf9027601b46738033083204ec08484150a82037416a84ab08e60124070800108ee01449c3806d086e17549888745035a2e9c09e813b006611cc0368cd1021204d406e82d50bfa11dc23580010466026c0808c390f1203dc856803308e602dc1308836821300cc239804901c2000423b805100da04ec51d4049806611d4235806d095e12ac09d85cb0092042409b8139036e114466d94ed109d04e6019846b041210342558001270e0374036813b19ea2e8c11d8d28826f00cc23580490412103425784ab08ea172c06e806d027633fc5d6823b1a910426019846b00920824206800108ee03ec06e806d027630b461e823b17110386019847708e604e2024c4ab000200cc9c3847708ea11ac03684af027603ec2e58285109e06fc1638cdb056630aa019c06d009212bc252813b021211e4237847d06ae0fcc05a813705a200cc3fc80e1038500ce0848479027601b42528357009211f405a84af08de0fcc09b82d110be1ea400081a9006601441074137895e042423783f30956000423c839b08fa01b409d85d70bba038409b81c301f630cc3d788610ffe213c0198325036a140a084c13b009212bc252856900da042469f41bf82760b4a084c049021202d406e806d02762e9c0a7c23b19f104262578049094a15a406e806d000212ac09d847b08e20d5c1cd83f3021234146788d0d1a0608ec5cf8267021e28cc617844d086e2182084c4af08e20fcc252847b06ae01242b4806d027606fc08482d110be21dc1d1814f041f083c51e414f89560004238847b073601b4257813b023a044c0a7420f81ba01b409d8a05047628c2084c109037e13cc257847107e612ac000847b073612941ab80490ad201b409d8267021e34bc69f8a3b187210dc7ee41bf89560004238847b073601b409d8d24821301b409d8ce681bb06fc06e8108837f01b402484af094a0004255813b08f211bc23a847d06ae0e6c41583f3104a02d416885d70bba30cc09b80fa81bb01b402484af094a0004255813b037e15a441280dd08f611c41ab839b10560fcc168810f0236053eaae8c3281bb01240df8825095e12942b4806d027602d4156814f01ba3fd422b82d081bb06fc02480b50f3a209425784a50ad201b4000813b10560fcc23f82d1075a3fcc0e187ef174e02743c182d701ee1f0406e820f14390b5e03680490276) (q (ReplayFast.packedGroup 6 0x432c1ee47af874613cc3cf910502da19ac0b381c907b91ea622994671e361294251800b29663d3c3d083a328d613cc8828453273e519a3d2d4df28491e7e27983a327ce4c82229d46b093e114ca378007296a4b4c00594b288a7129422990270f41114e3d28d391e3606c43d7945328ae0abc3d494b5001252cc2ac94510f3e525460b83f701a6114c05947af89461eb601495e68f4b127c3d294b525a652cc3d6800b28dd1eb63d294b50f53009c3d3c4a32bcd1e9634286571a72001ca379457272608bc11b8c170f47034cb0147a1956a12cc557479f9e360ffc69c8237260a51aa3cec30902460afa0bbc29502ed020e012808284db00849a6826d025245823cdc40317e51e6635981668f2f0084aef4499809601340d484988f2b0edc0ed8fb08f27104420984be8f231644903478d856a1422213d12f083e109a3c4c7890f1a25542a489588f1b151c2a289568f1325344a5854312851e1e0038d728f071e0c5b644278802109a3c1c0071b391e0614d92c08efb1dec72e84511c891dee226844f1ca11dce13285508ee30acc93a476d885e44ba3b3c0071a9d1d8e12080168ec313c42798e8e8ebf4e9c38d4759800e35ea3abc44d29511d468d38dd48e4b1c94a2d474ba742401a3a3c4430e191d169c191a88e8708f499d47418966139239fd1010e791cde3298f6f0caa18a4200872ba62e0292008c467284e00448f8472589763a7a17cd00906de0be2389d1ef0ac51c46217870f8eba034c019470b800e2c5226fc52b09bd1bf603a81308a17084410a804e84db0794136850a860709dc063427f86f257aa06bc24701ad04961818124841b04cc10640cf84fe033a338c5410ce110de20084368de313bc99746ef89de456a373c37907490c1e01483068dcb0ce4acc46e3a81e4b32182c4ef214d049e1828126861700a418546df89665412156c53d0559101625a84048dbb14ec24246db8a6a53ea299c5990a6612cc2b082e92a191b361578226892f4f2430484968d8f411419c80050032008c8f546b589e6365a043c2af010e069a34dcb1f0d332bec0d889f88d2b06c458f46819a7a34941d98d18892706c48fc41278926049a33cc1b11c1d19ce00780be892b13cc24a46718b6210042018e268ccb0ffc91e41f5862a07d2316c62d1c7e419467944598786509a145c28b08b119165ae8b41074627e2321cba703622852320c00b149518fe00d829b003118ee147829b018518c662e842118bd0ae615c86928c5b18b411b823917f518b668e8ba08c470c2420582be8c2b549c30a4617862e0c242e2405d861246f202dc05b00ba247a22cd34308821cac812427388b210341f7426d84e609b4199461389f211841ca4611804e4d82284c4e92926076c28486648c1f18bc7cb91948c1b113c7f692d88c17414415a80868c0f0e8ca3c8f768c03087499845fd82161bba2f4c3e91635179620b83a906ad17760698018840b12e410245d5a7224d5a2e9c6171eaa00ec1a480ff26251706699823b19ed16ee4808332826b0c0409a45b38442066a095cce319d60ff466e41038256040c70045b197b62f8c1fe8bd48b5b2e94608823917b516ae2258f468b2f1a9435e91dc8b2708f4892817327f21c6a2c1c371252516061b885e68aff103cafe457d821602b2271c3310b46127c084822109c515ee013928a8adf48bc892456b88e201322adc2372631155e2e786d51ede13d429c85eb07aa171422182a31f8a0faa2a9c53d0f0114fe25c91748a5f3fcc296c4a107e11496277853e8a4713bc1da853e8273034c059824d048e04e2290d2ab0389143e1fe95a68a1b05a4ae68166827712840b4815302ce04ec0a8450bab3e0c84199450783d64b3a281c4f124ed13460f6928d062605aa266c2b1230912be29e833b1f9112ae24f93ec884b062c212449ba3c611a4013807908da0e62247c1210917107c0634091803e04a40488489866644548b04091803e07a4048807a890f0d441c88368890b10a49d9445d896a3f9c23990548893008c9454447897a4f5a222c00b1bc510fe11b9392887b002458f443b89f2242221bc23b29ca46c2213c23d07d21b3c3128f7f014648ac064816d125910960b3833506fa40bc00d95e700d20104082442383ca059220ac6d30d7a4382205c327065e07ca202c37707490fe611c81b121a90f862c891fa87bb06c429343db83aa48721ecc28d04f20c9c12943bb8bd613d495d43a7874643421d2c4171fe50e7627c853524710dd69678271062a02fa1adc0d3067d0c3606980b3015e4bc4186433f86fe0072192c0d307e611c4057431da7b202ca186c2e704a50c2e0129382860f008454d42fb89de387a17cc41f24c90bce197833104a50bbe06980af016604340748253051a02fa16dc3a321c50b66217827701864ce42c542d79a2a08e476142d5894210b4266928685a710b42158eb885a3104c8f042c789424eca156c46107e50aae28e90090bc2464a142c5eb09ea1462106c5fd05f2476209ac49300c6141ca8341259f8e19e40f04123864e0cbc0fc41079ff2084419381f8820b085404b40ed862e17d2075c237047630f2058c40901620d5a06fc00b1929034619585f48163102425083f2813b1df49b0408ba5ce188c045408d81360274413406f8a6e104c1f8405385b61752009c22109b214ba008c2ef05da) (ReplayFast.packedGroup 6 0x4d5c2cf83431e1a34bc0d8878886870efca13863d06d20dbc9bf841f00024cf404e839f0e6e13dc95d85ed0c224b1419c935708f211ec2df82f10e9e0d0c3ad943f244d1d6e74b8bef1d3e3a8421b8e2a86872edc6cc83e90d9e3d541a18d7a8e9f079c94f83328e6f0efc31e84f70c22095c3c285310a36145c2f68641223607ca31ec3bf0c7a13dc13ec45b0729083647c88f711c223f4479827d04191906a7b934a8c7b11cc2e7c47b216917160038b408b5f35dc0038b3e82fb3fe40e2821d0a3505ee0bd817d0665164e9e485498362195c30490ce8a8f0ddc8794267811e099a2a2c077072200aa2a1c54512c2258c2a189648a8b151c2a2897e8a8f151c2a489828a8b15144c045738a6a17642b1454d84263cba017c8ff117e00bc49c43e7889a10541f344cf9cf24fc43cd8ec287e3001c4fa4363816e01ea1afd13306d2129439385dd00d651021a6c4030b250c1e0388a6e85b3102c28d42d5a16e526c84c42c78c1e4c320cfc71d0e9d01c625284a3060e01c450a819f067a12d4a2e8005069a05b4163823b028a194c37986551f2e193c38e86ed1efe2abc1b1854109420d7c55b82d905aa2a34553800928521cdc1858a2686bf0a8c16384a1093e1644892854d0dea133c20085cf0b5e2a9c55c87d30b8a0d7c2f08572869b0b1c0b4825b0ef2445a0cfc071142a0c1c16385410942067c25f87a702fe18f40b480c90176096ca2293b3154d067e1638071142a08ec18383630f6a4eac12d90f11ef6067c52d4071860e0b1c2a084a50946001406980710c7a12fc8ab818b020901c6069830729a60b1c2a0833d096a12f4a2e8aaf063a08e41fb834d00e2096c13b822929ca2ada038c4a3094a00142ee816b00e201a41b489f900122a32183c2c70a82292c1f8945d150208e425a8aaf02e64eb412d8265156e0c1c1cc457781a6177400e821f00ce066c19482950eb602b21b1c3630c8227e452d87790aee0fc4525457786c619ec7bf86850f4a1eec2bb814502da05a40b390f704b6072455984ed1fad1e9619e82c70a8213049e484bf281e2aca3bcc64114b627e433d8f7f0d0a0b1ca2e8a81047212d40a28aaf02da05cc9e48a4b21ee2aca320c67b0dd61a0c16385410942001c0048a4b151a1f4c27282d9154e2abc55b860f0b225174540813f0472109c2a78a1507ee0c321b1c2c71ef208b43dd945d1476096c1b1912114950b1e3ea82c7156918f6885817f020915de3dd823908a50fc61b18aaf07e22a9c9228007001627e43bc8a8d06f600948798a9b144e530487d43f180161f4a1b1c3630733002c546436386c62adc2bb8aa707e2107c8048399058e183c55a457786b21f4a1f8c2c7156a164485b86d10e3a15dc1328a6e86c710bc8048363073312741cc8a9b077e296c9868ab286c70b1c55a87bd0c1e2a9a183d2a92672535a163c63d149612941b18a8d058e285439383f1287a1f4c55380d3292a4f8c32b849d060e050c0b6810502cd0c1e52d8363151a29bc1f887d3154e525434282c7142a034c31e864100aa292c2528727033e13cc116830704b64fa40b5463d894a0d8c546872707e21f4c55393e3093a001c3bc839915350b1e1f88a6f06c62a342a08453287a08dc16387a5149605cc132863d24362ada3d2c2c704b629bc1b18a8d287a05a43e9816d0f4a2a9a163ca6f287a08dc1f88363151a150422993ad2a9a08a4553867d0d060b1c38e862f083e10a41a39177156d0fc61b183f1142a0ffc3e98aa687e312941b18a8d0e4e0fdca1e854108a60fc40b681731496059c2afc0d302090fc61b18a8d14de50f41f88a4b0abe46aa320ca4b14b627e4040925915665284513455fa87a128424f822f0abe09340a293ad1efe096c37a816902d61acc0f6861721522aca1f8c0d3016608bc9d6825b04ca4aa455b439989e6296a1b1d43d0a82114c25083710c822a9c1b1841f07e201bc1fb8a15068e1aac32b868500161f6452543638a821904553845306e250f41b1839907ee104c1a3800b142a1aac52586850fb310fc53743998fb2002c5258363287a05140b681690c822a9c25083f106b212cc19e838581760cfa1b1c54108a60dc432786551efe1ab431786f506c641dc004838507321de454d47d9845e50f4537823723562852320c6410a82114ca1e837114de1f6420f8421156e4ffc13b816d206e28541ff82370c791f662a0845306e2129425185811f4228541fb800501a602cc1ba824d0f321acc08247d5a8aa2ad23e9c5591519041600b806902090e661cf849f07620e141cc8a9a8fa313c42778a548f9b001c00589f08f9714ec9d947c9883e422a3e3c421211d108e0c184228f8b0ed418247c380524a2a3e0c60f09391efe00093568f7b10a416347bb955e1ed625b8a3a8f5f0ff481a47a984721e86279951088a71ea4a5a8453001252ca229c7af0f421ea4a5a845328ce1294251800728de3fdc2ac945328ae5144a6a946a8f5f1ea4a5a87af000e51ba3d7c7af0f6a52ca3d7cd391e36114ca3387af0f3e51aa3dcc12120311ede1fb91aa8f5f05b40b381c90f5e51aa3dac7a9001252d23d7c45328ce3c6c1d187a9296a34e427981b107ba172433583b5220a52ca3d4c7a928de51ac22994671a723c6c25284a31e9e1e841d187af29661ed43178f5d068a0d749a847b58caa19ac3d9d3210f63)))) (q (q (ReplayFast.packedGroup 6 0x107c9054831a742482a415c20710420f8c6508c29188230cc277882b186220be21092089057000462084ef093a3d741c68a1d2bb25322414c001144e3d3c0048ae4904b0e8c81648038002200a411c3a320ed20866508207189e329440c8c6101be207e24e8f5d202210ac1d8836b270a0dbc221881d8d420fdc1f7481b8016327240cc4ef09e631a2403c42b09a5081e6428807187232846568c4f100a1bfc24e865702e6002c0a180070352081c0168c952956441240ac3a3101f3d6c8ea902c901713fc06f4807900e32144058cb6901b002c64d480b9942202c40680df1892314c621842109e64852406ccb5100a1f02405cca1189e3184402800701be000424e833722ca4414659839f074647e4404c1a928f5201e62787f901bd20162798c6090072b6c7a78a2082c306740b047ff800e2baa3fec1c905551fe68c88ca48803100411d95728fef0fdc3ef47f589764f5a3f9c001000a034c00f8375277a02fa3f8c3fd24791fbe1fe823927c64e2a3f6c16702d2072412d870720de4cda3f5c12f00f5173e25c841b0b9e0d5a373c4bd0dcd088e1bc87e0810b107c3e94065832a4504042919700ca01ac11147e7846e0ffc81c47e38bba1f8c89947e18bba44cc3f087e3843e0a3c0cd47e180021c9c2bbc5772031011e80c80470bb91f6600087d887b300048e64067a06e1d7418882790486010ca05403d80021d740698005206e0c4400b83d904f2019c0568331007a4b223efc22f23550c9620883248fbb10a416cc40f05b1134e29b84d30c951f6e15895be8fb312cc7a047d587ee110c1f74711885e481438880750eb91f4e81b875d06221bf480447bd84864ac23ddc16723ce4cc23dac27727551e9621090bc8f3705b41f047898002409a3c2c00106f2121c3934423800242c421186b32bce0ccc0b2829702091e0e0ed8fa88ef311e41cd475b812a060c00b43ef88560fba3a7c3b324211cde16e82c08c330ac430c46ed801618b2354c1b123e91a8e8af80b28c8f1924093463d8c8e049a30dc2510acd1866278901a8c27001c5934611800e315a305c1b114dd17b60058394806700cc06045c18b82179ca9b8c608bcf0ac41578cb88b83370473582b518e916fe09e8f868b5b161ca46858c894b41541bc912f094a02ec3634565856608aa1b2d12906ca44ba296c42b0a590d961b2841706a114b6208852d06ad07762b281dd03b6354a2b2cb0703aa2c62257c001095d02c622a80b08a5f1044297454388da0efa1cac3951b724d7c62e43958a860e5415a8e428a8731b41588c9c8a3f040430543bf88220fba1cac2b3055e37aa1a5cfe329c50d0e55381b11a5d0bc69768c7e85b312e429b94e308de15fa154d3d5016908861bb853e81db03b4110427d8c363d4211ec1730ee5088621494f481c707248ab40d186f24d52017c4f7077e00bc9b380e322820342106c0071b05034629880d1257507f60e4868883872c6c0038d5482fb2dc40038d9e81db03b40179361077e0da401184f703864d9c0fe817d096e5014068853083fb1364881417d82a24aac0be41c3a6ce038a076c611005e4c2c9b0802326da4dfc1df84f725764a040768b69154e34bc6fe8007036243b46cc40ed9e2213c46fe40e3805e0efc27b851b01da145a06dd41b00af015c15a82b118d5015e7f48c5a806f02ec082402f80ae036c1df836926fe107c1b7802f006e179c6fe402f805e0ce400084f70a6a12c4aeb863d00ae036c1df836922ca3ee49bf841f06de18445e58acd174e190c606800717723e841fb827d06d24ae41b7839f08f21aa4a69822f013b16942b24057877e07f201bc4f7077e0274aeb8339000213dc017853509620c1c06d8fb9077e0da41b794270c220d1435286190c6a070c17a869b0362040401b805701c60abc67c41c38672000427b802f0a6a12c4aeb83bf06d20dbc06d83450d4a18641838fb9284e3d4461c86a9046e31d206dc3bf00020ce4017916509ee14d425895d71f72070c21d85410c7a509c30892bb258a116c1ca847b060e1c94a1a8dd317de2d040d8810111c2018447d402f877e45041df836909ee00bc06d834b04f9036e1df80db03fb0ab4239861281b70efc1b4802f25724dfc20f836f0c7a13dc06d805b041a0d140fe86a71e1e4524793420d80b63a4474f8e971d42053cab141fd868a1a8c7d18f0d1e0a053e38e86ed0a3d036e1df84f7013b0e7c13e405b8552016c74884011d3d016e1ff93f6805f0efc27b845b072a0ea41df95d709ee184401781c3287605f49eb82d8805f02741df84f7257616fc3089427258a17b4aeb847908f611b41cf873700024cf431e841d26fe0ce49ab859f083e16a40aa82f10686146c3cc82230a6207f4198822104f21d6c11e80db0a861e2417a869b11ca053c081802f00b6018c45a414f8c8606c40a740db8b8216b410680db172a436c64440dba4d6036c83e45c182063e8c6eb45ad836234fa11ec7830f120bd447285ad047a17021a1d5d7077e11e423d8737013a13dc95d85bf05e2000499e833926ae4dfc3089427258a17b41cf841f0c7a1d3c1a1875b954e1de43ad8a428ef328647d14343877e13dc95d85ed0c22509c9628001267a0ce49ab937f08f211ec39b809d0b7e0bc43a7839f0c7a107c1a181031bfa3e8c3ad8d4e868718f439b815508f2000499e841d0672) (ReplayFast.packedGroup 6 0x103c7a286ff1e921a1429f852d0a5e089c079452f8a5e31e229fc40f0dfe1a147a28f490a7e13946558227195114fe2728c708a5f3d1437f852d1e92195c342852f044f08e4158922d23be089a297cb8d18da48a4510883f110d103e6168c41187a30d41678425186e1bdc37f8f4b0e3a1a140e4816702d605b412d83e1222e42641b78b89083e14ba17ccc2b18be3164a2f84e51715088627180eb040e328440c82c504420be42e7849d1f2e14b49058421171e31b21a5cc93196231cc21087c5060a40cc571942b195d0be611084e319422064162820705f20d2c37f86850b9e0b64638877725f62e421a5c207084a0b1217cc4b918be316429b9169081e14fc2bf841f08de40f41a591d2844303ac2718207194230c46158c2d1882088422584210f8a0c1480a8ad5285630ea110c2c5040e30d421282d881d732842718819058a03ac61f8c7b101a32f411c8877040d03ae1038ca109c6206416280eb04420be4186881b0a590be627182c5067a512c17c4221858a12e4110452d972e517c63e4415a8be2e2a110c27f058903ae2718ca110320b14103822101d610548b9877718e23df46544415a2e6317a075cca1040e0b14271822104b230d46158c2d188230f4215852d059e44ec2cf8257171230dc075895e844320641108c5f195631c47a28f4910110e961f188190c62482463442f987c6081c6508819058a31046198c3d082a30dc93885250dee2e241d882f9074910561bb840517121054a48422184421f72271c2c5040e32842ce85d7196e30e463a84e3172608dc3fc44e3900a30e427184b910ca106c6598c9508421aea079c0f32a21224ea6980d3247a0fdc18e430d882e0c3243bd511187d175e6508c3918ea081c16285d7196a08e43fcc8052a21175e40285d728be2e4a2ebc4b9080a106c2eb95fa8b3b0b141038ca1194a081463a880509c630e2272c4110619138ea948cb482f3138c0bc42c5990a21dc27287f90b3a081c6508819058a2064414931f19650b16ad18277269a4fa40e480d3172e2e2c1628f4a90ff13ac414487789ca16743fc8207194221dc3da887f0bd613d4402928d2b462e4c448c27727d521fe402882910fd21de98f8ca1100a20a465945bb822e012a2cec7f909ca30e46428ca1040e16742dd8cc11942112c277849d1ed23e5c1b0920a8b7710844178c7d2aa2002465d8aed255a206412d923d2a221f9c1fb822f23562e5a2cec207194232dc4028421093a1abc7cb95b7247a48541f683f708860e0c6598c75196a1674656438386e247cc1c1927c8b3b14d425981852a2208bc2b385690b3a17642dd86e890530eccaa8903507ca3da2272cc39192a20a464244e18316455c272837b228212cc8d784e090531fe41038ca1100a127463a951127c608bc11b83f723562e4a3fccca50f961fe22cbc59720ed1fe63fc8ca4901313bc84447f9996e3214650882910321fe443b86ff0c1232b440c8c61192a47cc2e08009073e0e8c40481a490ef328410388291872206437f8657093a18bc27f842b22e2207c29b836f18ca21dc9498c6317160204b0381310eb9223622b916c905314f46508805190a13fc29e8828910f002456d47f98ff2221c10348898caa1a0ca428144910f328465c8c612af2182440c8c7501c648b2331c4ef0562198c12d82270cf619fc7bf8f49028a432c916466389de05a40b5816d03920514331922c9107062cae7487798d2319462c87ed04724f3a3fccca50ff2321443b8ca090ff002457348778a7a2014414c33b192a205441446c189de1b049c24207989e081c06f487187661492405d0071eee0e7c1fb83508877217caac420788761db4103443b840e202c21d8ca11972037c9ba852490d308e41fe8f9a906708dc114480b994a081c29d880a887710ec64244dd82e6437a21dc0df087630e46508cad02e6201437a8f7f02860bd4003885f15c910ee41984dd01bd0006000843a8d8f00043634867800243122eac0010ba92196000915490c700047a046e580021b92077c00101dd2186000921e90bf0004aec485d8002411242dc0011fc12166000905690af000499e485380023d3a427c00122c9213600091c0909300048df48478002431a422c001201d1d2600087488aab00042aa484380023fda393c0010e4d20fe00090b0800b000400244b1800212c226ec2071942201426e8007196a00041fe902d15ca0e8caec8a26906f4864896458f8b1e152a419cca501be081c29c84fe89bb000419b916509b91f2e21687ca90573dac1ab4207840e313a410c7f726dd15de3f18576903713bc7c386d506f220ca2a1c3f71fcd14b6296842b0a85203625c827e860b0ecc1824207996e203461c82071942206c4028cb5195a1bfc0b9865707c248ac1b7817318c22e4c00391f701a62b949348a26903712e413f80de901b081c22e80de8fff198c7c947dd8fba45a2103cc85040e3284410881b18aa20340008cc1089613bc62a849d1eba0e3451595d90ffd206e10388211942206c62b84ef105e3ecc624481b840e2084415881a9063034c05983f726dd206e650881b192a20be277882e905720ac1038821194220c465c84ef08961bd47c3849d1efe3d5436a8f5d071a32b40b98143035220cc1b78345073e001ca3d483390660daa418cca1197213bc7c386d5106120d61588f8c9067)) (q (ReplayFast.packedGroup 6 0x2c25a833501a217743df85471bce3f9c11c83f7101118ae2bf80eb06ee0574315854389e6150a315c00b02ba0cd4427857f01d60ddc2eec33d0f9a20621bbc15d001615fc22e8eb282bb002c0ae804d0afe03ac06885dd06ee18ac3a893c529f239f23a8c4f3055e113443491a91da118ae25984f50a6a218c27e84f3055e11347c6880d1da6107c2f5859924ba3e421bbc4f3055e11341bb862b293a3cd473d462b90d23cd479043778a6a0abc79a83771d9d17760ae857f01d603442ee94f91bc517762ee862b0ea2372a315c44d0c5613ac7d5949d1bcd18ae6f28e1710be3e9c1d18a5c8bbb14d46f18377a93a139c3ec415d801615fc075804d02ba0abc068837707b753e475943779e6a0ddc42f8a9d036247e477843779e6a3ad20aec57f1b9a03442bf85dd14aa01342bf80eb01a20f6c759914106f605741bb872682bb1fe49f194950d0618ac3ee87ef02ba44c22eec85f1bb90f6e2ee83db1d65177629a8ddd0fb2139c1f3c8af178901360058dc10afe0344075804d07ce13cca4e8e3a87cf38d41edc72722820dec1bbc06b0bb9013602683e7089a13cc1ed886506ee2f5c9388e3e87b713cc19a845d205e214c71e839f14ce4e5c0d883da87cf117471a404d916a01341f394f91c450f9e02684f509e611347ca83e307fe16c45eb85350fb10136226804d1c4638b48a0885f03aa0ec444f8a64809b13cc226804d07ce0e8c45b8fa507fe2f82026c85f17ae0ffc7d2839f00990f9e5058a6707fe0f9a45bc4f303620e341edcf5f07b522d65ec8e251c6a0ffc45a93231c9522d627683ff0e9515ae210900087cf0dec89e841f07cd013600f808f10a615ac026847710f1180642f8a9a832f065c30048b187463e9a455c85f149d229ea5391a89017107c1b792d68f9b13ac2a1c543228e3f3a3b6c57f1be11d163938ddc8d2b110c7b342b99ce61d2453d40d18016229caad8007057215fc3a280eb0f9a0344405884702b61db44ff40d18afe1d1407582b9000e556c453889d0f9a0994405884709e63dec0ad88af04721a5406889fc901715fc3a280eb0572001caad88a710161f365a58b4f09e605cc8fb88470f99229e15c845d081d1a564f18749158d0ae6005857f0e8a03ac44e800705721a544538b3b066e210c0ad89ee914f0ae42bf874501d622740038695114e22ac19b884302b6463c4fa48ab969a0cec421815b0f99229e15c857f0e8a03ac44e80070d2a13cc453815b115e22a411788ab004222c2455c4f302ae22ac4f188b3866e15dc069836f241e02ca453c4f3114e008445788a9045e22c60b88727158d22a637f88a91ef522be11b942902ba3dea453c8ab02b644f4453841f085e278c4ff82650fcd22ae4f8815b836213cc37f91f70c12056c29346958d2a4e3244dc6550d0651da34ac69516b6226c0b9938323ed1a5634a919116b11a5659e869511371d244f94695866e06c48fc8b5f109e2d841fc815d0fdd0ae600382b911562c54005857f0e8a03ac34a8b17231e2c6a34ac57f0e8a03ac44d8694915b0a742c44695913a055c58b89eb163a0cdc1d1817327fa2b0c2bb836f0d2a40aa455c007162a22ac0058b1723222c6a455c89d0afe1d14075800b11362c5ca9288a7158522a632b815d02890ae6003857f163105c6069857c82df08dc1ff80a90caa1a0ca12814702e205bc15c40a98c5e3e5c1a4834707d202a41f542b9845208ac13082b8886b491c8cf8f5687af1c9c5f840a9890210d41eb80a8914f0dec452c5dd288244ca451c7271d7922861ff94ae913f06c424a489d800e2cc244dc74916a1177e1d985de8e8b002c003874523222d4227fc4ff1d692266204918c912f107c3ae489587464ec2179c2f32c05224e215875c911b14f4446437d88ba0df49aa8ec2910f17ac29c84f52372187a404c44d27360fac7c7880890ef03fc415cf492629206e8fc8eb49033379422e8dd48e8b002c3a245778aee00122c7c58f251d123e12d848e8e8b547c2bf800716ba2d442bf8744901b3b3cae18ed29017055c5ad8b2d02e60de43f0920315921dcc5b1437786ee43ea404cdb91bce4df46f447ff800e2d723fcc3ff07fa301a395c2370e551f7660380cb1f151f160058e368f4b31740178c6287cb2bd40178afc8787337c0178ce885530fdc1f282a887770f0c1dd46bb88c21c3234cc00713d915fe005857e8c632d9ca2689f48aff1e24318857f0e0600bc003869923f22dda318c57f0baf1c0caad45d5951650e471c459d84720abc7c1457f90ba103a26ec4ed09b914fe0038b4c8a5f001c59d40ed855a459c29e846109f203b2296c4ed03621ffc0a344e382da47da076c4750b9603b42e1440f800e2d421d2c3f710550d2e7ae938485f308e499d42cd87fe2092113c22715c10b160e493ae85730b3415c422790a62892110c379225e0da420f83b11015081e2218fbe81d703ac1628207194231842798335187231d49ff816d04ee47dca2f8a270fe62e4a079c33510ca1752075ccb701d6081c65084e310320b1411082f9074a103c212834b1e8a1bfc7a486850a5e14fc07982270a5914fe40c83a5084a0d2c29786ff0d0a3d147a4853f044e32d229fc893193914be63e8c7918da21c43d287c518ee096c9568ada881f0f8c6168c41187a0b3c61985be85f3088427180eb040e328440c82c505f2) (q (ReplayFast.packedGroup 6 0x3442bf8867004a03acad680711bc603440548209009a055c1eb86c3115d01c610480a906f605cc19a804d01a215fc4338853004a03ac11182af0baa2a1c038827e8bab51340d886510ca63d247b7874a8447055c6ee83790446480c5e287731bed14b60d8960886f703440268209015215fc1bd8867004a03ac19a885302ae180429685cf04463b2c2ea8de08c0322bc27986c31bc114b6509815b179112d627984eb1bc20db4704437b9bde0dec758416f88661852054c20901a202a40b784b502e614b430084f3001650a4540885f0d462f9a300c52d015229440ae885f01a114b6005816f0152082402680d102ae1804279852d115e1bfc11783db0e02217c10484f3115e2fdc351c4f30dfe0f6c0d480d10afe023c35185fd0d491c0627981bf11662852300c0a901a218046f144b58152013406884b514fe217c73b44b5801608240b780d1009a02a425a852d045e13cc457870110be01340ab88b314251c0627988af15162fd406985b186fe49a225ac5b11bc105be054800b01a215fc25a40a9801602a40ad8dd301a202a40ad857f074605bc6f1833721e60db41b7841f068a1a9c36a871f108a03aa0b7c209015205bc0b983a327fa056c02681571bc61c045e687e106de19e48154701874603442bf870101d61cae012872682df056c0268e068153002c3a28173041203442bf80a90e5606c4a2686510ca63d247b7874b055e03442bf816f01d51d2e116815f03411cae6e68ddd21e60db4a70836f083e37dc7d082650ee60fdc9d687df178902a63a2820901a215fc2d4876d03625134249881b0caa194c4ec89db1d1218a47cb8f6f0e9630141ff872b01511d2e19b857f108a03ac31591811df51d16026857f1dd11c464298a588413002c104857f1b823924068883f02b629ba361c37921e6529a1ebc22317950dee41f8a9909263bac1bc90f2857312e46fa420987ae0dec1ff804d01a215fc6e082b91c76082442f8a6e841313cc1d181b104110ae61ff8e351c8e0ae49f2944c8d4b1134075460190be296a2d8c85f14b10dee1bd83d78b6201340688e291b6e388c0b984f310be47dc532437b8b6203442bf83d70d4a0dec36180eb004a1c9c0128a670252042c300846d01ed1b0e27980d1235211343518a668d4b0134068857f0d4a03ac01286c309e61c9c71c86f982e647da361c7271b711a962268dc109e606c435b83db0d851a8e2798f5b0dfe0e7c9f783da87af16c402680d117ba2efc0b984f323ee0f5a338c7110e8918ae38887268b6315fc724454780163aca084c5b10ce20ffc72c404d81a201344248109009a03441bec02510cd042600580d1009a042401287271cf105760058dca82130df42a380d1009a009408487270016056c546808f0c0205742fe4601804a042c90045478016151a2eec12901a61a8c80c454781a2013401287271bc513fe069877486fb002c068804d0afe05ba0aec39f0352034c0ae416f804a1c9c759410980160424068816f06fa115c068842909fe150e11b852d89e622a227fce3710be29aa1bec02d06fa13fc73a8dcf17d653e411b852d1d2513fe016815b1bbe53e48a083b109fd0df67138e371b7a53e48a083b10a8505be08480d1009a05bc1be84f30a8e22bc06885dd10be2fda2eec5dd0c8647e22eeca0d29f2285a2a3c0d1009a0df42a38a6510be388a2a3c0d107ae13cc1ff854710be38ea2a3c74b14cd0f5e505885f17ad0df61be837b115e13ac1eb812908be454a1ebca5329f229721bdc8ab1b7105be0ad816e84130d241ed86aa82df05bc6db8dcb29f245041bd913d1baa0ec420f84eb214604a49018443202645f46ec416f874605bc1ff83490d4a1aac35e8685041208dca9193fc841336e4a7c91412af640820b7cbc329f245045e683b124250426068804d0afe002c2d480d902de009408483d7057208dc1048eaf10be2a5a15cca6910be38d2104c2b9004a03641eb83ff0412217c4e88e35139e22bc054889a84132a1ca7c93e3261a2a72084c5a901b205bc1048be91ce6389411b94f9021108262a38eaf18023914a7c82370411151e0d881290bba47e42a345dd836200941eb814707fe19543148f97014a03fcad880f68a8f151c11b8e3529f2392a2a3cbf129f230120b7c9c51b9a36ec6f689c302de2f1222bca5710be377a214cbf310be28421becbc310be282213ed407213508262968ee2821314b4744404d809a2264084404d801615fc07580d1009a0424104833508ba40bc4298ddf073e2a2427981b11c6e4f14a04837d0cd609f45f9420988ba3aba084c00b02110576047940124d1042602680d102ba151ca7c837b227a04247484179847222a2084c53d0852463422b820908ea17240bc81088b93170ca7a85ca8a8f39e40aec0d10afe03ac0ae804d0a8e1724a7c9141227a217c1d885dd0852530422b8209111a180415793c51f1a3c9a300cbcf1151177627f82af068652fc7e945c98afe03ac0268ebf1bc60abc2798f8d0f963b4a2a3c15d1c7646448a083b101a2217ca7c804d2ade13fc1a183db0d8652fc9a845439cae29ac0ea83a30362172227fd56f2422295a1edc6570c121be21bbc4f310290576026857f02ba15fc06883db0afe0134068837723f206c425ac6011d650dde771853d09fd05766f691911bb90136026857f01d605741bb862b0a86) (ReplayFast.packedGroup 6 0x319240fc4e90bc60acc7b8825b02d607248f28707062a0c5c030892a9037036c40d45098a12404240dc4e91efa439c4038dd6901320246348a2d103313b42c948099012203615787829013201c70f90a92a511ff611d83bda526100c1de47f385622b623f7c1b121da096c8fa47e1846e2ed23eec0071ae91f660038d968fab54a45b047cda0220ac4284c3b10a111ea627485928f3710ac1e590088ee72c1c0268af68edb001c6654751847633523a5cb9904722ef23a2c4f31ba51cfe19b800508561f4c823855927ae10ac44986a58d4a40da01ec42b066e224c81b806f2ad600f2380c2b308a252b2366c2b11e6900fe8c89173007e0e049b8803f0a9a2d02020c33706f241548278005008247aa361c6a301691a9697495f28d47054cb0881548487090c7fd466789e613bc6ed466389de350a2b7c3810add196627384530961194e27584ef1a8d15be277959a807f001c01f41e78666079c3cc43e18796581c09843bf874652c2066c2390add00fe8c886dd007e0efc066880722e240441b783b10baa15348b98e311c6638bc6db859107c21bd47b4816d0dd6110c0b4816707de096c0e483f70f223ebc2a545d589e613bc6e440cd8c9e03321dfc03f077e193c2ea880722e6376c68887a91d551756277880722e6439c66e95291bad0efe01f864f100e17541df862f0a9a13cc70f917106de0d14949834707462f4c1fb8a6301a64f2a327c55927ad0efe3418655093a13cc67793a31c3d00fe36e9191077e4f7c6d08807007e35ec326c4bd04fd00fe19b8da91b5636b4277855922e21274002836f0c5e0f84949816d177200fc0a843bfa3221b741df8db50baa45cc6c045d589de15321dfc64d077e13bc8b98d82877f033437f86850c9a4f7c40386530ca20efc2ea82570b22193a329d173198d19468b98d608c9f10ac11c913104b63eb4061934f267225ac2b889688bab45cc6bf43bf8ab210ac2ea8ff5077d17562ea8d7e8c9b1534300c4f309de357a2eac3370fc200f41b7879a8a9b12747ae862f08560dac808836f07620d1c3ea838e8a8748ec1f74065866e01940024109867a042226ec2770fe5134e1bc86c6831306242cf43a9897630e2058c3a9016112ae27794fe82ef084c0bb404d827e01321d3c4a1095504ce0999040819b45cc9ef80cd085640241b584d307620dbc6ab8e0d1ba2382c27783a714b236fc67283810472498407582b321223d7444444b589de13ac6d9448588a23e72214c66705a706c418340cd870210a421580cd20120ec416980eb0a1a121425a913d1a7512d60b682af0856134c9ef93791e3d1216848925b0d7e07247b7873e85a710ac80483b106d60dbc19d9173090a4f7c68382d3108628e2242c42b06d640248b983b106de13cc19d93df090a3a6c1d388431561121621584d304e6027c33140cd885610a41c080cd01d64f7c6678da52022134c1d882af08a2424492d86bf0c6e3dbc0738f7900be2c3a066c42b085213cc9ef8ccf1b4a0ac42428d79108e45a452480cd1b451216279881e8313168c8c48188819b06c4066445783623e12214c381085203ac279901107624f7c8498e64885310ac279833b22e240441b783b1108644f48b98a6d074e38a21ebc04d1a310dee1d191f285a73d849a840d1809a34ba038d49b0e3d0136026857f05a60dec6f7800b06f60b4c038804d01a237ec29e833b1bc21c448b992210856374422184b52b250dee0058071009a15fc16983d71dbe14f41bd80d11d624884215846506da12140758eeb26563bb21ebc00b05a601c402680d107ae009442488a287af0f5c27982d306f601c4026857f01d60abc4468ebd0c563e3478443d785a601c402680d107ae212475e83371086056c55243d785a60dec038804d01a215fc07582af278a3c1419d853d0a862fd460c83d7244210ac8b484432a5e2fb2169c00b08ae223426e842905a615fc5e244dd88ae10a4169888d01a214f41bd857f17e24884215848508ca0db460480eb2656301222bc42900e215fc35180d100e215fc214837b10be2a5c6f681730362513426e864f1dc6196438e85d509ea0f1413287fd236510a60058429232210a444682d317ed06760b9819c885301c46fe800b05a605cc1bd8071009a03442bf815709e610a40cecf8d0dee1bfc32c83db033a46ca214c42901d6009422b87271d89115e3958129004a2fcc433901904de0d6c0cd854d0127024c03d442989e603641578667036210a422b8ec510be2aaa22bc62b1d7d0b4e0b9837b01a215fc11b9425047a195431484570c02193400582d323961944075464d88ae1804038857f1bd918061bd8173284a194c7b7823d046e01c4068857f0c9a175400582d3239618022eacee51dc6002ca708eae88af0dec11e817301a215fc22b853d0baa002c35280eb08ca472c910842d1bd11a96a1286550c5208dc328d191067637a442992872aea294a2eac54306f5115e1bd823d00e203442bf85d501d600942a1800b1c06377ca7092052406115c433956f07620dbc1d38dce8bab05cca1286531ede19447a482371bfa13cc2ea46a380163aba30ac4e7096118069e080ea8bab0abca8c86cc87af214c509437b80160dec8c88e3a874b214c546437b80e23952111c85314cd082622682af24461cbc89f94ac815311341d28f9480e3002c03880a90412)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ac01f836d100e217c1f78d7d1a9e290c66382f91afd0fbe2159009007e0ec48b9919106da54f419b8f6908860fbc422840d01b64394037481f9a1633749958d0e903b34b46fc8f010d222a8a40cc2b50c0920260268cdc8ffb3d2c7b481c929051fce08a80fa8d6b13c435a47dd874641fa3e8c7d114c51f6627684f10ec200bc75447cdaa7200bcaa046538ca656123cdc3a3203912d625a879a8f531f84665479b9b2213a46cb409d882602723a8c2b30f351d2e3a582370ea11e0e27984f11ca11db63318ce085f70bec6fa4767897a4472383c5e325291bf60c681508d9b1d04441464f89e654ea325ce1f226233ba296c4511e8d118e6fc83bf14c50f8e0e4925a84670e8c2ae40ed88a24252070d10b02fe0414002406f99ba2f04a2f8db6807f00fc01780ed085608cc8b386dd0c9e01bc0708ae315d62bb4a9a8ad715b62b9c2f182650f222ba432584430fe64252070c03f005e03b45bb803f01da193c215916701c22c1459c84e90dfe18249c78b1280df019403740e1807e03b436e864f0856459c0378789046615641f184e905663dc47c3825b0c6e3dbc7d6822b024208bc07384432022038437e8327065607140aa43e396222e1c9958b2681db00fc05880ec84e70ad479a41b59d461c1c75040ed8dba06d432780ed007e08cc1f1803f046600bc0038c5518ae310c3e68c508467118c01480e19e8603820dac6dd0c9e06d411980071ae108ce01f802f036a03b43278233000e35b43668d728467001c6a641b584e603b43278233055e00fc003852d09e200fc037855908560cdc804836b000a466c1b78393036914b601787831b6508ce3278233000e3572119c0ed01b20964327852d000e00fc0178d5b1abe178caa7842b100e17c4019896f046625dc7b8452d856614b2139c64f01da00fc01786dd0ece09cc0038d830d9a35f21f1c007188903b601f83e301d900fe01f87a90eda1b745b1476d8f5200fc596864f160e2c648c88b6505621db23eac3370c291ea6003803f1b1e193e327806e8f373c049368c0a8a871544604406fa2e601ba1f0c2b51e6d0ef65e7951084e7001c6c0406f807e01bc139802f1c9109ce037802f007e150c59e8af707c21e6c3b98b6508560dac403827306de2d845648ad107791e6e01f806f005e150c57b9191100e4dc43ea478da41a2d921f0c03f00de00bc2a184fd01d60f843b98b0716ca0acc80886dd2a021db69b88f8c87c301bc01780eb007e150c57b90112322201c1f08b6516c23eb4159823904b64eb49b88b1902da43222a1c06f005e00fc2a18d0308560dac8c8880706de34b4694876d04e61ff45d1476d807e00bc3b6802f007e464469680eb056610ac01988071a520dac1b790111a060f847d6825b045a1a0c317929301a62e8a139c42b04e5150e037842b06d60dbc403803f0a8646443c6802f0f360ac43d4478d805e1f622a1c54300de16a44318807007e00bc6fa8239215654422a1c03f00de150c01791910f1a08e4a9c95108f531b743ee80071b263de4341862f252600f45da479b800e354a3c6c02f100e3c022a1c02f232237e2284c4e9101106d6317854280df14240378b3300de14243cd81b515e62c143c489ed09262c4a3c3c007198906d603785090f364644003878709d2218462294db1a9901be284879b23220d6403781b507ca001c66941b5836a2bbc43086dd15e22b549958afe836b06d400388610dba330c6148cd70d9b45bc3c641b5800e3362037c5090f3646440da806f161a2e0c36e8b2123fa2e02037c6cd000e01bc4308c5080df10ac3c48d5b149a13c40d886912c1236bc11b806f17751b360038db28c2308dc2b241b58a121e6c8c88611036a13a443087890dba1ea43668ad929de2c923d4cb0315ae27a40d893c90c1241420dacb1110c21b7459381b515da2e1c27691428c2314243cd861109d20cdc36e80050f52202615892428f5313a437f80070d0a5784159822b046e00f45d746118a121e6c8c888610a5a2034308452d800e357a284c79b232214b42848cff15e6561c67d88610eff336c16792428a13142473687891b8629c4355c4f121fd142619b86dd10c21e240028509167227b43d48b128a131aac274880903b614248b8901106de0ec41c9870707de29d41fb877f068d142606d85091c6120262748db722e240441b7839310391aae6e4881914ed14b68c886ab0a5a2bf458084e921ce2bc2296c6ab0f3646444048b83100e21843c48b7f16422b9c4fd823909e214b2404c6ab0f3646444308789101213a440f8ad90b26279240fc4e90566439c4038f7d16452026593881914011aae3cd833706b2202440f8d0b22e240444038861000a0dbc1c98d45078630ec1f783f7068e10343558ba911131a14a16481f90121e6c8c883370dba2184002825910d2207caf187cd187d207e27482b31112207c67648699882206e67794ed0f0520263cd9191101221843c4881b1c1e218e27890e68fdf13c43f7481b9976386c55e8807055e06c47c28f2a90131e6c8c883370dba21843c4800504b22024274881b10c621a46338a2b22e240443bf836f0726150a434c4e9056621a4444c1db1fae096c0b591e5062a3eb2434d1712022201c1b783931c3a0fbc11c83f7247e2222431c4e90fda1bfc0b686570c12051411c881f10c60ac479b4863900e) (ReplayFast.packedGroup 6 0x1c1239fc265083e0b5236ec04d21551b466fa84f11e0110bea448dcd009a1f620bcc17900fe046c21786dd0da11c4667080651bdd1c165d1862b1a551b763e083888da3533467084bb1be918066708f391a4d05e608d8179023601fc217838900fe114c0b9849d28524f8c30088a8885f5224250803d009a545c74782b31f1a3a347b88f4704b61784217411b80fe1b446c794c102360e2403f948929a6581c0f380810942127c06c86dd0f4e12ec0bf90ab005605a40dd825b221a08bc17482dd049208a42e587f90d06110c93146dd823601fc692411b87121b74a60813f0e8201fc25f94d32c0e079c3a0811b1be2300ca6582370cae1a14a3b46dd80fe3a1a368c5af071201fca44849d0c1e51fa337c1bb292e4432329d4c519c1046e08d86528b5f01fc1c48d8f0b5e4f1c6e64653893e106426880b501ae09340f3460187ee1f7c60145afa78e544424e945f045e4f8c3db8bc48b5b3e341598ee6871f58141a3438980fe0d5601e8ee080ff01fc1bc85ad06aa0e3c87d43558b5a01fc1bc83890b5e0da41b590fb06aa13cc2778ce7009a38522d7c379069a43ea1c4c44d06f2111ca6a827f06d60da487d84b9083e0ec41f68ce71c221b4c21386bd1faa0e2420b91868b5b00f472a807f06f20da413f84b906d60d5401e82730b5a37f41578f8d240634d47be8f148b5b01fc1bc836906d60d5401e85ad1b3200f413993c68b5b00f413f82730972338c6aa95291c0108361db91fe80d70de41b5836910ce01dc035816b0176413a0a7c01f08da11c4900407f80fe0cdc10685af00ca16b41e290f306da0dbc20f871f0da21b3c7aa860110be46a427384f3256e1f44183871121761efc52f814f14c118063a291a8885f10bc2c645af841a01fc2d690f306da02041b7841f0e3e1b3c7aa85af10be46a427983450746296a2d7d1a909e6199c4048d4e8b5b229c106450da106057c90643ef81764022106c07f007a3a4442f803d04e600f41df8aa680ff083403f83ee896b074c34443efa3520e3e2798dc0841b01fc03a4085883e019a03fc38f00fe0214106800700ca480c8d4937107de4efa106c38f041a12d21f7c3370a721efc85d85eb25724a442d64085871e083403f80d907de14345858b7b0b5e46a404293708b5f2ddc9958b1e8a1b001c25a408589e642ec70984f300ca381c13284f3066e0014708843705aa02147ea44b5869a46a21f7c75916810e3e106803d16d2001c01e8d98841b01fc0bf8169041a0e3c13594d5089a442c0bf8169061e096c9eb84bb0f4e036401e83ef03ce00ac0dd910d045e092411481031f310fbe885817f02d20c3c12d93d7027e0fbc114822f221a06ec08343ef8d061a147cb90fd28ca13aca68438f87de083603f817f0a1a05f601e8dfc80ff01fc0be80750baa46a20bec20d00fe12d40be91a90c02001c9b8417d807a33342d7817d09de1144159920524060ec41b7838f1ec61ae435f8f550c6e3dbc399834701ca15947bc87050b6916be01e817d09de0acc2d78b091f1a2dba2d7c2b308a213bc328417d807a05f225ac07f096a42ac8d444b5807a12d45b884ef007a439c58d44b58b5e12d427782b30ca33e1c7b4863700c2039a2d7c451096b00f4aa2803d278e3812106c07f096a16bc1069567169108368d484ef041916be01e85ae896b01fc25a8667235112d601e8e27007a3a5427790e71b9d0d362798d5880ff01fc1a684b48ab31e1c57944b5a35210362798ce6869b01fc1a691a909e601346ac434d881a01fc1a680d9089a12d48d4454d979e571225ac4f31b82534cb0381e7066e12d40158004896b04742158f9727c64c241fb90b51fa910ae32a8683272a10fc117866f1fa9103603f94c123510d367158d09009a0fbc6bd423d847a0fdc1a643efa9aa374a1a6c0d3063901fe01e807f1ca904061ba875b066501fe080807e847b1074081825712cd040601e8d2f0202013401e8d9929a6581c0f3823d04e713cc6fe423d807a517ca8883bf181a08bc55380d324fd0406026803d1b3200f478594a11bf901fe01e8e9080eb00f472a403f807a3a44a5f9104807b01fc01f8337108a0fbc650803f0dba4644403807500fe10ac1b683ef0ab200f4a9d873f020208f47288e4b04e636ea11ed53b223a12d46fb4101aaae359201ec03f0dba4644403807500fe10ac1b6913d07de45cc01e8101081a08f47278cf51c9a391c1a68bd8847b08f46958efb1dfe3c0c11c84e9115108f625a86530a9a13a4775823d18091536605823d1ddd12d613287511f1910366cb8d65096a0acc3d48f7287df10aca87803e82033a346ba8e851c4a340c11e8be880ff00fc8c8842b06da040401f9173066e10ac422836d232201fc63595831c661144927407f866e00fc21586dd00fe21141b69173232215641f7953d01b610347c68c8a881b44747c68dd887df00fc215836d0dba01fc89e919122e6217c1c080eb2a7a036c40f86f51f1a3dfc74c8dd9289a2a1203fc07f085600fc8c8836d020354f42a64075866e0014215836b201200fc03a8077018200540b3407f807e217c8b991910dba10ac1b6855907de4f5ca9e88490e7e360c3288d4f14862ecc06d8c4723360404228807e87df10ac8c8803f06da54f41f79173085600fc36e919110be0db47198d611c5a38c46788a651b6e138c3f643efa2e6)) (q (ReplayFast.packedGroup 6 0x1fc01f806b071231a421d86f10746287a1c4c03d00d6317a16dc07f007e0cdc00283891086009416d800706150b6e24e862f000e0b6c4f5438980d62014035803f00fe0e2421d849d0c5e0eb450f88a117150eb6035803f00fe0bec1c48f871ede0cdc00280d30c561f4c20f9215200e0fdc059822f049e46c465e4389807a317a17dc03f00d603ac19b8845047b001c0268afa80ff0cdc03f803f000a00942e2407f80d6321201fc03f00fe0bec11e83371086292c1a6c3a309e6127483f862f076242cc95b42fb807e3562139c3a30de108f601f806b189d03a60d8849680ff00fc6bd405b85623db201fc03f00b601fc03593d701d603a411e833710864f5c27983bf147508f607484f321b20cdc03593d701d6210ca0b8a150477544424e822f0f6e4f8a074c0e927ae339a074d41701d208ec27384ef247208f429a8bd2847b50cc2a6423b81d20cdc03593d701d6210c1df945f142903a6aaf833700d64f5c075884301d208ec17d81892a7908ee23188212a2103a619b955f108603a427392390a6a3842074c3bf14b501fe00a805b00d600fc9eb80eb01d201fa0c4d4d301a6581c0f3810d049a02b2074cd090e9213cc1558a8080ff138403593d701d633749eb807f09ce48e401e8dd90cce374429a8dd7047216449d3871b29a644940c4823c80ff4f5c03795110e4e08bc06980b3015a0fdc0748897200d016e01e803f00b64f5c19b806b01d6210c03f8a37077e13cc11d407f80b64f5c03580eb00fe09cc86c803d066e210c5534273866e210c01e83bf14ad016e03593d701d600f4682805b007a13cc6e7405b807a0cdc4218a7d0556373a01fc06b007e016c00a82728683117c30f4273989e35ec1a6833710860c1c1d1827306820fdc03bc10f2169016e02d807700d649646274273860e0e8c1a0826387fe2ee203bc06b00ee4964075407790be0cdc3d3910b02fe038403b83ef02d1016e01f805b09e63564279806b066e201442183070e8a0e8c13184e1007a50442a0860f0e32167c139941107fa150420e8e131c0e0ebc2c8897c84e750447098e07261e08bc3d142638e8a09cc131872684e709cca658fd484e7195c342843f1fa9098e270806b100a1d1409f826307ee0bbc24f80d7298213440f3824d021a02d2131d3e3021e10aa02dc06b00b6313c19b8843060e0efc6bd405b807e0cdc131884304e604fc25d817f01c205a406480d304b600f4183805b2a621c94a228bee84e7098c139833710860c1c1df8d0884e70cdc421827285571bfc8fb86090f6109ce18383bf0dfe195c30487b31ba5098e03594d301d6442c0bf8169061e096c3d3866f005502160428368802b480c9ff8277002a4aa201fc03d04e600fa11dc03d19c500fe19b803f00d600f46524085a21605fcac0407f807a09ca01fc843007e1272035c07f1c9201ac042837900fe0e2411d90f304fe53041bc90f3097a12e4897849d0dfe20fc20f8f970c124bbc300804d103908ee035808500fe08ec855864d02ae001c3b9419f800e2c62035c08506f201fc0cf90f304c601ac6a984ed1b21098e042819f00fe098c15543518ca6332a155c06b0555098e0428379033e01fc901837921e601541ac806b138226fc6a98d951b220abcae88f71035e06ac006825f04c61a4a155cd530ece332a0cfc389010a036419b82ab225e107c002802b033e0fdc23583e91f2e1274a6090ab08ea0f52155c08500fe03641c4823b1b1e139c1bc833704fe0dac1b484a1083e0014855802b033e11d41fb846b0b96170c1f482a3257a1b640b58685214108ee042838906f2036419b836b083e00140159139033f0de41d68350810b01fc0428e4882f3096c80c411b87fe0acc3064085823601fc2178179033e08ec20082ab078a021436e90aa810b0cdc002806507120ff4276807f010a10dc2d790f306da0dbc20f922524a116be0038b62886f54cc8c0408582ae03647758efb04ca10dc16a808518090f1608d842f02f201fc0cf823b05560e24a99870485571004273807f066e349415586dd257e1b42155c4ed09ce0aac2d790aa85570cdc002838902ae01fc77c8eff04ca001c8c08b610cfa1a141e2871d29960aac60381f100e61ef413c901888030e2403f80d906b21c4435a8df5080219c436e8bc52a2a37e236ec5390fa9100619b8005071201fc6fb873f08011ad619b8ce109ce16bc6fc8859056637dc7c482652aa61a0c9b283ff0c722f14ae482a88b5f139c85c423b885e1b740bc419f866e37343ec84ed009a3a2468187bf217601947468e8b1d0a09940039181167a19f40cf836c82f310bc273811b071201fc06c83371d0e05e42d782af09621d041fe87510d6a332c29c80651b2a00146c685910eb208bc11d815500862ed23acd11104551d469eb8d248e83139c19b85af096213c43a093d70ea11d0669685352b9505e61c4807f02f21d023a8c6b50a6a364a3a0c4e721560cdc258807f0a6a3bca217c42f299a01fc6f84401871201fc06c8df70fa609942008bc4885f10bc08d807f0b5e4f1c88e8cca8b5f354c9eb8ce0885f01fc1c485af009a10bca6680d91bf20acc2278f8d1bee18acabe8bc4885f01fc2d78dcd009a14347474179aabe183c6a9868326d1046e0bc811b00fe0e2421786dd28fe001ca60938321e6202c1b6470580fe0364670942d2302) (ReplayFast.packedGroup 6 0xcec42983b30fba28ea165c5e308a20b2a15bc2b71a110fbe170890105810aae1559463055633d415584ed07de03ac157800b21ca332a1f7c84906a10b0e17082c287cf0fdc22195fc86a30d4469e43cbaae230d21a8c3511a5d0f16275923c8713123c0734351856e0d4443f8d0886d7034c9d5818b22ae09c4280801686a3339c1b5838919ea03ac005835087130e2419c800904e62bca1dfd4a115a90e26004878910ba2b5434d95d086d70e2427680090016218467a8af7199604a41b583af2b462e8a1d7c12901a6406412d827104d60c7c391810d06650eb60698277269a4ffc0c18375203204a40fc4389856e2184681436b883e10841818d2a86ab10c4845430d8672211217dc41105dd0ade69e82b719f10b2e15a86c0856f339c16582ab05f60c340758325056e002c5cc42b780160ada192c411064a42d4250847b06ad0ade10282b719a90c3615582cb05f621241aa42fba90e13b4424820501d60bec2728ba685f708147ba8d3e85970b2c17d945885970becad582cb06190d56005917885970aac19a82cb076613b484e430d85f60aaca3042fb99ce34bc15594c1066a0d64692868105f63504a43934d108a072461c82af089a3ec217dcd25066a4a6c165c0eb0012211457d42b9866a09ca15bc88927910aae42e948685070ce43d64273804e001211dc00b1a3108865e7886517a5075e23e9569094d07361fb927883870ff4412419f93de06c417d418988be426a0bed06b01cd038615784f30ca1025e1a1883f16d10216a5b80ea807f0e0401f407581c23924035c0850c9a00f40708075010a01ac0758337000a0094a79817d2afd021603a80e100d60cdc0028085012e06244218025069a1a620c4c33700ea03840358007069a200a04bc337000a31ac01281d0810b038403a8337000a0214012957e810b03840358c5880eb01d4326806b01d601d422e837901c200f419b80851ace331413f84b91ade109c2bb8bb0810b0cdc0028025108e11741bc833d01c200f413f8369093e12e472a8dc1079613440cf94d303ce0cbc04b9053209e05b4064808509e60aaca244085946229cc9818a0a80eb01d4070806b066e06247158c75108602141a68a40810b13cc9eb808506de1e6c183407580d603ac19b8845031213cc19b806b01d6210c03a80e1038635844de89bb160a331452081b10f3e0e8c88286550cd6051c1ee81a5050607340eb82cb0d261a3c37882b683870cdc42181c3069a0cdc4218a6e838713cc67882ab14c906260708dc080eb01d4070c03f00d632840708137866e001401287fe81f33dec09b86a081c301fc035803f19420d540c48d8f066e210c09f93d7221605fc0708085097605a41b7825b016e52243fc93e3068e1a0c353822d04521b54151822f07d644342218ff905d603e20c4c03f1b1e00fc0358ca100fe0cdc421811581a6038203fc03f1a4a0454035803f1942062408a807f08ba0de401f83370386013485583e68387055c2bb411580fe0cf401f8115291209fa0cfc27f09720c3208ac07f00d600fc650811506aa067c19b8843000a00940e1827f097208845da84271b250886897837906d20f2c13f84b9093e107c22e84d129a6079c197809720a605b499086551f2e300c8a88ef28387283c13f842709722a7a0cfc03f00d6328403f8379066e210c1af827e822b01fc01f8115033e2f1413f84270571067e01f807f06f24d541868d52822b00f46f6407f807e04540358ca100fe0cdc003884515ed045601f806b194201fc08a8189866e211402680070a1a2d9208ac03f00d6328403f8337108a067a03fc03f1b1e00fc692807f007e0454a0b8c03022a01fc11d806b007e328408a807f2abe53040c48ef2822b00fc743407f86aa00fe01f864d022a00fc03f817d89e6088203fc11500fe00fc11090ab009a339a08ac07f007e0de4035803d066e0344075811509e6210c4229203068605f483d826516dd05f6003920d16e1045603f815700d603ac01e8337000a00940e1407f807e193403f811509e6088401f411580fe01ac075817d1ab200b419b803f04fe0014012837906d60da41d8841f0972128424f845d29a60f2c26881e7065e045404b904f017602e40b5851504e642ac22f82bb0b9909ce35890a3088603e415182bb19de3df470f417d80d603ac03f803f066e05f44218a3e82fb0cdc13f84b9108628bc52f8427061a282203fc03f0c9a01fc0be803d04e6366217dd0ef07f109ce279803d055634ba03fc17d09e601ac01f807f007a0cdc4218a37148e09fc25c8343283a0c34508407f807a313422380ea807f01fc139834d007d0b6e0d48f6f2211019e12786c2807f09cc279807f007e1274317800700ce0b6c19b8005004a210c32242dba1ea41fa033c07f00d600fc139838905b6289c00384f3093a217c033947d1581019e42f8337000a055c31580d300ce2bac20f826502321c8a16dc38904e601fc01f806b05f60b6c075815b074613cc41286ff0de20fdc1ff80070d0a2c042ee8bac85b70bec035803f04e60b6c00380eb0a1a1cac500438984e601fc01f806b07120d3419b803d000a289401283f0871300f419b802d1086001c11342db866e210c0754273875a01fc1c482db007e0cdc42180070e4e0094593827313d50eb601e807f066e0e2442182db14ae55141df438985b6))) (q (q (ReplayFast.packedGroup 6 0x377c5f98e37046e0ac4115867b0d0a3dfc0a293c902da43dc7604135815604d46f595bd1bba112c5e18cdf1b7208dc0f280eb072a18449b1868307fe18e46e58f9f107e294a0f2c135015656f46ee8bc31bd656841be8dca826b02acade836101d604d4956825b2b1e34641ca81e517ae2fc410486c5003e06c450643618a5204d6ade80ab2b1e04d40f28bf917fa2f5c5f885e3056216aa0f2c1352b7a02acac78d1903ca03ac07885010dfe3e5434283ff0c22388c41f8a6683cb04d4ade80ab2b1e346497e8e352b420df4711405380aa08dc24e95150c22257431c867f25e2094417480e501ce3eec4b980530b6e18f439c4135ab7a02acac78d1917fe517c72140abab7a079405580eb06c204d46718ded178e38146de86110d063d74370931f1bfd04d6ade836103ca02ac0758543263e55142b6845d026a300460782c39eb21b8209ac2b52a8a11a424784510a0204d41618a6a826b114415a8611093a19fc31c8f5d1e923eec07390910d1204d42db445d982a517c72e436183ca56f405580eb08ba0d8498f8499089e147c2ac8f671799156626986830c2252946e144d39eba3e5ca389090893337e4ad48e1a88bb02ac98f95bd03ca02ac12c836101d611a4327845d089e0ad4428947309310f8e1f1934c893312648738bd88933113c280885328be29a222ed4731ca2517c6054361a63e0aaa055d5bd06c255140558ce309a62f1a055d5bd03ca0d84075954508d2150c24780ab255a43dc0b6845d056a1144161849923ee284224cc45104b614049068a6a88bb096c22e8e5c815702ac15a8451058612642ac8c130a022aaa24ccc0f0a022aa2161c853003e023c428849912020b0a055cf13182a39741578237015515661d982ca8a8756f40f28469055630cc5d292ad04b630d469b82b504b233dc428873d10a61a0c3438a3686c30794ade83610a8603ac2e292ad0c0215645e88e2109de517c6e346019bee37e485587c68b8b1714a9e856b1c3221c471045c59bee37e4a9d87c68ab3108438f86d90d0a096cac48bd3106637222a1c36103ca0aac6158ced19de4ab4210825b26ca336a1b0d5bd03ca0d842ac92ad21ee03ac12d816d28ea150c3c18e4f0f8e39422a1c2af045a1a0c7cb854308424bbc2a88c0a8ab3193c2ac947301d5156665085590ef6393c7258e51056a565a2acc2af093a47447cb85591df63c0c60482370ee24f222acc42125de3bf460585c5046e20fc99d8aa286c30794ade82ab255a096c075854d0cc60d8467e87c719fd0d86397836121d1153667a8d2d1a560fbe210936483cb56f40f28355a63e0d520f2c1e50a9a56f4294802510ce0fbc22184312116096c2ac9549178e4fec6de45598c0215645e68bd3060a2f422acc5590c1a20cc3418f9724164c242108dd88c1b370c1828dc68ab338846e485591bb518066fb8bc51b7637342acc4210fcd147ea9d8bc528be36ea0f2c1e5263e14a40f2448f9802517c72241e583ca56f4327854d004a04a4433851f0c020fbc2218f670ffa123c158855887df04a401283ef21351806012851f0252024c8b191572756072417a84430ab2420c7b38e568ab33d9c789451f9dc63b9c6008e45046e0ac405541e5ab7a07941aac025025209dc9ff8673078e01f20f2c1292b7a193c2a6802506aa024e0f2809286ab00944338129253e147c0e4855906a9147e28f81668b8b3bbc7818e8f181616be21085808b3f517c507434b88961cf4819868306c20d2a2bbc08f002d156612d82f5088615642bb920d0b3e21c441795a31845167e727866517b115de2bb945f07fe39b472883c51ce115de6058829184915662ac925f1c4a38c41828e2c8ab33a3c7568ea907661084851454d85564c7c294c1ef21ee147e012812900f610c40078774882b105462c40e381c61a22280c1b10a3d13960d8905089c315245164097812e37f2269d45f1b79129e3218bca894b3aa42788dd4891f395c7368be11b8638b473083ff27a511f69f883ea88bb517c60a920d178d10ee0c587ba87df0fbc07b42f581fa3ffc07b406b89fa01aa050c2f5092d01ae15580a101ba01ac21d807509f24b4c22e8ce315f2118e3c48343092d11761f08d0926f62e6c986944327c510fe366913d20ba4a249d5443b80d6037403a857f19a210de42e837909f209fc1b484a10a520e4424384a508ea05ac30b91e4884f005c3c0833287c313b4673406b855601ac050c03d1a3101ae03580a119fe0f846628cdb059e3cd21f0c0a119fe01ac6168cf7089e561c5ce80dd00ea096466d842715e610fc1f08cf12a9619aa213d1a500e9028606e8075084e10dc21d84e90f1254245d380a115f2142467140a1889e0acc7cf8a2f0142279a21fc379225e0da429484d3090e0e4c05c80c508ee17c448385e31a8110ee213843710362c0221bc0dd085f01d4215c0270e4d109e0358c38861b00fc69140dd85563462050c44f09d20f840ed866b0cd2021c7cb8f6f07d602842b2406b85560c341c0806b174233cc6908d1519be112c15880dd0f2a0ffc57a837d1a010c36155830d084e0a0c2ac842b2ada330a215d5b90562142479a8aee861b0aac186842780ea344a208c4511ecd100619d8852850f112c14391371f290fc622782b32b2d0aae69e82ab19cd0d465cd926d19d50ade19d82728557521c15b82ab06a2) (ReplayFast.packedGroup 6 0x37b2009c5f100e6049c01f8e570026396a093c4911c8901ce773803f1cb901a601895bd091e014e03481e5006256f407580530a0211a412c8073035e214c093814903c106be87b816d255a096c0f784fd00aa055c0d782311b7a37b4159870108a208b44ad867f06023eec0f185b70c8e19da118c819154d06be7028aad2a863972039c2590a0211a40398853024e06bc0f0cdbd1bda0acc2288850835f11a40a4c2b510a2439c3be41279c0a4f1c72e4073829201cc6ef8eaf15120e54078952e80e70524039812714ae37fc3a78dec829301cc0a48dcf1b7a0acc7be85cf1c01052675f81278b2a2a5c1618aa880e73b1c7028aad1e263b9c72e869107660abc78b85d10746173c74a406983ca00c4ade80eb08d211746199547255a096c69b8ce3056a33dc12c88510d8a214c1a14031806256f403a403183ca56f4234803100a6026403984fd03de4ab412c80eb04b60b3c093958f01e20e54428895b10a605240348ddd1b72294c116872d071901a60d7806914cd049e16795bd03ca01cc07590f702da4ab412d825908d2049c98f844f03c2214c42882b50566371c4178dba83c3078441784d30d0608c4a858dc6846313bc1a584ab14e907860f08dbb07de37da0f0c4f1056a1f1c3028aa0824f56f40f280eb1dee42aca39407383ca56f4234803104b201cc09380f101d60e54428814910a607846ee823314a507860d78a6729422a3a0d7c7ef2a5e38d20a4cebb1bd654bc4298a94824f00c403995bd2a7e079412c846900a606bc075814903c2113c1188dc3024e37ca118c871206a3eac1fb8df5027309dc09c41e1889e0ad4428885303c208c4a398a9c846312ac3f78e4a83c321c487386ab14d105263e381491bee20a470c4149889e0ad442888530f8e0c14a398efb02922a820d7c0312b7a54fc0f280eb093206bc41493c71ca106bea398efc80e70794039414983625742090c2b1211901ce1558cf31862346ca508cde806310bc24a81e500a61414ade846900aa055c12c8529006213f40f792ad01d6096c03981211b7236ec213934d0ad6371a090c44f05664d94a56895b091a0c040f193410ced01ceade80eb089e43dc0b692ad04b607bc27e8259013213c415a895b00d201cc090860514cd048627884ab263e1f1c53a4073856a113c12c8a691c4a06c443389530292010a034c2b509e2113c02a8157093a52b436286a90c720c040d781ab01ca19d40f0403180a6079428295bd0a52096424a953f024203ac0188dc31b7221c46dd4031856654fc234831b07c6049c6e58a5310ce113c9a6807300d20c0c460841f25de1ca436980312a55049e2b682b3089e01540ab84d30d061cd4115822d0b6e16d411882ff04d21a3434586490e76049c8338fee87c737347be85cf1be90c6e159844f2a7e0c6c1f18de50a3e37a21f1c2b309a61a0c115822f07c615ac70c43e38566113c1d986e121461bbc35f863705510c6e6ee8df307e237da090c0eb02420c1418d8e3b095629c41d983e286370ad45348e25211a219c3358f97269a09dc977807309150c1615a844f06360c147208e3d14ce1c1c90b908c860b12ac538830514e912ae15a908d09a619aa18dce351c9e565c7254121856a113c24e86391f2e039c9778121083e0c0c24e8f9725de4b6421982b5089e18e407280ff01ce12340908f5d013201542a69473212212ac1e88543132604ce38a831b0265150e20f81210a8515362a68a87105642322a6c41f08422a842a1c0c704b61aa224ac05303ca56f424a8ddb1bd631a46fc8dc9089a1264956931f04b6388421083ed0db21a142e7864a892b079428295bd0a52125495690f701d6096c0b6931f0a861e0c7218e510ad639c22a1c2af045a19ec33f8f7f1e92150c27993211545150e157908d154651cc54a452984b211a400f883f000a036c7f88850892b03ac2a185290efa390c7288a771cda06c41d99421092914a6a9f82af093a3d7429481b11245150e075953f0a86390c7288e712b1a39b22a1c0eb2a7e4f1a294cabd1546177c54a4505885e0b3e167931f01b90b3e0f2850504b20b3c66d8ced19be30ac21082ab28564d92167c1e50a0a0b3cade8469186614a495680eb04b6150c68c854d069633f22a6c42121d233e22a1c54d1a2514a61558d1b1a3e147e2f18fbd12ea107c9a785f304e2031a282ccff1a42310415592ad2b7a33bc69690e9084209dc6a54501ab7a5512248c7ef152d123e1868cf688bb0aac68a41e5804a1c9c0f28052884f175421341e586aa0792213c7831b750d5609482772031079609481e485971e040c3833e83fb1acc21341e588621d72009c451056a178c165866d076214140e48369130e004c0b34053885e014a055d2ef26ca1b4c12d8f4903fa05aa029c0ab00a634547638ddf17e638dc11b82b103ca08ac0e4867b24ae059a029c0ab2b7a34640298deb178637746dc844b026a372c41f8a5306aa03ac1ca83618c2205bea178f9e826b08dca364053ab7a02ac09a8d190ada563c1aa80eb08d203c412c839508ba014c5ff8bd71336266424e90e90c723d747cb80e7212212ac95a849107a205ba029c48f0a02014c533883f06c1123e7218237273658241ff81b11d0220fc54a445d9d762fc40298e3486ab56f41aa813486c3568471141e5846e0ac48c187da826b02ac09a8d151d8e)) (q (ReplayFast.packedGroup 6 0x38c2ad888d01b9038e1028fbf0779024e27593c6810702441c08093084e004c01e833b010633cc6dc8e431c82088c8fb816d01c643dc71e40e3807a12144248c6c810702441c08093084e004c19d818901c643dc0b6885301063702071c18901c602441c08093084e004c19d80cb01d6214c37f849d0c1218bc7ae81e303ae06bc3708e651c66208c53b41d785b2075a0f1cdc90dc2370a0ebc38101d6075c73684e514e1075e1c080eb0dc229dc737933b064a1d0c10d41af9cc229c44118e2c8313024c67c40e38122024c009803d01c633cc8ac8381007a36e4213833b1c7a4f242a4822281c7456404883810126109c0c480cb01d6114437f8f670c12038c6e141898026024c0488381084e0cec7368853084a29dc3a78e328127062404992ad04b602441c080cb01d642aca9b8f70831302442798381019606ba076c3b11f99039e34a862081bb2f043a788531411024e0488381002600f406580eb01ce024c6f48deb1bca0e54076409381ce004c04883810126078c06580eb03120cec429953d093a3d7416c81d701b9078e04883810026032c07584fb012600f409980e71bc60626a9e8f450d7a06240ebc6e11c1d0626a948e1e82670cec29b84b30961039e0488381019603aca9e93c681bb54f470d8a630e9e376a049c0910cc60e04009803d01ba4ab412d809301972124009409780d6346a049c0eb29da3dc2048c0911c92025c87b816d255a096c04986610196004c04b92ad04b6024467095af278e3dc407582a308ca426a04bc0130126024401e80971c9208e4009833b1de237c499d81328197024c04880cb255a096c72490ab246634b49068ce08197024c0488013007a025c724953f0dfe1a1477b8df105623de2049c09301223bca04bc2ab1a25024e06580e70126025c72440e78126025c009833b01ce07bc95690f709ea213ca0a825b02da4a342a893ad045e300c04ec6210b720272073c093012e530404980971be2004c7a28f490676039c07582af211a04ce4298a9a81cf1bfc19d82d128be15244298a0e8197024c69280978af6004a049d5bd1c9256f48558df121ce3bda048c2b70025014e3c48a6e8027014c009870300e901c622f91150fe5014e0298e5500a637f4049807100a656f404b84f30026032c1a193c7012203aa065d27b21ed025eade80531dc1024e0298d2e80e7152444a407180a6395402995bd1d7e53040388dfd1dc2004c7a28f490d7a01cc7858e9101d647743a79409073e4fbc55340739e163a443a781e3154d01c66fe8055012e53041be941f01d5014e02995bd002601c471d8e4900e63702041d1f714dd01ce27990f702da33e4a3991f718ea0244537407180a656f4724807101d638ecad48e6680e3014c71d80532b7a3924a60837d1cce20a4715405380a656f403880eb00e64ab412d8eb31a32378c27982af04121b1400f81be80e703aca608eb31a3201cc6f1844d00aa0abc24e8e792a5e18e47ae8f9701ca039c9cb871f07d64c2424683a113a610cc0994073907e083c6f1844d1a320abc24e96090c723e5c11782370e3e0fac1548bf680e3014c009807121ee05b4956825b03de505427a8025025201ec10f911501ea01cc68c855117ed01ce87b81ef004a04a403d821f282a0434199818b09a101c602995bd29823acc6f18d191d9e52eca52945f21ca54442a48f9717ee0a8c11784351519014e0c495bd0026014c98f92ad04b613d40f7807301d6020ca3a9157251a1784709842100e215e2041c07301d64ab412d84f503de455c94685e11be20abc77a822d084240fa039d0f702da4ab412d81ef282a13d4012812900f6020c10f83b1222a0bd407a844300e615448ab800f09a2079c08680c11faa107c8514073825200940f7941521ee01ec10f911501ea4ab417a816d04b613d48ab928d09a249142de85b903ce4eb408682e704721c4c0654053ab7a004c039809300a603ac6f8844d1ece383a029d4c1093a3e5c13b812906060c8420f909700a5024e03995bd2982024c0758df1089a421c7b38e18812701ccade94c10026024c0eb41e3863e009409494d30a0e1222049c49d1eba383c0128f33088604a4049805283af3e1c7b7837d1bee373491e83ff07ee17745e240538252014c84d4073ab7a53040c4801300e606bcacf831f03ae023c0fe832d057609b20ebd4c103ae078c1be835504ee04a418190ed083e06c42538a810b022aba0f1d157275610ec0e4825b0dfe3dec304823907ba2ad20ebc35527fe138c2cf4073ab7a530403980eb28e6530a039c1d72b7a53040c4801306fa01cc18f81e31dea3c8c4148ea083c7517c843923d08860fdc8698c0317de20a460d407386fa530424e8f5d03c601cc7918ab71d420e8c8ee407386fa1bd47aa80731e322acc4118e9c80e71bd47bf842106fa56dc03983af17dd078e37f85491535075eade94c10026075c07581e1855e47420ebd3ab04b607848e882a303ae110c8438f671e45078677a90871ee2110c15181d7804a03ec0eb90128313339c15595bd2b5e06240d7d3c701d5062618f801303de50540a4d115031102460f794152c0e0242093cdff178e4fd4a2f408188421c5a039c237028e06c454040699d4a115c5414053a53e4452018c4ed18c1004e0f2803100a6217c04095bd00d203ac2348073018a004a039cdbd007e) (q (ReplayFast.packedGroup 6 0xda070c44d01c1037673c812b01d63b3c24b820d03520e1c1cf924b17ed01a603780150002004406e8eb300d221949e28ed081bb04ac03440a18576079a034c84701d500460378001002a004454681b12baa43ac11b822f1d6639e403983f723562fda01bc5390ebe4daa008c01500de0044432803700d22a3a01bc86501d23b3a008c01500de000400880eb006e2a4411c87a1150d01a61078496806f06c401b82392baa43aa01bc1b11d6e01a42798ed7283a43ac8768bfb045e534c13880d303ce04340564011866a036401595e6800300545a880151a3200540378001002200dc2248ebe806f0ce427c905d0a6a12c40df8ebf08c20ab43c985550b960a8c97f8bf68023000400a806f01ba1e24008818b2756455c12d80a1251600dc8b340a18f123b0c1fc8a888023004425f885680231e2427c8ec305ae2a240d880e907f23e14050825b05460abc9db816b1922581c00881e681bb000400a806f0672579c0148789024e3b0c06e8c90824f1024156400180de13e419c8015024e14d482e87890002060c25884d1033e218464a419f837e0abc7c08307045e08dc03b8bf71f2e0b2c06981e7016602b419783f705c246743744183802a01bc0958c95079a509a0a2c5630e26169414e816506520cc40fc412b855e56949218ece824f00543c4806f0672579c0148c951da20376157820f1f0901de0d886550cd61a0c99081a1045a05b4162406981d22a4200ac07f00d200f45b4806915f600bc034806f039e1e2403b8535002a049c5bb407781ba01da093d4a115c9038e2768b7681bb13b406e84ed2abe164c4fe40dd833e2d1203bcb432abe2dfa034c06f039e01fc034802f007a01dc78540a190c216746534077807a118c034c02f00d201dc29a839d002a0ea4a508d3c80ef00bc69e8727005201dca5082c7185d01dea508c3c80d300bc3c480690a6a005403b8cb3073a1e2405080e3224e0372050c535002a1e2401784f92832505c60d872701a6534c315837503660cbc0c181050f3101dea5080a0802b00bc27c8467005201dc3bc89010b8600542fc40698f1200bc093812b2abe2a0c1fc806904b60a8c157816b276e321c091846700520d9c07e412b8f1200bc7528abb282e06c461080d329a62294179831d06de4b241fb816d2051049e276952903b63ea415182af196a01de23394a3005211ec07d406f9b8201bc66f807700fe337466f84f9078600bc035843f0e4e1e246728029018a034ca6988a519da0dd41b7812703660f840ec8320824f337401e8ce319d604ac30784cb0d4101de03781cf19bd01be037807f1bc501be03b8de317960514017803d00de505c093406fa83201ba018c7a5006210520d7c3ff1d8101de0d781cf02c6377c03b8a53162e06bc19a84250f12210c6f08ddd18ba1d5c2268de510ca379c11c94d301a6137418e81cd1bd101de0d78077039f01d40a2c02f086d01de0d780771bba05140008de6828b058c0c38dde80ef06bc433802d070200ac0a28de7083601da0a2c867084a378411c854101a60bbc1fb81cf0cae1a140a2913102da096c0828164839f1c6ca5d8de501e644946f441878472150401680d305e64b240b68187028a4eb418e865504b60fdc7cb9199206d06be0d781cf00ea1e2452d41d984b603e20e7c1af1b96294c0b18ddf0f12377406981cf1bce04040ebc24d24fd073e069854107fa52f485b946507d6107c62e8443206e15f47ab826b27a1040606994d3020106be6e98de302c637f403a84f9005e00b40d7801501a6534c1ba81b3065e0c840c187630f3106ce29a81f9066605ac12685d923160b8405641af80ea1c9c01480d3114a534c1b7831d07ee3e840c4c41f0065032e448934c813b110c7b5409380261f2c0064083a63e0036009800d0106024601e8e3a810700346e080130676214c0068083012213cc04990f7095e05b467c91f7060d024e04880130676214c0068083055602742798092813b13cc37f8657040a14f43058e671cd240347b3820717bd024e5378e670e9e38aa006c093010602441c08013007a0cec00681ef255a43dc27a84af282a096c0b6885322ae032c07581890aa206bc5e193ad045e08e404e8de6835f13cc071409d813a4a320c4d4b719bd0036049801301220e0419d805510a62124075818902c60cec429803d00aa055c27982af1f0e1bfc7a58f711ede182417e822b034a423411a81ab13262644549825f001a1a4a0c4c03d02ae337c68f89b51366346c51a84f3055e3d2c7b895d1001a07640e7825f03661a4a0b1c03d1bc5037615784288127004c041853d01220cec04981ef255a43dc257825b02da214c8ab80cb01ba15440c484f3060e4eb411782390cb2058c6e98371074640ac0d784be82c721940b14189895e03742a8838101d6038c7bd8239045e455c37f86570a7a050c0c481af1bae205452f41afa82a13d4946809d094d06262d483250441038e15782d30d8903762069157070203ac9e38ce5145e03741bd8cdc81bb219419283508127020c04880130676214c4248093294e0e0407582ab01ba1bfc24e86570c1218bc0718e0914ba208c6ea8205064a385c5e686792019038e157908d1565037629e9157084a4eac0e4825b2446297440a8dd481270e04009884901d60cec155853d09d63d9c7c384430c4e3dbc1f983f70126) (ReplayFast.packedGroup 6 0x540938077006e0a0c5b4938301421ed49d5825b030a517c27a8acd01ae03cc29a86ff1f0e54447b885490daa1c8411782a3086a02044ff40d7964a48f4843952907ee110c59180d7224502869c1835902d60b2c0508341033e1bfc7c395110a921b5411784350289028615e80a0828b1bdc35689f713e605144ff419f8dee1ab458c8b1d164a05161c19086806f01dc0938015000200dc1418b69035607340d595a303660eb40d581bf0dfe568c0d9819f2a2215241178145034220a44f941458042210c9239245095a11d40a2410195a62b0c03489e2806f01dc093801500020a0c01b8b6b16b213ac1d992111ece27d4221945f15963d5c15d8100839b517c1b581b2806f000400a812700ee0a0c9e181cd28be544401b81b2839b4f0c37f86570d36568c81a81470fee06ca0dfd3c3164220a458c41b3a7862b244148ace833f4f0ca948b7f10522d8203bc01500ee2cc2065c4ef28e501de00a800100ee032c070cb7110c62c6a065c0cb01d6032c9b881b281971e240658ad913ca1aac57640cb8f124d74a2f93c701c2032c56140e1964e27ac592844f056603842108f911586504c12d87b880ef049c00a800100ee03ac0cf8b59296e2c6a0cfc001002a049c03b80eb2706067a03bcae50f1206fc82e869b163e0abc7c08b7313f208bc11b837100ee2b3431780d3071d06fe3c4869b163e0abc7c28b7883673e1c36a8f6f28e62d94308856525b21fdc56441ab8ade566c2748b5e83432c845c1806913f5067ea398b5c826b2c74591823927524a72093c045002a2d02022c045015700545984045802a011409380ab24c20cd4af383812706067a093c045040a011400a8126815704d400a8045066a02ac0d0926110c2579c4f98b61163208e40d8830b0c0506860228015026a049c055c0ab16b9049e0c59383024e4d720cfc2050d361bd47bf814705f62b4209ac19f002a01141028134833f0054022819f24c2218410289f316322d7c17c8b60833f011410280150306062ea948ae9030f54a49e38b228307038c58f40ab897214dc0554045808a00540c1938128be54a4a88822f0316439c5bc8865030e2b4a0c5cb231586061e069841b0165060e0008045002a060c9df8f871ede1bd47bf84b927462de20c1c18307662dda0c1d3bf1e8a1af4365839f06ae04d420d816ba8be2b3209ad3bf01e754a45bc4045808a00544308b5c808b0054022878916b9011600a8b69002a04d4572869b0002011407982af278e3e149ae886516f103ce2e7816a808b03cc15780451f0103ce4f58ac3046e03849d38b270db221940798b2326522c9209ac015026905ae4f58187164504d634d812b95ca2ddcae88b1e82430d0c6fe410d9b7a0ff46e240c5818a3702077d45f158503a62e986b8818b13c473540ab867213dc258407f89e20482022c237159900560048001802a00040228cf31a42337c27882b121ca337a022c0750002005403f8cff15e600bcac38cfb008a1dfa03fc015000203a403a810d008a03bc017803d00fe0f2c698407f805e01fc1e18c3b0156107c387407f80fe30aca7680c480ff00bc0ed807f04b605ac9db812306ce4062062cc2b089e031484a8cec821b01d4017801500022c046a3886110d103be57883bf07c903a600a807500d600bc69e4053a7c257749234015802a014c71d40318c6e3dbc01840e1889e0acc1b040dd8676379c042c621082603bc85a407f89e2497a029c001002a014c4318ed480d313c479f812080a7378c00ac01500d20004029807f16722cb4278803d1f662cba03fc78916721aac4f6406980de01d400a805300d200bc3558a710c16125a034c053002a00040348a7700df1e2403a4069836201d401784971cd9014e6e08015802a218c0294057a7922d0a029c053002a000419b803f16ca00bc5c184ed29424f2457688430a922802029c07f002a00040298863005e3c92029c50909da1e249e386ff09c20116014872680631b54159844f25de0e24116401580fe00f46fe8015005e00040188dd51c36505c5e688610f4a0acc227862b1c32500c36b403180623854274849d2a224f8c11783f72356505c5e540319bb613a424e8f971e8a18d4a2f8bc12a2208bc4308c5b00ae4b6415492ee802b01fc19b800104fe44bc1bc84b906d2001443086c707260e44243825906ca11dc5e7803104ae02e447240018002005467c4037845e05c200ac015000238ea00ac0011662000403780111c9200bc73380e900a500461c080748003000400a8d18800300545a88045006e0044000801500de3acc03480dd01d501a627981e0808b00dc008806f0002005402280692756096c8ab81c9244603ac42184f323a20a8c042842509e64eac12d91570392488c075830f1cf2043432a866b0d064e4c0d18833045e06a45fb924b08e6491a042c4a922ae4eac187853503f210ec04a8211231611e48014045806e13040378001002a10949d5825b008a3acc27991d1054e0a940ab8e791da2274c1fe823921ae4e9c9d681ab0e361a5c144854e806f0044000801500de00dc034808501bb498475f4069800200547594037800201bc00a80111d6601a406e80e101d613d427980371cf2134424e810d9f2e534c0f3832f0222448c22183eb026a2fdc066c3f7216900de2798e791d923b4411c83fd019a4e74769867b0d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x152c22185c6827301046e58e7f0a5e46048d88c7f1f1a08bc92c80878546021a06bc05d02fa002c06b81e307764c0206bc00b0272081c75f8ed107fa035a09cc1bf00ba002c0be85391bc604e4251885282731bfc342911d192a042c00f8129080e03dc1519345027106fe0be885d0082002c6f186f51eaa05f473c8ebf1d6606fc54684a3074653341a483fd108a32620dfcde3223a39e437a8f551e8a1af464a8eb3151a04a435b83a308860d2480983fd05463cd476b417796ea3ce45714139845608b4117825b02a622b4951405d80ba0654818412b83e21faa043c0250252101c3cb86a280bb021c0be805d08b61c3202ec087001601740f18ed304ca07847bd405d83c604ac25b85390bd6221c15181bf00ba0a1429591150272378a0b3c30f203104e67ec858909ae476a02ec12b096e0c2409c817700ba0542043c17d001607bc0438ec103aa13b437f860910ba3abc8db8526810f217404382091dae56d425b92151f56447420f844302ce325a104d1b723f1021e25b80411cf639d40438e73067213e442d8e7f2656218463f408789da0754020808718fe04a425b8195235a4062043c4ed03aa11341578f3910ee021a103c0411cf107be005817d1bbe379c6f281ef03fb21746ee41ef8082372c27592151f56107c221844d18ba059e01281670ee90786117837282cf04a484d80f7057a029c09c40d190c22b7a020c041009a03442a984bd007a08ea068c041009a059c2bf80e7066a078442280eb00ee07bc8d480d083df15fc0268d2483c3059c00583d70081059e326800b03c2059c19a827329cd07860b3800b03de078427980751b7107860f081ef02ce12f4005833500ea211471b80a918d907be0b3800b03cb01d471a41e180ea059c0e6c00b29cd059e32681668307001c0c14167839a05f419a8845097a002c0f181e1223a059c65241e1897a07820f1d5d51bc5078619a8ddf1bba02a40ec416786fa059a0ecc84518b9073e03a8ddc839b12f42f241bf864e092409c41b3a23a53a20d5c03d02f90106192804083270024598416b801614fa039c00b152901060b580730082048642e817c80e701cc020844480e704848558073066a064c782817323ee001c553885316d1064e03990ab02420cd40c98ee90df2001c54d885316b9064e85580730082048419a81930df2001c00581a1874a2d420c9c3351e3a3b2429283b5000a2dcc0128853195a12ac557418b9c762d4430c8ed48243105c7f340478012378a020c04106ca1e141a785e48083011c0908dfd21560cd402088451be246a46304121808e01cc20290ab031604841bc819321e61bd48fc8f7f1e0e513455441938dea41ec7bf86308317011c855840500e60de4020837d21e6062c24980eb23522a6a0c5c6f51efe062ca268a9d235228a20c5ccaf23523baa020c37901a60d7c0204047880a055c19a884306f21f8c023912882d705ac42e819282fb002c207416ba15605f40c584bd066a05aa0b3ceb3192a059c71d419f80163b520c9c0070dce4e220c3c44b215d05ae422816b1bfa395488e8ca482d70cd442284bd02d60a1c6f8416b897a05ac0c38e488317547c0b587fe82fb42ac19a8f111dee38547358167000e32e44228b7c80e7039c19a82731a8601cc0738335108a30cc2e7833501ce211407589b91a5e339c6928d3f056a3d149b7855d0a4a3d2c31a83fb02f9061e88e8ca0830b002c6f5417180163aea0b5c4bd050d059e25e907280e30cb40384145807a0c320a1c57f01d504e60958322826b4d6400040978556025a099d2cb0001024e0498000801b0034000412b8326090a093c13f0001004e009800082030cd421140f389760e9a073c0e715f502861fb80a081df112c2df40e7800e000466840e1841e47e206bcf87200e1bcc2ab841f0b1d02ae375930e802b129427684e91bb5000600a800115f5028615780e52b8208aa03bd5af19cd01ce331876d09e234b2022c5a50ae500de01184f908b60eac1cd4001802a2cc400a803700e6000402292610d364dc47a286ff1e92195c0a1816d02ce072403b8527163d01de5b28b190d5627ca022c0eb26e24f1c58f400180ee01cc00a8037008a00041ac87890d361e249ae84f70dfe517c05086570266050c0b6835b02010286430818a80ef1e2400a869b050604aa039c0ab0002005401b8073024e01dc2579383014249848f0869b07ee2c7c876825b21ae4dcc22940a1802a00dc03b80eb163e4e0c9e340778f1211843e1869b163e2b941578f851f022de411b8621159901ce01b8015008a01dc93087c323c20fdc5a093c316ba2c7c03989f880ef00dc00a800100ee03ac9e193c7030e028459080e7163102869e380ee80ef00040228015006e2d040c184f908c214f48b3878900ee4eac8ab92d50f3a173203bc4f90a7a459c156885708c20cec03b80a112420b4c87640a18b9215540c54077855a0fdc9b98b1c806f00545988077024e0054000803701c202843da828326e2517c9d5825b01ae03cc3c6834b23a22e1c15190870dfe110c2a48f57140103ce58c8b27105e2c9206bcac315920d2c56940a185064dc4a2f80d7014203cc37f95110a9208bc87390352bb62802079c135163a4dcc1fb813881434dc40508ac281af0a0c9b8945f033e1bfca888549045e05140b880a1a1ce2b4a01bc001008a) (ReplayFast.packedGroup 6 0x8401b804100b6005401b80411bb63e1c19c8005005200c462d4015802a00bc0ae405b80b6008401b8073a80600bc222405b806e008402d80731f0e1b541fe92d910c23182039c00710ba2c8a02dc85d0c25008604c8e550142026401b80211f6e016c85584bb0352093c88e86ff0c1206940398776814337f404cc03700423edc02d90ab0352093c07186ff0c1206942e080738832491a02dc073013200847db81a90082028406b800700b629ac7138b2f0746061c638872b0f89016e010803700e655147db81a901ae016c05040d7806e01ccaa2809900423edc0d4824f0082295c06b8dce814300dc0399545013200847db81a9049e010474a80d7155901ce04c80e300423edc0d480730896039404e80750142002c53340a189e63edc0d4824f0141039603980210132038c7db81a90082027403a91c880e7008404c80e3006e039403a807309e63edc0d4824f01ad0396005821e81c7026401080e3049e20c2071c03700ea0612050c38d074603a204ec4f300b5026604c80211f6e06a404e84f1000e4cd459686ff0c1241440d28ca10546043a04ec0210976093c04c80371ca2001c5b2809d021e04a494c9018813b3284855911c8133002c0e74021821600dc07180ef2156008405084a3005a026437f809d0c1204f472a8f870e6618dc25182b10c324834841822704c209740e5845101ca1c242da413d9cba32ac1578fb510a62dc2050c4a31c8a3b9c30c885316b10086085803701de42ac07180210142127c01b813f1f0e0274399813d089614941d885c11e963cd42db8fab0392441ca68413d9f0e1b547949465197102860858021006e03bc85580e3005a04fc0208f870dfe3d1439986090d7a02747f880db034a4e147ad81a707a2072c0dc85b5014238ca04ec2210492053404e40a19f0e3dbc31b8ff1191a02847ca4021821600dc07784a301c600847808e4d0c32214c5b04021806e03bc8558f870daa038c08581c307fa05c496c8ca1044209240108e49088604f2110d24708d611cc01081bd2495070e251803700823894747861910a62cf2077c1c301de39520e1c10b03860ac427881e59f0e1bfc7b7860921810276010809d249503be077810b03860794a8d850d1cd1086e278950283cb3bcc077810b03860ff472484f1093a3e5c96c8ca1000e48341f4825b0f922d720e1c10b006e070caa280371cba44740038b71001608d20e1c10b01c603bc0e180371e5213cc01b8f450dfe3d2434281e5034a06a40aa822f045639aa0f2c0371cd60a8c27983fd006e3e542218f570bcd070e01b817180de05c2085c0ef038637f401b90ab021637c20e1c0371c29042e2258fab1c21008608580212bde3d5a09bc00b1d01033608580cc81c700dc02080e32156070c0f2813700ca0c1c25b821b093a18bc95b8f0506e20d3475f421b8de200dc24e862f00160d241a683fd1db504de770813f093a18bc7cb947f006e3bdc09f83fd24a24b64a348371194204dc75941e5808200dc07181c321560794748803700823a8c225813f00823e1c3929449027b0ac409e41e5827e52220e1cdd31bfa37c403286f11c29061e15a84511fa1035e1d180d681c7061c00580e300ea38fa071c00b030e03bc07181e5038601d453341c3806e109c0e1418781de00dc0058221045a061c2868f16830f00dc118821b0746090c158844b030e3f4416d86be848700dc03a8eda846301d475b422d81de002c110822d006e08c211acec70e5632aa118c50d00ea3b1a116c03707fa08b427981c326de01d454a422d806e08b403a958e845b088c90a911d083e13fc6504223800e01d45a54221844201d46f34221844201d46ef4221806e0ff40e7822126de298a110c3fd006e22c4225844d1bd631a4003872b26e2209210dc50d157d03be020800b01de01d471140ef8016010407780751cf903be10d804101de01d473a40ef808200dc3b0821f056203bc02080751ce5087e020803700ea3a0210dc04100ea372a087c025021e101a108c62f1eba0782107c03d0e99083600581e2841300f473c4207807a078c0f78e7900ca14f440741ef807a3aca0f0c3a322f61ada01bc88d006d07564228b5282ef00f419d8845169504e6003885d165d038e03a8e3681af174c37a40ab800e038a01bc0ab006e10bc44e40ab806e021e0058e3a8093001c8e24037806e004401b842f006e021c02480ab000e2c6c5ac84ed005e2daa055c6ff0d0a0cdc003800516362dbc5ac802923022b82043c049006e0cdc0438007000a2d64014862a810f2174770406587460c1a02ec1bb02a1015e00389ea809300dc02e805700ea2184017885d0c561e8c117824f0092019400391b10cf619fc34286eb1e924f240bb930f16fd01960038aeb2aca2e02024c0492362001c33d8b1d01562c8a02bc03700ea00dc020885d005e218431587a3045e1c2c03291b10d0a001c02b406599163a9c4068b4680bb019401b404590ba21840d9403780ba035c25d8fb72062093c10c800b010e078c98086e5006e07141968044810f035c25d824f1f6e06a40058de3223a1bfc304840f034a021c64a40d780ba01040ab80d7001604e40f18ed31d7e099473c8ec91da20b5420f87890d4a1d720dfc85d0e9904e6005805d01ae1bfc34281391d7e3b4c1328f8d05463b2476886f50dd60ff42c88fab0f22)) (q (ReplayFast.packedGroup 6 0x361c42e80fe824304a408dc14f22a5043e6ac84ed1b4d04360098cc2807f002c01f80e48217005468b804d1d9903fe0048b0a81ef1434278808681df35846b38bb11ae216bc6b440ed961600246c3409d893a18bc303408781da02743c4869901de021a076c0ed002a021c07380ef866e09cc04e406b808201aa076c6ff03620f6a074c6ff0cae40b4350839f06de20da072c01507ad038e005803681bf2cbc59586651651036e02b84bb0376092c01d40d7861e240a068c07d0a1607d2062d02d07ce3d6a02bc191048900de3e68056802b00dc06287890029031601b800710ba2cc2052c2e7003d00de01b8df10022111401bc03700ea151a01bc037014a128c03a885302f9029604e803700ea13cc003911d001602941518c9516a2023c84d80ed2101007e00f927281570ac4052c4f303c9027603a8086806f01d401b4099896e063c2d184de80cb002ca75405b8016567202bc4f11da90116184803b866606ec37e4037802a021a010c1950a4246d200ac021002a127c01b807525a6556a00ac03704fe00dc03a8021002a217402b4015802a008401b85d700e9005600a8021006e00f403a804510c2001c42e803a808b2174a63403b962a2c9c58d811b15b100de00580211bc500963f2883b02b2204a010c021004a01d4017849f25a602ac430849f25a6005409f86ff0d0a001c01acae5159a50b4a674025824200941068036804b008400384a3004a21149c14025804212f400a8035004900e65b98b410b06533a01bd4cd01bd00d628684bd09421274005862f1eba07bc1038a9503c23a02012c4a3060e001c0058005004a035c59d4021806a09fc0058015006a008401d803710c213b419a8c9517ee3b3c157800700721efc31a8ed30cfe460201dc20d006d00e65468b511d9e1d1c7cf4037801600dc88e8c94806f00d4005800723462d42010c02109e2067a010c00b0042143488e8c9c8043001c01b800b004100de1be8035806a01d4430885d005e060c003911d10ba2b9201ac00b002a016c01a8a7917ce00dc27684f31cf639cc19c87bf1cfe001c59d84590e1a31fc22182af02de460201bc03500b600dc88e8c7e806f001c59d803903524bb401b82bd045e054c958929680734acc0a8818d029100de00391852c122cec15182f0806b002c01a803709e62a1c003885d13e100de00a8a0d000e44744f88a23109200940948a8907fe401c7ca86a1083e110c1b787752116418c06a82f4806b016c01a833b0a7a185429e8007006e00ec5a9930d0c5e3d7401c81b28077212415b8007299a0cec052930d0c5e3d7404c4037800e14f401b8f45093a06cc35e862f00731f0c0f08176806f212435d853d299a32847a2849d0d7a18bc0f04035800e00d404e8045002a035c91b82a3055e0a9c15280371d5e2fc465083ff04f900de1d18037045e1bfc24e907f1eb640b47bd86090c5e120c221825d02be0d1429383d3087206b484d89a5134e1a7201bc01502aa06a48fc902d035e2fe201ac05b006a001c01b81e2806b001c0f282af006a21740684035855e0a8c00a80d701c6036c13286f71ef61c74117806502aa06a406286ff0c3a00d424e8f5d0c5e0e8c83f92b70d6e40b401d803907be120c21c93272255038e30f8443093a3d747cb86b71d5e4c245f840db9d8a2ff41668eb881af001c0b58223059a2b1a062d2ed1941027627695b510ba2d4a02dc05b0016143406d84f3000e53345ab88491939016e06291c7018a002c00a8a89152a2834158800707fe27c410d885d14462a1c012805b217e0272062c0c50016143474040c5802a0314005850d01b60e8c06b40db9d762174ace40d789e614349248bfe818b002c2868ec6814b075464b40a188064dca032c5fb0bfe2754132857480b708bc1158f9b0d06110c31480a501fe03ec07b82dd025a0b0201bc85d16a1005601b800b0082082400a403780b6005401b833b10a6019201bc05b002a00f401b80a10016390c5338c6d000e2cac15b82331c69028602d80151092019601e81cc80b7005401e833b006e031402d88530016062a02dc03700b6028485584a1018a005401e800b03de1274032862f1eba078454a86190aba27c44248a22814300dc00a803d00b6002cac780c50f96005401e8037223a035c42483950141035e0038015007a00dc5ab883516a90316062800b002a0cec429820e818b016c00a803d067600dc0058deb14a637741d1855d03b21d3202dc01500b6010425b803d01a60d6c0a5960280b7002c0628037002a00f442e886100b5031600a803d001606fa050cf8d1935026601e8c5d19420784511405b836613c4ace4043867614ec1ec40318a7610b42c640218a1a2d5a00ac015004204e40108015006e00c442e80070a1a2dc2018c02110ba55dc00ac015049e3edc0108339000a00a40214015806e010400a805b00621f6427881368063010402d8031004221740e8403180b600540108339006e010442e80050052036c7c38f4b03a62d240188adc80b7005402d84f1006e1f340cf405b8042005402d885d067200dc00280291f0e1bfc36a860901320ff40038b3925b22b6a04cce6f166a12d463c405b8042217419c8037000a034c014805b0312485202dcf87000e2e140188ae8802b008401b8041002a36dc6e4810d00b61b540628f8680b74b644308c58802b) (q (ReplayFast.packedGroup 6 0x3aa01fc03f004a0cec19b8339029e04840758259008e063c071819e808f002c19d83371d7d00fe01f8121004900fe01b803f04b60ce40758025008e0abc36281a90e6211ec00f403f809a00fc012808f066e000c02780c9012e035405c807b03e2142c0a783330bb60f5204bc577012e49a2064c04d0556039204bc335095a0cdc2f584db0b11013e81b8fcb012d00fe012808f067605ec19b83390092019406a804f016604a4218803f01be01340648d131a561084132883c81bf00dc19d833901d6037c2d68ee481bf037c19c80eb01e2302478195211a5503c619c833b08d20cdc132883d1082108407840df86760cd419b83391a0639cc7418e8d009a10842348ff1110900fe094803f006e0ce4075833b066e11a406f8c331082099468f94731a69037e01b8339067611a419b800b01e2210413288af17f902ce19d833700db10c40634065811e0cec0bd857725be030c31d804f830a09e2024c33b02f60cdc06985770862013a012c02501e60124003833b066e0ce45968b2b165e2ce44178b368093001c012833700da00dc024833b004a3e1c36a806501a605ec19c82651f1a3dec07c822f06de15f4059801d01d60fdc02782af083e17a2024c335066e0122032c065000e2cdc01b833b066a0cdc06f8ac480cb019407340ad895a128c0b6861a81170cec19a84ad0946000c20e847708e611d4028931d0ac5013e81b956b0eb9009619d817b066a12b419b8025064e0ca41958275009e094c1289019063216242cc819b06b5013e19d817b004a0ca4195804f03360cd419b835b02f9013e36f81b301a604640564025809e00940cb808b035a1b7c19d8335066e107408186ed104d022e012804f0006022c19982e505ce0734028825708e614ca045c0f30006022c09881130272014439b846d01f504e60d4822f0271065e027819727b6009402781ad035d069613780d50349065e012804f035e014e0d681cd0666022c1238131032e014a0e6c0d300060cb40eb8117063a070e2398050835b034c93f833304de06960dc82a0804b00940d281ad02fb06bc0be4065806e01920d7c037010e039c032c337115e01920d6c0d327c2065e239924a82db12b4251856705d21582012c037009e072c079833b02f60cd40cb816d035e04c40e180d501a602ec0cd841d004a040c0d6808683870cec0bd8335066e0cfc05f826f033506be019833901e60cec23480eb01ce12b406a80d326720ccc7ef858b05d60b7c05b88e5000e2b420b6c1970352013c19d817b066a12b419b800302da0ccc0cd82eb05be03d42d3833f016e02e42c5416d866a0cdc06a833f02da00dc84f80e6832f013c19a8337032e0ccc06a81b9037e0cfa0cbc04f032e580425684a300060b9417682df0ad211ac07d81a581e606bc0d24197867605ec19a8337032e066c0e1419781aa06e40df8016809f02540e6804f032e0864970801a809f0254001804e839b025400181cd0432013a0e6c32f012a005c19880d304a606ce19a833b083a039c0d9833506760cdc00584ce8397000c285833b02f607ca0e3c335066e02540e1c37f003506fe19884ad09460a54a7e92e283730cd419b829d053e166c19f41b7853a0a7c2bb41ad867206b407541b3847e209a0d7c3370bd906b615781a586720cec19b846904b2067e1408850831f096419c833b08d20cdc2268851030e0e520c6c82d0fd20504400418b811e000c1b1418985220a3c2bb4185800606120c3c03728e50616187831100f5060e19d833706720f3c0db881082fb0cdc3aa41398272039a0b5cbaf1aa635446a78d5b02d635720bdc4a327ae004a0bbc03723b505c601b8f3c82df00dc80e416b87fe0f120aec0370de905669f18153806e12720a8c0370df5053601b88ae829306a48864139806e180a050c037014100d6079803500022c2a01ac03501e62c2a01ac03527ad04de29e84092bd900d625e813702fe213425b813f006e00f437f8685163e0d6c01a8b30826f442c25d849f0a7a04dc0918107027207e40bd82150f4e443400b934923c20ab40154139862e0c248dd413782fe444c29e81692592043e05d93b281e7005411e40ef82fe054a071c2af056637e2064cd8b002a013469140a3a226581c199826b2c0e05ec0b440838106000204dc2970536054a045c28d0ea501b6005806c810300542bf40778c5a1d2c077403984ae004c2bb801701ce58040268bb7104e1e2c3d5874b01362ec201bc037002a00e42bf804d00ed01ce43d808b0ed5011e02680150afe00fc6704039a15600e403980368073038c01bc10f027200e4a0195bd005e4d740238009006d00e627381390672043c0a4800101e63ee4017812702fe06049eb84472216444c09d816909a21e9c12d87890266041409b833301924ce405d9167251e00e488682ed05be116c2e5403989ce08bc16e82e90b96110c01c82291caa512408483eb0d9e18947aa80a3068e2f5c1b88bdc80731a0c7cb80391d7e11f473c40398d063e5c33e871d09ce00e404083eb1e4e0ff475040398c5e3034004803881e7043c0a48001027204f4000817f00520534885816902461e7418793ff01e505369eb8000829304e4ade810e827b1e9c9eb4139821e024ca60807503c6503c0049382826f442c0f6817f281e079c124910d0376071a087cd5909e6363c087802f025b) (ReplayFast.packedGroup 6 0x354199801f0bd6005c02a803f004a0cec0bd80030672034c08e804900a203ec9628c4b10de205c03187d680a3047402a80e706760cd425683370946000c19c82df05ba0b8c03b805080930154073833b066a12b419b84a300060ce4236846b08de0124039401d80320074137801901be17ac2f7801d065a0b040238095002e015400180bf258a070408980fb006711b4028401d808e025406f80190bde000c199801d03ae045c93f80af1fbe070a00ec01901be17bc0238095066600cc00e8335066e000c0328257009211cc299837e80cb006406f85ef008e02541998033003a12a401f801f0a3617ac00b805501ce009419d817b066a0cdc001833900ca01e402882ed0a62135497c808b00e101e602a80e706760cd4256833709460ce423c807788e601ce2b48071976e209c435862d076a027a032c1112c020282029c04f01f6312a024d31d254900ce00c80df0bde011c04a804903320ccc254803f003e146c26b84c1002e01542b68025067605ec08e80650b0a014c01940658032037c2f78047012a01240cc8333023a12a401f801f0a36135c260801700aa15b4012833b02f602fc962805380ca014c34f857c80cb0cec19a808b015a2edc12b87ab10fa1e2c046828a8093037c254803f003e146c00c85ef002e0154073833b02f600942d9828f053a0a5405f92c5037e15f404b40478092037c254803f003e146c00c85eb0bde009419d817b00060ce4a47863f00360ccc0cd93b508f20474239846d0096565494b869f008d012606f84a9007e007c28d80190bd6009419d817b066a0cdc001837f20da14ac8bf833b095a128c001833908f211b4239847b0ac2012c0e082df05ca011e07d80b501c9007e06f80190bde005c02a81ca802f006401f80df004a0cec0bd800309520ce40168b0b011e3d4c03e9081002e17ac00f849b18961dba00bc0df007e3d4c0f48003011e01f419d817b0952145c0238189016e15dc00b819a808f12a406f803f0a2e023c001807d00320cec0bd84ad0b1a162405c81b720da16cc2bb401f867213f419d84a90bd6144424d8c4b0111006606f803f00323d4c0f881e9011e009419d817b066a12b425483392102012403280d50666099c00f851701e211e4045816d176e053c43c85c31895007e00c80df007e3d4c0f881e900ca035419982670006023c03e80492102015427e8025067605ec2548511269e01cc2d1811d264a574c00f401986760cdc03b8019063200e6189806c803301dc00c804706760cd419b843100720dfc31d80d50039011e01f80df000612a404a80470a364f7410e949e808f084c0e34019807e037c00184a9003214ac285851a803301dc19d833700320354218803906320c4c063403986760cdc218817b000609e419980c7258a01c49a7401986760cdc03d804700ee4d3c03c801901ce0cec0bd827905260a3405e863b007101ee03b80790032039c19d817b017e030413c8293051a4a040cc803880f30c6418980be803301dc00c83190626406200cc0d3067605ec19b843101861d7413c828d0afa4b1200bc01909b2005a03bc33b02f600fc06f84a90a3a145c10b949903e60c54059403fa5ba029c06780e901a600fc03c80df09fa009419d817b000612a402a808f00f604bc0a780f925ca17d403985a321ba574c95082be80e70cec19a8337011602b45db8257104e01cc260807681f3033c07480df029e0cdc19d843100f2023c0c5805501a600fc27e802502f60cd4254851901e2022c0568bb7009e204c43a876b110220ec24082030ae20492078d06d0b49033e053807901be009419d817b095a000c254802d25ba0154047807b01e2146406780b9017a15dc934858909ae4b82078c33909fa0cec97285eb08d2312c3b780898112222a067c003011e01ec19a84ad066e12a428c858d0b0e02dc83685b0807f0ca4053832d057e01e406f8025067605ec19c80d501d215b413781b9007e11a4625888f102e2144420878f08820bdc06740e980ca4b72053c337067203c403c8003223e4b7203cc3b101be0724289807901d2029c02a808f03e2046c06f84fd004a000c19c802d01d6040c07c95d30b760afa081c037067605ec19c8d651aa60abc0bc8fd681f30cec0bd80f91aaa359c15787650112215207cc037089a225c85140a7867605ec03c80e902ce07cc04a80e7067605ec03c80e901be145401284ad000612a40f9934b042617f402580170c4611c405385cd014101e619b833900f20f22074c337067203a4078c08f079103a619b83390792046c06f8515066e000c19c850b079245fc0a78025067605ec25684a309520ce423d847308f2007c9ed85690b860396625804e81bf037c19b8339078d037e012833b02f60cdc19c80d101be2c2a068c33b02f6000c04780d11ea5038e1e780df83ee03244088009019b07ec6c440cb83ba3642064c0c91b0a0edc6c440c987720ed46c840a186760ce42348c4b0319027e3f08d64812f0cec0bd8335066e2edc12b841d104e06943a5809f0c5a35846b780a11761013e19d8335176e107443c403986760cd425180390db6107201cc025067605ec19a84ad0946159c5db8039104e1f940a087fa808f10c4061403f895a09bc0dc9398804b00dc01f8087004a0cec19a8337067236e46dd8db71b7a336c0268dc92b42032c0748bbf019a)))) (q (q (ReplayFast.packedGroup 6 0x166028802100b201ee62780a319710146010809300a201646308cb9013214f41bb8ca080b3016442480e480b3054c004804716fa0adc77b405182a6011c0288df100120adc58f40518562140c04f822f0291010e00a8dad1ab2021400a80431b4201641cf83a30416363a021c0151ab20ac46ac802d0086027a010c07b004201440058dad0a7a02641bb8d8e80f7014404e853d00f60abc04c80b880f7027404c807b013a14f402880b986ee392203dc07b00a10276028802101b2170403d8e6a813315ec07240518042385400480350af602746f8402184660082021c1a9007246d46684021817200840438e491ad60024ade8b30804302e40288863002a00b46c7808509ee0374081804301320082081c0151b420164004839f0d922c2a06ec4bb00bd021600a8da7010a142458540518172024c005805119a102e66f880b9012656ca05cc0151ab20024ade8b1e8067013c7b7803d04ca3e2405c8033072a03745e1407981ee3b7403c810a81fb001c00b8b5681f7291406bc0f7152903466648d2123fa347a03bc0770049014615880511b5200942818609001208bc11b807f1616005c5038413235502ce04280fe8143111c04940858142002c6bd800b067602141558d59097a211407440a18676214c005885d1b1e054c0238a4d01a24572042c85d001604fc0498d8f01f6012c7a480fd1b52028404e80b31a9e08dc0d88bb300ae021407540a181f604fc049800b01ae04fc049800b01fa36a46c780d1014103f601286570472051c00b800b027e024c01c40b3827e024c04e80b281f704fc049800b040a20fc6d48239004a195c01c814681f321746c740f58302024a078c02500a618241178149008902ae01e80ab1da903a602f8c4e81cb002401a408586760212071c1b10089037e00b8a3e815b02b46dc40db807a56cc6f140d7802e290a06ac2a3007d02e613280b880b7005c02d405d889a0172069c0032aa9034600b9554819f00f46c34047874618bc7ae92b706ba011a010c4b7004102661988098819b1864043407980f2021a02dc0f300b5028e00a81428107028c04140cb802a363a064c33b02f501f603e808680770abc01d40c5817a353a061c65d02b9030600a8d86817f08e403940bd840a36a205cc23700a502de00a80ea816b06a40b840b39afa4cec6a740af82a63d743578f6723ba110c1cf835306de473c8a240ad810e358a054c3fd00a9029e0088d87013a061c0048d7b189e0df45854037806e14b2043c037010d027601b809c814b00dc9dd40a1806e031204fc0371ed9026e01b84cc812f00dc054408f806e1fc2046c0372119022e01b93c6811300dc37c407d806e533203dc03721c901e601b819c80ef00dc1ed4073806e22a2038c037070501b601b95a280cb00dc7a54063806e40d2030c0372351017e01b911c80bb00dc7d54059806e47ca02bc0372811015601b902c80a700dc7bd4051806e3df2027c0371f0d012e01b8f44809300dc8614047806e0e2a022c037034500fe01b8f70807700dc0d3403983be3562019c0372465000e0018842804b00dc37f401f806e1eba00ec15122a1006600484011615005e0018852801f003c49a8933098624c2007c00f130a131c4bd400f899225e2001c4a3066a0cec0bd8017027e0054001832904f6064404d91a12566015c9588577083a2edc14c864110261e2c3f2887d040211040ba86330cbd000e2518017002a0cec0bd83350006006400e80db00ba06ec01d8045004a06540aa82c90492102c17385a1083a2edc025881310961fec43e800f05ee07fca6c878a803b00642548017002a0cec0bd8335066e0ce400e8b0b003e0c54188831925be40dc96e851d0192060c4088873107221b40b5857103b636c200fc01906760cdc01c803f0066005c00a833b02f6006400e833700da0ce45858327066e12a4120851d003d00fe00c801d25b900ce00b8015067605ec00c801d16160cdc19c803f018e0c3c18983c9066e12a419c851d006500fe00c92de80670324408876900b21f3a00ec08f025e0614059401980060064047801d0256009600b84a3037600ec0528154803b0ce419b8019078e034200cc017002a0cec0bd833706722c2c00c801d079e07dc06481831022032c06685231abe076c6d9401d802e128c001801d004a06ec01d804502aa0b9c019803e808b005c25181bb254e00ea01fc01d0032005c00a833b02f6128c0018339004a036c0dd803b02aa09241738052804b12a42f792dd0a39007600c8017002a0cec0bd84a3095212b40018339081600fc01d832b062e0c5406b82752032007407e92dd1896145c02785990a61007619d8003067211a408980f4803312b425480250bd6007401f80190b99007600e8025802e0cec0bd8024807f128c00b833b02f6102c02240198946005c19d817b0032009400e840b062a00ea012c339002a2c2c19b80e280330ce419d817b002e00545858337003200741e7801f81921f3c02f8810803b0cdc25483390bd60f2428e401988860cec0bd84a3002e005425681f7081617ac01d82750b1a107c6cc80372109005e19d817b095a12a401280df007e005c02a80190a3a145c10b81f3062a0c2400e85cd08de185a00ec33b00060ce400e92eb08d1007619c833b000603f4625886f00c21f5a00cc01901be17bc0238095003a) (ReplayFast.packedGroup 6 0x4c00a805d189d006600080151b31004e00080190026334200cc019000e021c00e814500450076011842b01cd0066684802301ce009c03a401180fa02da005c0750009001e0008011000a001c005801500320044002801d0056363c0a98009008e037c585402b80320054008812c8033060401980170f12054c0158019002200142108f970d5e007400483ed163a01c458c40338022001400c801d003e0024031806d07ee00dc0198ac2806f007400c8011000a0024036801f281e38440bf9031207600440028019003a001c5618bcd10ba21fcae4402b82fe4ffc709401180de0044015842f0032007403a802f0fea442c890810704b6054c012910d0c1e1a1411782291b8900ce0168b788057004400a8d588023001c073885d00223382014c159000900760008007003a338c6e784bd002a35546de80ef045e09fc00292af02fe014c004825b163605940f58100803b374c0008007005612f425c810d01ce00a4675804119d22e6c00e841f06da008a015c27f000a00ac00a8033014203fa019c0a10056005442e837d1b1e025c621402b800209fc00280070017002c08640298002001c035810c804f013c36a8027078256ec1b7816f073e0e5ca874007800204fc009800d000e2c7c01480050856000409f8013001a01d40114029800204fc009800b0019008e0058004801b356400680751ad60034017802300520ac46d695e51b4e2c2c0ed80250c12038c0378a4a80530094304808d0085008e0008d990052363c6ac8d6b189e0034157809f004600e2014c13f070203ac030800c8047008c393400d801a363c0028339001209cc014400d801a00046cc400d870204fc00280a7001a00240c3802901d6005c1be8129148601b40528a070886406484d825b01a90036002800d030e3112006c0a700062902002c033000a00ac68c4005800a378c006815b006d0036006803301ee016a006c00d006500de000802b002629145298a35009a035a015c02b0181001600280331d66378c01b800710ba2d3a01bc08101ee00540ab8d21011203f407d40358002004c890825b2216072407840339b0e00ae0008013221644840e4825b1bc638ec00080f10025001607a80051b1e03d405680f51aa200ac66484b7032a05dc1578861189100ae6a8804b1e921e2452288610362015c6244005806600d401b800716960ce400a80e7000e00ac002403780661d3201ad4e7006703d405680f501f207f400b885d002a2a1c689804d00d23aea018c0011ca900b625d806680570134011802713e201a45ab4019800237f2006c007002e2c5a000c00d0356000400c80ce804303a46b54019800203fc006c00d002a00f411d80190002036a00cc019001a005c01e839880330064006804d000200f40158ea31daa0084424807a805701a40434019801a0814020823f002e021c00a8019029a190a00cc087009a006404d8f28803302fc043400d800235ac000802b0702005c0068cd10072356442480eb0032167405e402b80020142006c017001a212400c400d801a0cec25e8845000203a46ac4019800200f46c38a4b1af60084627400d9ad600063e5800d0302003401e8001088e4f5c0bf84a102d20e141fa400188aa0034000833b000a0064016940f005500660068001010606f400c910c805b003419d90430002444c42286e302fe04d4250810f02d1006600693d7003200340a581688033003401e8019094212f425b814b021e0cfa00cd3d70019000600c805901ea000200cc7cb003200040c0800c803300f46f1803d1d9e00f419d8019005a033c00381a08033033c00a803d01c1000601e80191bc600f400c8001040a38ec76880311b0e005405f8d188063006401e8e3b00020cec3e5800d097a017c64a80b1108a3acc01b80aa8003000400c80908003006401e8de3003200f4018833b0002214c0a98e79151a218c76a853d0af608447594031803200f46c38019007a00541eb8015007a000400c8031006601e40684033802a00f46f4803319bd00c601e842d10920e5401f825b018e04bc2fb80308003006403f8085007a378c0258f49006a03cc01e81db0076361c29e803d0676000473c8c950f86410c75983771519021600c803d1d9d01fe00c803d00fe379476c8b5310c603346c4407f8032058c03f803d0a122d4203fc03d1da900de00084bd026d006601b80e50f9600dc042807f003202645a081db077206d204cc059006e111c0004037806e028402c4037803238ac00c807f00b2024c01b82af10923212042c0850016369a042ce6700fe021404984bd0676017c0048b77108a32ca042c0191d3901fe03f82ab010a002425e80150676383c6ac8b1f108a56f46308df1082202bc70a40858032374a03fc0191c0e01fc09f809280ff01fc00580c480ff374c6ac81730082030c5e54037a91600fa014c12716150066014833b0032296c429843c803300a403f8019067600dc5378853032500de03f802906761f2c01b8853060e4f5a01bc33b00122ddc01a8b7b13f22df43c490430562178c5ae803715c9006600a8019149501fe0498059801602cc6b540438f12292a014c0590126016402180211cbe31d4733807f005204f203fc33d098a165c72440598016010c6b54051856e363a021c02100a201642d4807f002a010c627407f8556012c7a4807f2b65)) (q (ReplayFast.packedGroup 4 0x3c25e827f001e005400180a1001603b2007c00f0046001c073885d001e1cac008400f80060284668400b8572000e00c8013003a002c00b95bd00ea060400192af223607141bf90628007002cade8075000612ec007400b82fe4ffc00080030fea107406495e702fe04ec00581330036127c8859121020a0c3c05d800f201201d4017886107261514091879d258e047c23f400f800e00040028035001d006e957825501dd003e08480631ca9002e00380010fea000c0c0841d02fe01bc002800b2462006c99c80950a6200d4084800f17ba01b4729400b83020dfa001c007006a000c19c87890229000ea0680070302008488581c9003e000c0058027016a3eda013c04f0daa009ca328e68804f31e463d806f011e0012005c0071c8e393c0258f49008a06a47db8e4d0a1e002a010c01f000600c400080070116329200fd10b02fe03242af95e6803b00647158035000d006600c8013002a35ea00cc013003a001c0278f6f00963d2400a80cb00320084013801f0091009e00a8861189d007e25d8da907fa007c0144021802a35aa00ec0130032005400e802102a63e5c1319253189d008600a8bb907fe01b402a8005208e555200ec0130032005400e800301a602a402a8da907ee00b200ec0130032005400e8da90976001c00a8020803b) (q (ReplayFast.packedGroup 2 0x1cc005814102c200fa005c00100060014003807302be089403240098006000403b8006800b000c04380068007000c00680008007024c09f8001801e000c25e827f000a003c00180a1002a0024585837d0002003c00180a10016032c0c3800f0006028400a8c4e800300040078015000602846cc400b8006) (ReplayFast.packedGroup 0 0x80050006001c012865b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33583 : (runProg 6 (evenMask 217) (s33583,get4 s33583 0) p33583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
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
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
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
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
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
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h66 h68 h73 h75 h85 h89 h110 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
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
  have good : Claims4 f s33583 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z4352,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1206 32),Z6900,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2146,Z7265,Z2146,Z2146⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7670 u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z351 u67 67),Z4672,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1420 32),(R (R Z6996 u54 54) u118 118),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2402 48),Z7445,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3559,Z7740,Z3559,Z3559⟩⟩,⟨⟨Z676,Z5116,Z676,Z676⟩,⟨(R u32 Z1580 32),Z7094,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2795,Z7522,Z2795,Z2795⟩,⟨Z3794,Z7816,Z3794,Z3794⟩⟩,⟨⟨Z1019,Z5821,Z1019,Z1019⟩,⟨Z1871,Z7168,Z1871,Z1871⟩,⟨Z3032,Z7595,Z3032,Z3032⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4434,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1245 96),(R Z6935 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2203,Z7287,Z2203,Z2203⟩,⟨Z3395,(R Z7687 u85 85),Z3395,Z3395⟩⟩,⟨⟨Z478,Z4740,Z478,Z478⟩,⟨Z1463,Z7014,Z1463,Z1463⟩,⟨(R u113 Z2508 113),(R (R Z7463 u54 54) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3632,(R (R Z7761 u54 54) u118 118),Z3632,Z3632⟩⟩,⟨⟨Z724,Z5236,Z724,Z724⟩,⟨(R u32 Z1637 32),(R Z7114 u85 85),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R Z2861 u54 54),Z7538,(R Z2861 u54 54),(R Z2861 u54 54)⟩,⟨Z3855,(R (R Z7843 u54 54) u118 118),Z3855,Z3855⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z6293,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1925,Z7206,Z1925,Z1925⟩,⟨(R Z3100 u128 128),(R (R Z7618 u54 54) u118 118),(R Z3100 u128 128),(R Z3100 u128 128)⟩,Z4146⟩⟩,⟨⟨⟨Z277,Z4496,Z277,Z277⟩,⟨Z1333,(R Z6960 u89 89),Z1333,Z1333⟩,⟨(R u48 Z2261 48),Z7410,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3455,(R Z7703 u89 89),Z3455,Z3455⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4854,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R (R Z1514 u85 85) u89 89),Z7038,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2628,Z7488,Z2628,Z2628⟩,⟨Z3668,Z7778,Z3668,Z3668⟩⟩,⟨⟨Z894,Z5435,Z894,Z894⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7132 u54 54) u118 118),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2946,(R (R Z7559 u54 54) u118 118),Z2946,Z2946⟩,Z3877⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z6419,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2016,(R Z7228 u85 85),Z2016,Z2016⟩,⟨Z3147,(R (R (R (R Z7638 u54 54) u85 85) u89 89) u118 118),Z3147,Z3147⟩,Z4202⟩⟩,⟨⟨⟨(R u3 Z318 3),Z4602,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1371,(R Z6980 u85 85),Z1371,Z1371⟩,⟨Z2338,(R (R (R Z7429 u54 54) u85 85) u118 118),Z2338,Z2338⟩,⟨Z3515,(R Z7719 u89 89),Z3515,Z3515⟩⟩,⟨⟨Z634,Z5058,Z634,Z634⟩,⟨(R u96 Z1548 96),Z7075,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2677 u115 115),(R Z7504 u85 85),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3733,(R (R Z7798 u54 54) u118 118),Z3733,Z3733⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5625,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u3 Z1783 3),Z7149,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2993,(R Z7578 u89 89),Z2993,Z2993⟩,Z3998⟩,⟨⟨Z1173,Z6645,Z1173,Z1173⟩,⟨(R u48 Z2050 48),(R Z7244 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3211,(R Z7654 u85 85),Z3211,Z3211⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4366,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1216 32),(R Z6905 u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u110 Z2167 110),Z7270,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3328,(R Z7674 u85 85),Z3328,Z3328⟩⟩,⟨⟨Z377,Z4694,Z377,Z377⟩,⟨(R u32 Z1431 32),Z7002,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2406 48),Z7450,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3572,Z7744,Z3572,Z3572⟩⟩,⟨⟨(R Z697 u46 46),Z5186,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u96 Z1600 96),Z7100,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2813 u51 51),(R (R Z7526 u54 54) u118 118),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3823,Z7821,Z3823,Z3823⟩⟩,⟨⟨Z1024,Z6029,Z1024,Z1024⟩,⟨(R (R Z1893 u5 5) u33 33),Z7188,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R Z3047 u115 115),Z7601,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4086⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4446,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6942,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2229,Z7398,Z2229,Z2229⟩,⟨Z3418,(R Z7691 u89 89),Z3418,Z3418⟩⟩,⟨⟨Z498,Z4770,Z498,Z498⟩,⟨Z1479,Z7018,Z1479,Z1479⟩,⟨(R u113 Z2516 113),Z7471,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3639,Z7765,Z3639,Z3639⟩⟩,⟨⟨(R u75 Z761 75),Z5261,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1644 96),(R Z7118 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2866 u54 54),Z7543,(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3861,(R (R Z7847 u54 54) u118 118),Z3861,Z3861⟩⟩,⟨⟨Z1095,(R (R Z6329 u54 54) u118 118),Z1095,Z1095⟩,⟨(R u110 Z1955 110),Z7211,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z3105,(R (R Z7624 u54 54) u118 118),Z3105,Z3105⟩,Z4162⟩⟩,⟨⟨⟨Z289,Z4526,Z289,Z289⟩,⟨Z1350,Z6965,Z1350,Z1350⟩,⟨Z2309,Z7414,Z2309,Z2309⟩,⟨Z3465,(R (R (R Z7707 u54 54) u89 89) u118 118),Z3465,Z3465⟩⟩,⟨⟨Z565,Z4910,Z565,Z565⟩,⟨Z1519,Z7045,Z1519,Z1519⟩,⟨Z2648,Z7492,Z2648,Z2648⟩,⟨Z3683,(R (R Z7782 u54 54) u118 118),Z3683,Z3683⟩⟩,⟨⟨Z920,Z5439,Z920,Z920⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7136,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2965,Z7565,Z2965,Z2965⟩,Z3881⟩,⟨⟨Z1148,(R Z6529 u89 89),Z1148,Z1148⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7232 u85 85),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3155,(R (R Z7642 u85 85) u89 89),Z3155,Z3155⟩,Z4216⟩⟩,⟨⟨⟨Z329,Z4618,Z329,Z329⟩,⟨(R Z1385 u11 11),(R Z6984 u89 89),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R Z2347 u111 111),(R Z7433 u85 85),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3522,(R (R (R Z7724 u54 54) u89 89) u118 118),Z3522,Z3522⟩⟩,⟨⟨Z646,Z5065,Z646,Z646⟩,⟨(R u96 Z1558 96),Z7079,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u49 Z2692 49),(R Z7508 u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3759,(R (R Z7803 u54 54) u118 118),Z3759,Z3759⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5640,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z7153 u54 54) u118 118),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2997,(R Z7582 u89 89),Z2997,Z2997⟩,Z4020⟩,⟨⟨Z1184,Z6888,Z1184,Z1184⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7249,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3236,(R Z7658 u85 85),Z3236,Z3236⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4392,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1229 96),Z6910,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2171,Z7275,Z2171,Z2171⟩,⟨Z3337,(R (R (R Z7679 u54 54) u85 85) u118 118),Z3337,Z3337⟩⟩,⟨⟨Z382,Z4702,Z382,Z382⟩,⟨(R u96 Z1445 96),Z7006,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2410 48),Z7454,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3613,(R (R Z7749 u54 54) u118 118),Z3613,Z3613⟩⟩,⟨⟨Z705,Z5213,Z705,Z705⟩,⟨(R u96 Z1604 96),Z7106,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2822,Z7530,Z2822,Z2822⟩,⟨Z3830,(R (R Z7826 u54 54) u118 118),Z3830,Z3830⟩⟩,⟨⟨(R u68 Z1029 68),Z6065,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1901,Z7195,Z1901,Z1901⟩,⟨Z3054,Z7608,Z3054,Z3054⟩,Z4114⟩⟩,⟨⟨⟨Z262,Z4458,Z262,Z262⟩,⟨Z1309,(R Z6948 u89 89),Z1309,Z1309⟩,⟨(R (R Z2236 u108 108) u111 111),Z7402,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3434,(R Z7695 u89 89),Z3434,Z3434⟩⟩,⟨⟨(R Z508 u73 73),Z4775,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1484,Z7026,Z1484,Z1484⟩,⟨(R (R u113 Z2521 113) u115 115),Z7478,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3654,Z7770,Z3654,Z3654⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5375,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u96 Z1652 96),(R (R (R Z7123 u54 54) u89 89) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R Z2892 u104 104) u118 118) u128 128),Z7548,(R (R (R Z2892 u104 104) u118 118) u128 128),(R (R (R Z2892 u104 104) u118 118) u128 128)⟩,Z3869⟩,⟨⟨Z1101,Z6361,Z1101,Z1101⟩,⟨Z1977,(R Z7216 u89 89),Z1977,Z1977⟩,⟨Z3115,Z7628,Z3115,Z3115⟩,Z4174⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4536,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1354 u89 89),(R Z6972 u85 85),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2315,Z7419,Z2315,Z2315⟩,⟨Z3491,(R Z7711 u89 89),Z3491,Z3491⟩⟩,⟨⟨(R Z591 u4 4),Z4924,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1523 32),Z7050,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2665,(R (R Z7496 u54 54) u118 118),Z2665,Z2665⟩,⟨Z3699,(R (R Z7788 u54 54) u118 118),Z3699,Z3699⟩⟩,⟨⟨(R Z932 u66 66),Z5455,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R Z1760 u66 66),(R (R Z7140 u54 54) u118 118),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7569 u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3885⟩,⟨⟨Z1159,Z6571,Z1159,Z1159⟩,⟨(R u48 Z2032 48),(R Z7236 u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3181 u46 46),(R Z7646 u85 85),(R Z3181 u46 46),(R Z3181 u46 46)⟩,Z4226⟩⟩,⟨⟨⟨Z336,Z4642,Z336,Z336⟩,⟨(R u75 Z1403 75),(R Z6988 u89 89),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 (R u110 Z2378 110) 112),(R Z7437 u89 89),(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,⟨Z3533,(R Z7732 u89 89),Z3533,Z3533⟩⟩,⟨⟨Z658,Z5072,Z658,Z658⟩,⟨Z1570,(R Z7083 u85 85),Z1570,Z1570⟩,⟨(R u49 Z2699 49),(R Z7512 u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3763,(R (R Z7808 u54 54) u118 118),Z3763,Z3763⟩⟩,⟨⟨Z991,Z5743,Z991,Z991⟩,⟨Z1821,Z7157,Z1821,Z1821⟩,⟨Z3018,(R Z7586 u89 89),Z3018,Z3018⟩,Z4042⟩,⟨⟨Z1194,Z6892,Z1194,Z1194⟩,⟨(R Z2133 u73 73),Z7257,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R (R Z7662 u54 54) u85 85) u118 118),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z4414,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u96 Z1238 96),Z6914,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u110 Z2181 110),Z7280,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨Z3375,(R Z7683 u85 85),Z3375,Z3375⟩⟩,⟨⟨Z459,Z4733,Z459,Z459⟩,⟨(R u96 Z1452 96),Z7010,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2469 48),Z7458,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3617,Z7757,Z3617,Z3617⟩⟩,⟨⟨(R u110 Z715 110),Z5217,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u96 Z1608 96),(R Z7110 u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2835 u115 115),(R (R Z7534 u54 54) u118 118),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3848,(R (R Z7833 u54 54) u118 118),Z3848,Z3848⟩⟩,⟨⟨(R u68 Z1035 68),Z6197,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1920,Z7202,Z1920,Z1920⟩,⟨Z3080,(R (R Z7613 u54 54) u118 118),Z3080,Z3080⟩,Z4130⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4484,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1316,Z6953,Z1316,Z1316⟩,⟨(R u48 Z2253 48),(R (R Z7406 u54 54) u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3447,(R Z7699 u89 89),Z3447,Z3447⟩⟩,⟨⟨(R u75 Z545 75),Z4779,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1490,(R (R Z7030 u54 54) u118 118),Z1490,Z1490⟩,⟨(R u113 Z2556 113),(R (R Z7482 u54 54) u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3661,Z7774,Z3661,Z3661⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5424,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7127 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2930 113),(R (R Z7552 u54 54) u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3873⟩,⟨⟨(R Z1121 u54 54),(R (R Z6383 u54 54) u118 118),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1996,(R (R Z7222 u54 54) u118 118),Z1996,Z1996⟩,⟨Z3134,(R (R Z7634 u85 85) u89 89),Z3134,Z3134⟩,Z4194⟩⟩,⟨⟨⟨Z308,Z4546,Z308,Z308⟩,⟨(R Z1358 u89 89),(R Z6976 u85 85),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u110 Z2328 110),(R (R Z7423 u85 85) u89 89),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3500,(R Z7715 u89 89),Z3500,Z3500⟩⟩,⟨⟨Z618,Z4953,Z618,Z618⟩,⟨(R u32 Z1534 32),(R Z7070 u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2673,Z7500,Z2673,Z2673⟩,⟨Z3706,Z7793,Z3706,Z3706⟩⟩,⟨⟨Z941,Z5506,Z941,Z941⟩,⟨Z1765,Z7145,Z1765,Z1765⟩,⟨Z2986,(R (R (R Z7573 u54 54) u85 85) u118 118),Z2986,Z2986⟩,Z3978⟩,⟨⟨Z1163,Z6613,Z1163,Z1163⟩,⟨(R u48 Z2044 48),(R Z7240 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3191,(R Z7650 u85 85),Z3191,Z3191⟩,Z4246⟩⟩,⟨⟨⟨Z346,Z4656,Z346,Z346⟩,⟨(R Z1408 u89 89),Z6992,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 (R u110 Z2388 110) 112),(R Z7441 u89 89),(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,⟨Z3543,(R (R Z7736 u54 54) u118 118),Z3543,Z3543⟩⟩,⟨⟨(R Z667 u73 73),Z5091,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1575 32),Z7088,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2724 113),(R (R (R Z7517 u54 54) u89 89) u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3769,Z7812,Z3769,Z3769⟩⟩,⟨⟨(R Z1015 u4 4),Z5770,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u68 Z1848 68),(R (R Z7164 u54 54) u118 118),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7591,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4056⟩,⟨⟨(R Z1198 u85 85),(R (R Z6896 u54 54) u118 118),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2138,Z7261,Z2138,Z2138⟩,⟨(R (R Z3262 u111 111) u128 128),(R Z7666 u85 85),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩,Z4342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4354,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1209 32),Z6902,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2156,(R (R Z7267 u54 54) u118 118),Z2156,Z2156⟩,⟨Z3318,(R Z7671 u85 85),Z3318,Z3318⟩⟩,⟨⟨(R Z352 u67 67),Z4674,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1424 32),Z6997,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2403 48),Z7446,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3560,Z7741,Z3560,Z3560⟩⟩,⟨⟨Z692,Z5122,Z692,Z692⟩,⟨(R u32 Z1581 32),(R Z7095 u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2796,Z7523,Z2796,Z2796⟩,⟨Z3799,Z7817,Z3799,Z3799⟩⟩,⟨⟨(R u68 Z1021 68),Z5835,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1873,Z7169,Z1873,Z1873⟩,⟨Z3035,Z7596,Z3035,Z3035⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4438,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1247 96),Z6937,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2211 u11 11),Z7288,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3397,(R Z7688 u89 89),Z3397,Z3397⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4751,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1466,Z7015,Z1466,Z1466⟩,⟨(R u113 Z2509 113),Z7465,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3633,(R (R Z7762 u54 54) u118 118),Z3633,Z3633⟩⟩,⟨⟨(R Z747 u11 11),Z5242,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1639 32),(R Z7115 u85 85),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R Z2862 u54 54),Z7539,(R Z2862 u54 54),(R Z2862 u54 54)⟩,⟨Z3856,(R (R Z7844 u54 54) u118 118),Z3856,Z3856⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z6307 u89 89),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1931,Z7207,Z1931,Z1931⟩,⟨(R (R Z3101 u108 108) u128 128),Z7620,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4150⟩⟩,⟨⟨⟨Z281,Z4506,Z281,Z281⟩,⟨Z1347,Z6961,Z1347,Z1347⟩,⟨Z2295,(R Z7411 u85 85),Z2295,Z2295⟩,⟨Z3456,(R Z7704 u89 89),Z3456,Z3456⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4904,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R Z1516 u85 85),(R Z7041 u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2645,(R Z7489 u85 85),Z2645,Z2645⟩,⟨Z3670,Z7779,Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5436,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1734 u2 2) u33 33),Z7133,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2958,(R (R Z7560 u54 54) u118 118),Z2958,Z2958⟩,Z3878⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R Z6463 u85 85),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2019,(R Z7229 u85 85),Z2019,Z2019⟩,⟨Z3152,(R (R Z7639 u85 85) u89 89),Z3152,Z3152⟩,Z4210⟩⟩,⟨⟨⟨Z320,Z4606,Z320,Z320⟩,⟨Z1373,(R Z6981 u85 85),Z1373,Z1373⟩,⟨Z2339,(R Z7430 u85 85),Z2339,Z2339⟩,⟨Z3517,(R Z7720 u89 89),Z3517,Z3517⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5059,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1549 96),Z7076,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2678 u115 115),(R Z7505 u85 85),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3735,Z7799,Z3735,Z3735⟩⟩,⟨⟨Z967,Z5629,Z967,Z967⟩,⟨(R (R Z1786 u33 33) u51 51),Z7150,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2994,(R Z7579 u89 89),Z2994,Z2994⟩,Z4006⟩,⟨⟨Z1174,Z6884,Z1174,Z1174⟩,⟨Z2083,(R Z7245 u89 89),Z2083,Z2083⟩,⟨Z3222,(R (R (R Z7655 u54 54) u85 85) u118 118),Z3222,Z3222⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4370,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1218 32),(R Z6906 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u110 Z2168 110),Z7271,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨Z3331,(R Z7675 u85 85),Z3331,Z3331⟩⟩,⟨⟨(R Z378 u4 4),Z4696,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1432 32),Z7003,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2407 48),Z7451,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3574,Z7745,Z3574,Z3574⟩⟩,⟨⟨Z702,Z5209,Z702,Z702⟩,⟨(R u96 Z1601 96),(R (R Z7102 u54 54) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2815,Z7527,Z2815,Z2815⟩,⟨Z3827,(R (R Z7823 u54 54) u118 118),Z3827,Z3827⟩⟩,⟨⟨(R u68 Z1025 68),Z6035,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7190 u85 85),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z3049 u115 115),Z7605,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4096⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4450,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6944,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u75 Z2230 75),(R Z7399 u85 85),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3420,(R (R (R Z7692 u54 54) u89 89) u118 118),Z3420,Z3420⟩⟩,⟨⟨Z501,Z4771,Z501,Z501⟩,⟨Z1480,Z7020,Z1480,Z1480⟩,⟨(R u113 Z2517 113),Z7473,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3641,Z7767,Z3641,Z3641⟩⟩,⟨⟨(R u75 Z762 75),Z5267,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1645 96),(R Z7119 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2873,Z7544,Z2873,Z2873⟩,⟨Z3863,Z7850,Z3863,Z3863⟩⟩,⟨⟨Z1096,Z6345,Z1096,Z1096⟩,⟨(R u110 Z1959 110),Z7212,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z3108,(R (R Z7625 u54 54) u118 118),Z3108,Z3108⟩,Z4164⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4528,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1351,(R (R Z6966 u54 54) u118 118),Z1351,Z1351⟩,⟨Z2312,Z7415,Z2312,Z2312⟩,⟨Z3467,(R Z7708 u89 89),Z3467,Z3467⟩⟩,⟨⟨(R (R Z587 u4 4) u11 11),Z4921,(R (R Z587 u4 4) u11 11),(R (R Z587 u4 4) u11 11)⟩,⟨(R u32 Z1520 32),Z7046,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7493,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3684,Z7784,Z3684,Z3684⟩⟩,⟨⟨Z924,Z5440,Z924,Z924⟩,⟨Z1750,Z7137,Z1750,Z1750⟩,⟨(R (R Z2967 u50 50) u57 57),Z7566,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3882⟩,⟨⟨Z1149,Z6541,Z1149,Z1149⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R (R Z7233 u54 54) u85 85) u118 118),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3156,(R Z7643 u85 85),Z3156,Z3156⟩,Z4218⟩⟩,⟨⟨⟨Z330,Z4624,Z330,Z330⟩,⟨(R u75 Z1394 75),(R Z6985 u89 89),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 (R u110 Z2375 110) 112),(R Z7434 u89 89),(R u112 (R u110 Z2375 110) 112),(R u112 (R u110 Z2375 110) 112)⟩,⟨Z3524,(R (R (R Z7726 u54 54) u89 89) u118 118),Z3524,Z3524⟩⟩,⟨⟨Z647,Z5067,Z647,Z647⟩,⟨(R u96 Z1559 96),Z7080,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u49 Z2693 49),(R Z7509 u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3760,Z7804,Z3760,Z3760⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5651,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R (R Z1815 u67 67) u115 115),Z7154,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2998,(R (R (R Z7583 u54 54) u89 89) u118 118),Z2998,Z2998⟩,Z4024⟩,⟨⟨Z1191,(R Z6889 u85 85),Z1191,Z1191⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7250,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3248,(R Z7659 u85 85),Z3248,Z3248⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4396,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1232 96),Z6911,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2172,Z7276,Z2172,Z2172⟩,⟨Z3339,(R (R (R Z7680 u54 54) u85 85) u118 118),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z385 68),Z4706,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u96 Z1446 96),Z7007,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2411 48),Z7455,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3614,Z7750,Z3614,Z3614⟩⟩,⟨⟨(R u110 Z706 110),Z5214,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u96 Z1605 96),(R (R Z7107 u85 85) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2823,Z7531,Z2823,Z2823⟩,⟨Z3831,Z7829,Z3831,Z3831⟩⟩,⟨⟨Z1030,Z6067,Z1030,Z1030⟩,⟨Z1912,(R (R Z7197 u54 54) u118 118),Z1912,Z1912⟩,⟨Z3075,Z7609,Z3075,Z3075⟩,Z4122⟩⟩,⟨⟨⟨Z267,Z4462,Z267,Z267⟩,⟨Z1310,Z6949,Z1310,Z1310⟩,⟨(R u48 Z2243 48),Z7403,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3437,(R Z7696 u89 89),Z3437,Z3437⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4776,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1485,(R (R Z7027 u54 54) u118 118),Z1485,Z1485⟩,⟨(R u113 Z2550 113),(R (R Z7479 u54 54) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3656,(R (R Z7771 u54 54) u118 118),Z3656,Z3656⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5399,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7124 u89 89),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u113 Z2921 113),Z7549,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3870⟩,⟨⟨Z1103,Z6365,Z1103,Z1103⟩,⟨Z1989,Z7217,Z1989,Z1989⟩,⟨Z3121,Z7629,Z3121,Z3121⟩,Z4178⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4538,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1355 u89 89),(R Z6973 u85 85),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2319 u46 46),Z7420,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3493,(R Z7712 u89 89),Z3493,Z3493⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z4926,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u32 Z1531 32),Z7052,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2669,Z7497,Z2669,Z2669⟩,⟨Z3701,(R (R Z7789 u54 54) u118 118),Z3701,Z3701⟩⟩,⟨⟨(R Z933 u66 66),Z5459,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R Z1761 u66 66),Z7141,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2973,(R Z7570 u85 85),Z2973,Z2973⟩,Z3886⟩,⟨⟨Z1160,(R (R Z6583 u54 54) u118 118),Z1160,Z1160⟩,⟨(R u48 Z2035 48),(R Z7237 u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3182 u46 46) u54 54),(R (R (R Z7647 u54 54) u85 85) u118 118),(R (R Z3182 u46 46) u54 54),(R (R Z3182 u46 46) u54 54)⟩,Z4228⟩⟩,⟨⟨⟨Z340,Z4648,Z340,Z340⟩,⟨Z1404,(R Z6989 u89 89),Z1404,Z1404⟩,⟨(R u112 (R u110 Z2385 110) 112),(R Z7438 u89 89),(R u112 (R u110 Z2385 110) 112),(R u112 (R u110 Z2385 110) 112)⟩,⟨Z3536,Z7733,Z3536,Z3536⟩⟩,⟨⟨Z660,Z5073,Z660,Z660⟩,⟨Z1572,(R Z7084 u89 89),Z1572,Z1572⟩,⟨(R u49 Z2700 49),(R Z7513 u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3764,(R (R Z7809 u54 54) u118 118),Z3764,Z3764⟩⟩,⟨⟨Z993,Z5745,Z993,Z993⟩,⟨(R Z1843 u4 4),(R (R Z7158 u54 54) u118 118),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7587 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4050⟩,⟨⟨(R Z1195 u85 85),Z6893,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2134 u73 73),Z7258,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R Z3259 u128 128),(R Z7663 u85 85),(R Z3259 u128 128),(R Z3259 u128 128)⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z4422,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u96 Z1241 96),Z6916,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2182,(R (R Z7283 u54 54) u118 118),Z2182,Z2182⟩,⟨Z3378,(R Z7684 u85 85),Z3378,Z3378⟩⟩,⟨⟨Z471,Z4734,Z471,Z471⟩,⟨(R u96 Z1456 96),(R (R Z7011 u54 54) u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 (R Z2471 u46 46) 48),Z7459,(R u48 (R Z2471 u46 46) 48),(R u48 (R Z2471 u46 46) 48)⟩,⟨Z3618,Z7758,Z3618,Z3618⟩⟩,⟨⟨(R u110 Z716 110),Z5225,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u32 Z1627 32),(R Z7111 u85 85),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2836 u115 115),Z7535,(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3849,(R (R Z7834 u54 54) u118 118),Z3849,Z3849⟩⟩,⟨⟨Z1037,Z6199,Z1037,Z1037⟩,⟨Z1922,(R Z7203 u85 85),Z1922,Z1922⟩,⟨Z3087,Z7614,Z3087,Z3087⟩,Z4134⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4488,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1317,(R (R Z6954 u54 54) u118 118),Z1317,Z1317⟩,⟨(R u48 Z2254 48),Z7407,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3451,(R (R (R Z7700 u54 54) u89 89) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u75 Z548 75),Z4782,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1502,Z7031,Z1502,Z1502⟩,⟨(R u113 Z2557 113),Z7485,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3663,Z7775,Z3663,Z3663⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5432,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7128,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2933 113),Z7556,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3874⟩,⟨⟨Z1133,(R Z6405 u89 89),Z1133,Z1133⟩,⟨Z2001,Z7223,Z2001,Z2001⟩,⟨Z3135,(R (R Z7635 u85 85) u89 89),Z3135,Z3135⟩,Z4196⟩⟩,⟨⟨⟨Z309,Z4550,Z309,Z309⟩,⟨Z1360,(R (R (R Z6977 u54 54) u85 85) u118 118),Z1360,Z1360⟩,⟨(R u110 Z2329 110),(R Z7424 u85 85),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3506,(R Z7716 u89 89),Z3506,Z3506⟩⟩,⟨⟨Z621,Z4959,Z621,Z621⟩,⟨(R u32 Z1535 32),(R Z7071 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2674,(R (R Z7501 u85 85) u89 89),Z2674,Z2674⟩,⟨Z3710,Z7795,Z3710,Z3710⟩⟩,⟨⟨(R u3 Z942 3),Z5537,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1770,Z7146,Z1770,Z1770⟩,⟨Z2988,(R Z7574 u85 85),Z2988,Z2988⟩,Z3982⟩,⟨⟨Z1164,Z6615,Z1164,Z1164⟩,⟨(R u48 Z2045 48),(R Z7241 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u110 Z3194 110),(R Z7651 u85 85),(R u110 Z3194 110),(R u110 Z3194 110)⟩,Z4254⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4660,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1413,Z6993,Z1413,Z1413⟩,⟨(R u112 (R u110 Z2389 110) 112),(R Z7442 u89 89),(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,⟨Z3553,Z7737,Z3553,Z3553⟩⟩,⟨⟨(R Z669 u73 73),Z5094,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1576 32),(R (R Z7090 u54 54) u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7518 u89 89),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3771,Z7813,Z3771,Z3771⟩⟩,⟨⟨Z1016,Z5771,Z1016,Z1016⟩,⟨(R u68 Z1854 68),(R (R Z7165 u54 54) u118 118),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z3026,(R (R Z7592 u54 54) u118 118),Z3026,Z3026⟩,Z4062⟩,⟨⟨(R Z1200 u85 85),Z6897,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2139,Z7262,Z2139,Z2139⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7667 u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4344⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4358,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u32 Z1210 32),Z6903,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2159 u46 46),Z7268,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3322,(R Z7672 u85 85),Z3322,Z3322⟩⟩,⟨⟨Z353,Z4676,Z353,Z353⟩,⟨(R u32 Z1426 32),Z6999,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2404 48),(R (R Z7448 u54 54) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3561,Z7742,Z3561,Z3561⟩⟩,⟨⟨(R Z694 u46 46),Z5143,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u32 Z1582 32),(R Z7096 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2797,Z7524,Z2797,Z2797⟩,⟨Z3820,(R (R Z7818 u54 54) u118 118),Z3820,Z3820⟩⟩,⟨⟨Z1022,Z5847,Z1022,Z1022⟩,⟨Z1874,Z7171,Z1874,Z1874⟩,⟨Z3044,Z7597,Z3044,Z3044⟩,Z4078⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4442,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1255,Z6939,Z1255,Z1255⟩,⟨(R Z2212 u11 11),Z7289,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3412,(R Z7689 u89 89),Z3412,Z3412⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4768,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1471,Z7016,Z1471,Z1471⟩,⟨(R u113 Z2510 113),(R (R Z7469 u54 54) u118 118),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3635,Z7763,Z3635,Z3635⟩⟩,⟨⟨Z748,Z5258,Z748,Z748⟩,⟨(R u32 Z1642 32),(R Z7116 u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2864 u54 54),(R (R Z7541 u54 54) u118 118),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3859,(R (R Z7845 u54 54) u118 118),Z3859,Z3859⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z6313,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1937,Z7208,Z1937,Z1937⟩,⟨(R (R Z3103 u108 108) u128 128),Z7622,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩,Z4154⟩⟩,⟨⟨⟨Z287,Z4518,Z287,Z287⟩,⟨Z1348,Z6962,Z1348,Z1348⟩,⟨Z2306,(R Z7412 u89 89),Z2306,Z2306⟩,⟨Z3458,(R Z7705 u89 89),Z3458,Z3458⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4906,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7042 u89 89),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2646,(R Z7490 u89 89),Z2646,Z2646⟩,⟨Z3677,Z7780,Z3677,Z3677⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5437,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7134,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2959,Z7561,Z2959,Z2959⟩,Z3879⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R (R Z6473 u54 54) u85 85) u118 118),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2022,(R Z7230 u85 85),Z2022,Z2022⟩,⟨Z3153,(R (R Z7640 u85 85) u89 89),Z3153,Z3153⟩,Z4212⟩⟩,⟨⟨⟨(R Z324 u5 5),Z4610,(R Z324 u5 5),(R Z324 u5 5)⟩,⟨Z1375,(R Z6982 u89 89),Z1375,Z1375⟩,⟨Z2340,(R Z7431 u85 85),Z2340,Z2340⟩,⟨Z3519,(R Z7722 u89 89),Z3519,Z3519⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5060,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1556 96),(R (R Z7077 u54 54) u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2679 u115 115),(R Z7506 u85 85),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3756,Z7801,Z3756,Z3756⟩⟩,⟨⟨(R Z984 u115 115),Z5630,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1796,Z7151,Z1796,Z1796⟩,⟨Z2995,(R Z7580 u89 89),Z2995,Z2995⟩,Z4008⟩,⟨⟨Z1180,Z6886,Z1180,Z1180⟩,⟨Z2084,(R Z7247 u89 89),Z2084,Z2084⟩,⟨Z3234,(R Z7656 u85 85),Z3234,Z3234⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R (R (R u3 Z113 3) u4 4) u11 11),Z4378,(R (R (R u3 Z113 3) u4 4) u11 11),(R (R (R u3 Z113 3) u4 4) u11 11)⟩,⟨(R u32 Z1219 32),Z6908,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u110 Z2169 110),(R (R Z7273 u54 54) u118 118),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3333,(R Z7677 u85 85),Z3333,Z3333⟩⟩,⟨⟨(R Z379 u4 4),Z4698,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1440 96),(R (R Z7004 u54 54) u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2408 48),Z7452,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3578,Z7746,Z3578,Z3578⟩⟩,⟨⟨Z703,Z5211,Z703,Z703⟩,⟨(R u96 Z1602 96),Z7103,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2816,Z7528,Z2816,Z2816⟩,⟨Z3828,(R (R Z7824 u54 54) u118 118),Z3828,Z3828⟩⟩,⟨⟨(R u68 Z1027 68),Z6041,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7191 u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z3051 u115 115),Z7606,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4102⟩⟩,⟨⟨⟨Z247,Z4452,Z247,Z247⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6945,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u75 Z2231 75),(R Z7400 u89 89),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3432,(R Z7693 u89 89),Z3432,Z3432⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4773,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1481,Z7021,Z1481,Z1481⟩,⟨(R u113 Z2518 113),(R (R Z7474 u54 54) u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3644,Z7768,Z3644,Z3644⟩⟩,⟨⟨Z764,Z5306,Z764,Z764⟩,⟨(R u96 Z1648 96),(R Z7120 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R (R Z2890 u104 104) u118 118) u128 128),Z7545,(R (R (R Z2890 u104 104) u118 118) u128 128),(R (R (R Z2890 u104 104) u118 118) u128 128)⟩,Z3866⟩,⟨⟨Z1098,Z6347,Z1098,Z1098⟩,⟨(R u110 Z1968 110),Z7214,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z3109,(R (R Z7626 u54 54) u118 118),Z3109,Z3109⟩,Z4166⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4530,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1352,Z6967,Z1352,Z1352⟩,⟨Z2313,Z7416,Z2313,Z2313⟩,⟨Z3488,(R Z7709 u89 89),Z3488,Z3488⟩⟩,⟨⟨(R Z588 u11 11),Z4922,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1521 32),(R (R Z7048 u54 54) u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7494,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3688,Z7786,Z3688,Z3688⟩⟩,⟨⟨Z927,Z5441,Z927,Z927⟩,⟨Z1752,Z7138,Z1752,Z1752⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7567 u85 85) u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3883⟩,⟨⟨Z1151,Z6557,Z1151,Z1151⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z7234 u85 85),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3157,(R Z7644 u85 85),Z3157,Z3157⟩,Z4220⟩⟩,⟨⟨⟨Z334,Z4628,Z334,Z334⟩,⟨Z1395,(R Z6986 u89 89),Z1395,Z1395⟩,⟨(R u112 (R u110 Z2376 110) 112),(R Z7435 u89 89),(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,⟨Z3525,(R Z7729 u89 89),Z3525,Z3525⟩⟩,⟨⟨Z652,Z5069,Z652,Z652⟩,⟨(R u96 Z1560 96),Z7081,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u49 Z2694 49),(R Z7510 u85 85),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3761,Z7806,Z3761,Z3761⟩⟩,⟨⟨Z989,Z5658,Z989,Z989⟩,⟨(R (R Z1817 u67 67) u115 115),Z7155,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2999,(R Z7584 u89 89),Z2999,Z2999⟩,Z4030⟩,⟨⟨Z1192,(R Z6890 u89 89),Z1192,Z1192⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7251,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3252,(R Z7660 u85 85),Z3252,Z3252⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4402,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u96 Z1235 96),(R (R Z6912 u54 54) u118 118),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u110 Z2179 110),Z7277,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨Z3340,(R (R (R Z7681 u54 54) u85 85) u118 118),Z3340,Z3340⟩⟩,⟨⟨(R u68 Z391 68),Z4714,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1450 96),Z7008,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2460 48),(R (R Z7456 u54 54) u118 118),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3615,Z7753,Z3615,Z3615⟩⟩,⟨⟨(R u110 Z707 110),Z5215,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u96 Z1606 96),(R Z7108 u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2833,Z7532,Z2833,Z2833⟩,⟨Z3842,Z7830,Z3842,Z3842⟩⟩,⟨⟨(R u68 Z1031 68),(R (R Z6083 u54 54) u118 118),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1918,Z7199,Z1918,Z1918⟩,⟨Z3077,Z7610,Z3077,Z3077⟩,Z4124⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4466,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1312,Z6950,Z1312,Z1312⟩,⟨(R u48 Z2247 48),Z7404,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3445,(R Z7697 u89 89),Z3445,Z3445⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4777,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1486,(R (R Z7028 u54 54) u118 118),Z1486,Z1486⟩,⟨(R u113 Z2551 113),(R (R Z7480 u54 54) u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3658,Z7772,Z3658,Z3658⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5400,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7125 u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2924 113),Z7550,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3871⟩,⟨⟨Z1107,Z6367,Z1107,Z1107⟩,⟨Z1990,Z7219,Z1990,Z1990⟩,⟨(R Z3130 u57 57),Z7632,(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4182⟩⟩,⟨⟨⟨Z300,Z4540,Z300,Z300⟩,⟨(R Z1356 u89 89),(R Z6974 u85 85),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u110 Z2326 110),Z7421,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3495,(R (R (R Z7713 u54 54) u89 89) u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z4933,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u32 Z1532 32),Z7068,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2671,Z7498,Z2671,Z2671⟩,⟨Z3703,(R (R Z7790 u54 54) u118 118),Z3703,Z3703⟩⟩,⟨⟨(R Z934 u66 66),Z5491,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R Z1762 u66 66),Z7143,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2978,(R Z7571 u85 85),Z2978,Z2978⟩,Z3974⟩,⟨⟨Z1161,Z6595,Z1161,Z1161⟩,⟨(R u48 Z2038 48),(R Z7238 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3184 u46 46) u54 54),(R Z7648 u85 85),(R (R Z3184 u46 46) u54 54),(R (R Z3184 u46 46) u54 54)⟩,Z4234⟩⟩,⟨⟨⟨Z341,Z4652,Z341,Z341⟩,⟨(R u75 Z1405 75),(R Z6990 u89 89),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u112 (R u110 Z2386 110) 112),(R (R (R Z7439 u54 54) u89 89) u118 118),(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,⟨Z3540,Z7734,Z3540,Z3540⟩⟩,⟨⟨(R Z665 u73 73),Z5089,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1573 32),Z7086,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2718 113),(R Z7514 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3765,(R (R Z7810 u54 54) u118 118),Z3765,Z3765⟩⟩,⟨⟨(R Z1010 u4 4),Z5746,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R Z1844 u4 4),Z7159,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7589,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4052⟩,⟨⟨(R Z1196 u85 85),Z6894,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2135 u73 73),Z7259,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7664 u85 85),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4426,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u96 Z1242 96),Z6932,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2186 u108 108),(R (R Z7284 u54 54) u118 118),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3380,(R Z7685 u85 85),Z3380,Z3380⟩⟩,⟨⟨Z472,Z4736,Z472,Z472⟩,⟨(R u96 Z1457 96),Z7012,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7460,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3619,(R (R Z7759 u54 54) u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u110 Z717 110),Z5226,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u32 Z1630 32),(R Z7112 u85 85),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2839 u115 115),Z7536,(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3852,(R (R Z7836 u54 54) u118 118),Z3852,Z3852⟩⟩,⟨⟨Z1044,Z6205,Z1044,Z1044⟩,⟨Z1923,(R Z7204 u89 89),Z1923,Z1923⟩,⟨Z3093,Z7615,Z3093,Z3093⟩,Z4138⟩⟩,⟨⟨⟨Z275,Z4492,Z275,Z275⟩,⟨Z1327,Z6956,Z1327,Z1327⟩,⟨(R u48 Z2255 48),Z7408,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3452,(R Z7701 u89 89),Z3452,Z3452⟩⟩,⟨⟨(R u75 Z557 75),Z4800,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1508,Z7033,Z1508,Z1508⟩,⟨(R u113 Z2558 113),Z7486,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3665,Z7776,Z3665,Z3665⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5433,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,Z7129,Z1712,Z1712⟩,⟨(R u113 Z2936 113),(R (R Z7557 u54 54) u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3875⟩,⟨⟨Z1138,(R Z6407 u89 89),Z1138,Z1138⟩,⟨Z2002,Z7224,Z2002,Z2002⟩,⟨Z3143,(R (R Z7636 u85 85) u89 89),Z3143,Z3143⟩,Z4198⟩⟩,⟨⟨⟨Z310,Z4570,Z310,Z310⟩,⟨Z1362,(R Z6978 u85 85),Z1362,Z1362⟩,⟨(R u110 Z2330 110),(R Z7425 u85 85),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3510,(R Z7717 u89 89),Z3510,Z3510⟩⟩,⟨⟨Z622,Z5007,Z622,Z622⟩,⟨(R u96 Z1546 96),Z7072,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2675 u115 115),(R Z7502 u85 85),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3716,Z7796,Z3716,Z3716⟩⟩,⟨⟨(R u3 Z944 3),Z5603,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u3 Z1772 3),(R (R Z7147 u54 54) u118 118),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2989,(R Z7576 u85 85),Z2989,Z2989⟩,Z3984⟩,⟨⟨Z1167,(R (R Z6633 u54 54) u118 118),Z1167,Z1167⟩,⟨(R u48 Z2047 48),(R Z7242 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u110 Z3203 110),(R Z7652 u85 85),(R u110 Z3203 110),(R u110 Z3203 110)⟩,Z4262⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4664,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1418 32),Z6994,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 (R u110 Z2390 110) 112),(R Z7443 u89 89),(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,⟨Z3555,Z7738,Z3555,Z3555⟩⟩,⟨⟨(R Z670 u73 73),Z5100,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1577 32),Z7091,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2787,(R Z7520 u89 89),Z2787,Z2787⟩,⟨Z3773,Z7814,Z3773,Z3773⟩⟩,⟨⟨Z1017,Z5799,Z1017,Z1017⟩,⟨(R u68 Z1860 68),(R (R Z7166 u54 54) u118 118),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z3028,Z7593,Z3028,Z3028⟩,Z4064⟩,⟨⟨Z1201,Z6898,Z1201,Z1201⟩,⟨Z2144,Z7263,Z2144,Z2144⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7668 u54 54) u85 85) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4346⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4362,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1212 32),Z6904,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2162 u46 46),Z7269,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3326,(R (R (R Z7673 u54 54) u85 85) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R Z374 u4 4),Z4686,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u32 Z1430 32),Z7001,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2405 48),Z7449,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3566,(R (R Z7743 u54 54) u118 118),Z3566,Z3566⟩⟩,⟨⟨(R Z695 u46 46),Z5147,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u96 Z1599 96),Z7099,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2807,Z7525,Z2807,Z2807⟩,⟨Z3821,Z7819,Z3821,Z3821⟩⟩,⟨⟨(R u68 Z1023 68),Z5865,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1879,Z7172,Z1879,Z1879⟩,⟨(R Z3046 u115 115),(R (R Z7600 u54 54) u118 118),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4444,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R Z6941 u54 54) u118 118),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R Z2214 u11 11),Z7291,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3417,(R Z7690 u89 89),Z3417,Z3417⟩⟩,⟨⟨Z497,Z4769,Z497,Z497⟩,⟨Z1477,(R (R Z7017 u54 54) u118 118),Z1477,Z1477⟩,⟨(R u113 Z2515 113),Z7470,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3637,Z7764,Z3637,Z3637⟩⟩,⟨⟨(R Z749 u11 11),Z5259,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1643 96),(R Z7117 u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2865,Z7542,Z2865,Z2865⟩,⟨Z3860,(R (R Z7846 u54 54) u118 118),Z3860,Z3860⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z6315,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z7210 u54 54) u118 118),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z7623 u54 54) u118 118),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩,Z4158⟩⟩,⟨⟨⟨Z288,Z4522,Z288,Z288⟩,⟨Z1349,Z6964,Z1349,Z1349⟩,⟨Z2307,Z7413,Z2307,Z2307⟩,⟨Z3460,(R Z7706 u89 89),Z3460,Z3460⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4907,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R (R Z1518 u85 85) u89 89),Z7044,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2647,Z7491,Z2647,Z2647⟩,⟨Z3680,Z7781,Z3680,Z3680⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5438,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7135,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2962,Z7563,Z2962,Z2962⟩,Z3880⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R Z6497 u89 89),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z7231 u85 85),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3154,(R (R Z7641 u85 85) u89 89),Z3154,Z3154⟩,Z4214⟩⟩,⟨⟨⟨Z328,Z4614,Z328,Z328⟩,⟨Z1378,(R Z6983 u89 89),Z1378,Z1378⟩,⟨Z2341,(R Z7432 u85 85),Z2341,Z2341⟩,⟨Z3521,(R (R (R Z7723 u54 54) u89 89) u118 118),Z3521,Z3521⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5063,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),Z7078,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2681,(R (R (R Z7507 u54 54) u85 85) u118 118),Z2681,Z2681⟩,⟨Z3758,Z7802,Z3758,Z3758⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5635,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1812 u115 115),Z7152,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2996,(R Z7581 u89 89),Z2996,Z2996⟩,Z4014⟩,⟨⟨Z1181,Z6887,Z1181,Z1181⟩,⟨(R (R Z2105 u9 9) u33 33),Z7248,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3235,(R Z7657 u85 85),Z3235,Z3235⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z4386,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u32 Z1221 32),Z6909,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2170,Z7274,Z2170,Z2170⟩,⟨Z3335,(R (R (R Z7678 u54 54) u85 85) u118 118),Z3335,Z3335⟩⟩,⟨⟨(R u68 Z380 68),Z4700,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1444 96),Z7005,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2409 48),Z7453,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3589,Z7747,Z3589,Z3589⟩⟩,⟨⟨(R u110 Z704 110),Z5212,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u96 Z1603 96),Z7104,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2821,Z7529,Z2821,Z2821⟩,⟨Z3829,(R (R Z7825 u54 54) u118 118),Z3829,Z3829⟩⟩,⟨⟨Z1028,Z6061,Z1028,Z1028⟩,⟨(R (R Z1897 u5 5) u33 33),Z7193,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z3052,(R (R Z7607 u54 54) u118 118),Z3052,Z3052⟩,Z4104⟩⟩,⟨⟨⟨Z261,Z4454,Z261,Z261⟩,⟨Z1307,(R Z6947 u85 85),Z1307,Z1307⟩,⟨(R u75 Z2235 75),Z7401,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3433,(R Z7694 u89 89),Z3433,Z3433⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4774,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1483,(R (R Z7022 u54 54) u118 118),Z1483,Z1483⟩,⟨(R u113 Z2519 113),Z7475,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3649,Z7769,Z3649,Z3649⟩⟩,⟨⟨(R u75 Z767 75),Z5314,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1649 96),(R Z7121 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2891 u104 104) u128 128),(R (R Z7547 u54 54) u118 118),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩,Z3868⟩,⟨⟨Z1100,(R Z6357 u89 89),Z1100,Z1100⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z7215 u85 85),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z3114,Z7627,Z3114,Z3114⟩,Z4170⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4534,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1353,(R (R Z6971 u85 85) u89 89),Z1353,Z1353⟩,⟨Z2314,(R (R Z7418 u54 54) u118 118),Z2314,Z2314⟩,⟨Z3489,(R Z7710 u89 89),Z3489,Z3489⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4923,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u32 Z1522 32),Z7049,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7495,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3697,(R (R Z7787 u54 54) u118 118),Z3697,Z3697⟩⟩,⟨⟨(R Z930 u66 66),Z5442,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1755,Z7139,Z1755,Z1755⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7568 u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3884⟩,⟨⟨Z1152,Z6569,Z1152,Z1152⟩,⟨(R Z2029 u111 111),(R Z7235 u85 85),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3158,(R Z7645 u85 85),Z3158,Z3158⟩,Z4224⟩⟩,⟨⟨⟨Z335,Z4632,Z335,Z335⟩,⟨(R u75 Z1396 75),(R (R (R Z6987 u54 54) u89 89) u118 118),(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 (R u110 Z2377 110) 112),(R Z7436 u89 89),(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,⟨Z3531,(R Z7731 u89 89),Z3531,Z3531⟩⟩,⟨⟨Z653,Z5070,Z653,Z653⟩,⟨(R u96 Z1561 96),Z7082,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u49 Z2698 49),(R Z7511 u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3762,Z7807,Z3762,Z3762⟩⟩,⟨⟨Z990,Z5742,Z990,Z990⟩,⟨Z1818,Z7156,Z1818,Z1818⟩,⟨Z3009,(R Z7585 u89 89),Z3009,Z3009⟩,Z4032⟩,⟨⟨Z1193,Z6891,Z1193,Z1193⟩,⟨(R Z2131 u73 73),(R (R Z7252 u54 54) u118 118),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3255,(R Z7661 u85 85),Z3255,Z3255⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z4404,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u96 Z1236 96),Z6913,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u110 Z2180 110),(R (R Z7278 u54 54) u118 118),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3372,(R Z7682 u85 85),Z3372,Z3372⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4730,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1451 96),Z7009,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2467 48),Z7457,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3616,(R (R Z7754 u54 54) u118 118),Z3616,Z3616⟩⟩,⟨⟨Z714,Z5216,Z714,Z714⟩,⟨(R u96 Z1607 96),(R Z7109 u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2834 u115 115),Z7533,(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3847,Z7831,Z3847,Z3847⟩⟩,⟨⟨(R u68 Z1034 68),Z6193,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1919,Z7201,Z1919,Z1919⟩,⟨Z3078,Z7611,Z3078,Z3078⟩,Z4126⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4478,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1315,Z6952,Z1315,Z1315⟩,⟨(R u48 Z2249 48),Z7405,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3446,(R Z7698 u89 89),Z3446,Z3446⟩⟩,⟨⟨(R u75 Z544 75),Z4778,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1489,(R (R Z7029 u54 54) u118 118),Z1489,Z1489⟩,⟨(R u113 Z2552 113),(R (R Z7481 u54 54) u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3660,Z7773,Z3660,Z3660⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5418,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7126 u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2927 113),Z7551,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3872⟩,⟨⟨(R Z1119 u54 54),(R (R Z6381 u54 54) u118 118),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1993,Z7220,Z1993,Z1993⟩,⟨(R Z3131 u57 57),(R (R Z7633 u85 85) u89 89),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4186⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4542,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R Z1357 u89 89),(R Z6975 u85 85),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u110 Z2327 110),Z7422,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3496,(R Z7714 u89 89),Z3496,Z3496⟩⟩,⟨⟨(R u68 Z605 68),Z4936,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u32 Z1533 32),Z7069,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2672,Z7499,Z2672,Z2672⟩,⟨Z3704,Z7791,Z3704,Z3704⟩⟩,⟨⟨Z936,Z5492,Z936,Z936⟩,⟨(R Z1763 u66 66),Z7144,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2985,(R Z7572 u85 85),Z2985,Z2985⟩,Z3976⟩,⟨⟨Z1162,Z6601,Z1162,Z1162⟩,⟨(R u48 Z2041 48),(R Z7239 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u110 Z3190 110),(R Z7649 u85 85),(R u110 Z3190 110),(R u110 Z3190 110)⟩,Z4236⟩⟩,⟨⟨⟨Z342,Z4654,Z342,Z342⟩,⟨(R u75 Z1406 75),(R Z6991 u89 89),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 (R u110 Z2387 110) 112),(R Z7440 u89 89),(R u112 (R u110 Z2387 110) 112),(R u112 (R u110 Z2387 110) 112)⟩,⟨Z3542,Z7735,Z3542,Z3542⟩⟩,⟨⟨(R Z666 u73 73),Z5090,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1574 32),Z7087,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2719 113),(R Z7515 u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3767,(R (R Z7811 u54 54) u118 118),Z3767,Z3767⟩⟩,⟨⟨(R Z1014 u4 4),Z5751,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1847,(R (R Z7163 u54 54) u118 118),Z1847,Z1847⟩,⟨(R (R Z3023 u51 51) u57 57),Z7590,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4054⟩,⟨⟨(R Z1197 u85 85),Z6895,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2136,(R (R Z7260 u54 54) u118 118),Z2136,Z2136⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7665 u85 85),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z4430,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1244 96),(R Z6934 u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2189,(R (R Z7286 u54 54) u118 118),Z2189,Z2189⟩,⟨Z3384,(R Z7686 u85 85),Z3384,Z3384⟩⟩,⟨⟨Z475,Z4737,Z475,Z475⟩,⟨(R u96 Z1458 96),Z7013,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u113 Z2507 113),Z7461,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3620,(R (R Z7760 u54 54) u118 118),Z3620,Z3620⟩⟩,⟨⟨(R Z718 u80 80),Z5228,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u32 Z1634 32),(R (R (R Z7113 u54 54) u85 85) u118 118),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2840,Z7537,Z2840,Z2840⟩,⟨Z3854,Z7841,Z3854,Z3854⟩⟩,⟨⟨Z1051,Z6221,Z1051,Z1051⟩,⟨Z1924,Z7205,Z1924,Z1924⟩,⟨(R (R Z3099 u108 108) u128 128),Z7617,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩,Z4142⟩⟩,⟨⟨⟨Z276,Z4494,Z276,Z276⟩,⟨Z1330,(R Z6959 u85 85),Z1330,Z1330⟩,⟨(R u48 Z2259 48),Z7409,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3454,(R Z7702 u89 89),Z3454,Z3454⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4819,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R (R Z1513 u85 85) u89 89),Z7035,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R Z2574 u118 118),Z7487,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3666,(R (R Z7777 u54 54) u118 118),Z3666,Z3666⟩⟩,⟨⟨Z883,Z5434,Z883,Z883⟩,⟨Z1723,Z7130,Z1723,Z1723⟩,⟨(R Z2942 u89 89),(R (R Z7558 u54 54) u118 118),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3876⟩,⟨⟨(R Z1142 u85 85),Z6417,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2015,(R (R Z7227 u85 85) u89 89),Z2015,Z2015⟩,⟨Z3144,(R (R Z7637 u85 85) u89 89),Z3144,Z3144⟩,Z4200⟩⟩,⟨⟨⟨(R u3 Z317 3),Z4594,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨Z1364,(R Z6979 u85 85),Z1364,Z1364⟩,⟨(R u110 Z2331 110),(R Z7427 u85 85),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3514,(R (R (R Z7718 u54 54) u89 89) u118 118),Z3514,Z3514⟩⟩,⟨⟨Z628,Z5057,Z628,Z628⟩,⟨(R u96 Z1547 96),Z7073,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2676 u115 115),(R Z7503 u85 85),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3724,Z7797,Z3724,Z3724⟩⟩,⟨⟨(R u3 Z953 3),Z5605,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u3 Z1774 3),Z7148,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z2990,(R Z7577 u85 85),Z2990,Z2990⟩,Z3990⟩,⟨⟨Z1172,Z6641,Z1172,Z1172⟩,⟨(R u48 Z2048 48),(R (R (R Z7243 u54 54) u89 89) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z7653 u85 85),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩,Z4270⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4666,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1419 32),Z6995,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u110 Z2399 110),Z7444,(R u110 Z2399 110),(R u110 Z2399 110)⟩,⟨Z3557,Z7739,Z3557,Z3557⟩⟩,⟨⟨Z671,Z5108,Z671,Z671⟩,⟨(R u32 Z1579 32),Z7093,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2789,(R Z7521 u89 89),Z2789,Z2789⟩,⟨Z3774,Z7815,Z3774,Z3774⟩⟩,⟨⟨(R u68 Z1018 68),Z5820,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R (R Z1865 u104 104) u108 108),Z7167,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z3031,Z7594,Z3031,Z3031⟩,Z4066⟩,⟨⟨(R u32 Z1203 32),Z6899,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2145,Z7264,Z2145,Z2145⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7669 u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4350⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33583 ok33583)
