import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s34836 : Store4 := (node (node (node (node (node (node (lf 2113602) (lf 3539285) (lf 3355656212) (lf 2113602)) (node (lf 65424633258007) (lf 6862900449926877265948) (lf 1107994367903711282) (lf 65424633258007)) (node (lf 64327135158293) (lf 88519812956168) (lf 64327135158293) (lf 64327135158293)) (node (lf 1675407238955171892) (lf 882780298318823432) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 100615985504407) (lf 3441021) (lf 891795194289274902) (lf 100615985504407)) (node (lf 8389107741) (lf 7527046288075924013086) (lf 9076897093423981297774) (lf 8389107741)) (node (lf 8120901705) (lf 141302814277646) (lf 8120901705) (lf 8120901705)) (node (lf 69827243630683) (lf 9002956938666584981512) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1319065) (lf 783720897659125804) (lf 1098969576328445978) (lf 1319065)) (node (lf 125908377247941) (lf 8043618180232095678508) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587355) (lf 107762944606234) (lf 17114587355) (lf 17114587355)) (node (lf 3318163) (lf 891803990382395404) (lf 3318163) (lf 3318163))) (node (node (lf 3020201997) (lf 6420223621556246741008) (lf 9076689887159191650340) (lf 3020201997)) (node (lf 1810637) (lf 9298113875234985246772) (lf 1810637) (lf 1810637)) (node (lf 1117020815994978472) (lf 1107993268392067105) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3162411) (lf 108856348983310) (lf 3162411) (lf 3162411)))) (node (node (node (lf 109962438246537) (lf 3539297) (lf 91262820859924) (lf 109962438246537)) (node (lf 3825655833) (lf 6641602571436743295004) (lf 7748524331441874059332) (lf 3825655833)) (node (lf 990910679573217476) (lf 1071945231127920648) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9150688575524852891828) (lf 1125974681820758024) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 972878685320454294) (lf 810727102260609040) (lf 7748380190965030502422) (lf 972878685320454294)) (node (lf 4228243487) (lf 7896044219945569435678) (lf 4228243487) (lf 4228243487)) (node (lf 67626206978075) (lf 17247387668) (lf 67626206978075) (lf 67626206978075)) (node (lf 1144052310303523002) (lf 107756703039500) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 161631833489447) (lf 1144009971319988270) (lf 1107993268392067098) (lf 161631833489447)) (node (lf 14362984647) (lf 7896026214343152943150) (lf 14362984647) (lf 14362984647)) (node (lf 106390194915959185433296928) (lf 945846092506480676) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244303) (lf 945863679390810124) (lf 3244303) (lf 3244303))) (node (node (lf 104465417232550) (lf 9371765723749927010320) (lf 9224480012531250675748) (lf 104465417232550)) (node (lf 14966972615) (lf 9371846811632964010042) (lf 14966972615) (lf 14966972615)) (node (lf 131956697825452) (lf 1107994368642302022) (lf 131956697825452) (lf 131956697825452)) (node (lf 3424567) (lf 91262820859918) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1216014783430656015) (lf 3375473) (lf 137447141163028) (lf 1216014783430656015)) (node (lf 16711622809) (lf 9297969746852769595420) (lf 9076870048736472842308) (lf 16711622809)) (node (lf 65426780905495) (lf 91270269943820) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672183) (lf 9224110701968642834440) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 51129237069837) (lf 1080947480969371672) (lf 8781532967083465801750) (lf 51129237069837)) (node (lf 499761) (lf 9372080983420424912926) (lf 499761) (lf 499761)) (node (lf 6241869901) (lf 141303753916436) (lf 6241869901) (lf 6241869901)) (node (lf 69827243663455) (lf 135247849226252) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 57727112224777) (lf 1080976068271767619) (lf 1108016358136594458) (lf 57727112224777)) (node (lf 119310502125765) (lf 9150485876150976970798) (lf 119310502125765) (lf 119310502125765)) (node (lf 876611) (lf 1157555957258895398) (lf 876611) (lf 876611)) (node (lf 3375385) (lf 1126015363751493644) (lf 3375385) (lf 3375385))) (node (node (lf 16174686383) (lf 5829873772398985314328) (lf 7748524314949199642662) (lf 16174686383)) (node (lf 14027448525) (lf 7896161336625625464904) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735727) (lf 1157560358258262098) (lf 140203907735727) (lf 140203907735727)) (node (lf 3342661) (lf 891820483057057806) (lf 3342661) (lf 3342661)))) (node (node (node (lf 936845490254913672) (lf 3342711) (lf 1108000964973576212) (lf 936845490254913672)) (node (lf 12752224443) (lf 8043699236229295472668) (lf 9076897071433748742214) (lf 12752224443)) (node (lf 118211661586583) (lf 141304022384652) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943288) (lf 1125974681821003784) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 52228882882575) (lf 783713201077731358) (lf 747687700647411738) (lf 52228882882575)) (node (lf 2105529) (lf 9150512894450206359592) (lf 2105529) (lf 2105529)) (node (lf 16980353229) (lf 1157552657650221078) (lf 16980353229) (lf 16980353229)) (node (lf 1056893) (lf 130849265893388) (lf 1056893) (lf 1056893))) (node (node (lf 8560118009301034123428) (lf 6420151563962208682000) (lf 1044925280483164196) (lf 8560118009301034123428)) (node (lf 14698537165) (lf 9298140893534214635566) (lf 14698537165) (lf 14698537165)) (node (lf 66528037642281) (lf 137449758998578) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195173) (lf 115454224007182) (lf 3195173) (lf 3195173))) (node (node (lf 29140480991253) (lf 7379481339386699038744) (lf 9076870032243798425638) (lf 29140480991253)) (node (lf 120410953392339) (lf 9150666041026793046100) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175145137) (lf 1126035157578367094) (lf 16175145137) (lf 16175145137)) (node (lf 3539277) (lf 1108000964973576206) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 40134926016521) (lf 3490135) (lf 134148203429908) (lf 40134926016521)) (node (lf 93696104730989123407757334) (lf 7822131141761518780444) (lf 1098993765584617522) (lf 93696104730989123407757334)) (node (lf 64327672045589) (lf 675614719553486856) (lf 64327672045589) (lf 64327672045589)) (node (lf 134706483601589) (lf 1098953083653832712) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117658348617879) (lf 3359103) (lf 6125057705276382412822) (lf 117658348617879)) (node (lf 16980091067) (lf 8043564129339985739806) (lf 16980091067) (lf 16980091067)) (node (lf 14564384969) (lf 141303619682318) (lf 14564384969) (lf 14564384969)) (node (lf 13946306041455445884986) (lf 9003056017858387312648) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1315079681447624741) (lf 1116987273641484332) (lf 108856349179930) (lf 1315079681447624741)) (node (lf 125358554284229) (lf 9298113870836938735660) (lf 125358554284229) (lf 125358554284229)) (node (lf 14967038111) (lf 127554154201114) (lf 14967038111) (lf 14967038111)) (node (lf 3449251) (lf 1098969576328445964) (lf 3449251) (lf 3449251))) (node (node (lf 12684992677) (lf 7822176171160722800656) (lf 9002956954059747770404) (lf 12684992677)) (node (lf 61028331806735) (lf 9371783759039157452854) (lf 61028331806735) (lf 61028331806735)) (node (lf 1007723) (lf 1157562556342026308) (lf 1007723) (lf 1007723)) (node (lf 3309867) (lf 134148203429902) (lf 3309867) (lf 3309867)))) (node (node (node (lf 42333143965709) (lf 3260771) (lf 1044926379994693652) (lf 42333143965709)) (node (lf 3825541145) (lf 9297933718055750565916) (lf 9076689904751377694788) (lf 3825541145)) (node (lf 1098999269854716100) (lf 1107974028146950152) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 69827109511255) (lf 74770146344968) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 50029859676187) (lf 927820693310562320) (lf 9076545764274534137878) (lf 50029859676187)) (node (lf 12819325103) (lf 9297996769550045495326) (lf 12819325103) (lf 12819325103)) (node (lf 12765696389844770185298) (lf 141300532297748) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 14020102025499227619388) (lf 130849265795084) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 100067236446375) (lf 918836583665786938) (lf 1071965570347876378) (lf 100067236446375)) (node (lf 57729259987013) (lf 9371765740242601426990) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105567) (lf 1098968479837356068) (lf 2105567) (lf 2105567)) (node (lf 3408145) (lf 1107993268392067084) (lf 3408145) (lf 3408145))) (node (node (lf 1071961176731410598) (lf 8043618164838932889616) (lf 1044926379994791974) (lf 1071961176731410598)) (node (lf 1071978771065200838) (lf 8043735281518988918842) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 69826572574827) (lf 1157562556476244038) (lf 69826572574827) (lf 69826572574827)) (node (lf 3375425) (lf 1071947978161569806) (lf 3375425) (lf 3375425)))) (node (node (node (lf 44531361898509) (lf 3482023) (lf 1071964470836232212) (lf 44531361898509)) (node (lf 4094124059) (lf 9371765730346996776988) (lf 9224480030123436720196) (lf 4094124059)) (node (lf 103367511432038939215052822) (lf 141300398063628) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135805995245751) (lf 8560036922513145774088) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14765260957) (lf 774704902311346204) (lf 7748524306153106620438) (lf 14765260957)) (node (lf 96718788214909369626001440) (lf 9371729708147047514152) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369941) (lf 738678859641421846) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186097745982) (lf 747680004065902604) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 101716168335525) (lf 1080977167783411779) (lf 747687701452734500) (lf 101716168335525)) (node (lf 128107668906183) (lf 9150512897748741242926) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908965) (lf 1157562554328760358) (lf 1908965) (lf 1908965)) (node (lf 3490073) (lf 1126027458379579404) (lf 3490073) (lf 3490073))) (node (node (lf 11879653521) (lf 7600761203478323494936) (lf 9076689888258703278118) (lf 11879653521)) (node (lf 14027432137) (lf 8855401035659521736776) (lf 14027432137) (lf 14027432137)) (node (lf 139654084812974) (lf 1157560359734657128) (lf 139654084812974) (lf 139654084812974)) (node (lf 3260743) (lf 1098986069003108366) (lf 3260743) (lf 3260743)))) (node (node (node (lf 46732801187861) (lf 3473785) (lf 1108013059601661972) (lf 46732801187861)) (node (lf 16778756283) (lf 8043744272225569259548) (lf 9003056058540317540434) (lf 16778756283)) (node (lf 135804116066455) (lf 10804740110) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554793) (lf 8781532959386884407304) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 104464343359638) (lf 927828389891956766) (lf 945846087204503578) (lf 104464343359638)) (node (lf 9445588753034933305504) (lf 9150548923247225389096) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087639) (lf 1157560354231730198) (lf 6376087639) (lf 6376087639)) (node (lf 2105597) (lf 747687700647411724) (lf 2105597) (lf 2105597))) (node (node (lf 8560118009301034107016) (lf 5829873768000938803216) (lf 1125990074983792676) (lf 8560118009301034107016)) (node (lf 14631420108) (lf 9298276001523035996206) (lf 14631420108) (lf 14631420108)) (node (lf 1621361844068098088) (lf 891820487016497220) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3326245) (lf 137447140917262) (lf 3326245) (lf 3326245))) (node (node (lf 64324987297813) (lf 9371765728147973521432) (lf 9224480013630762303526) (lf 64324987297813)) (node (lf 1089990970954121427) (lf 9372081014206750490710) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16443662547) (lf 74768535617544) (lf 16443662547) (lf 16443662547)) (node (lf 3490127) (lf 1108013059601661966) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1188989886728896521) (lf 3490139) (lf 882795691481792532) (lf 1188989886728896521)) (node (lf 105015642742935) (lf 9150296715071022415900) (lf 1108013059601662002) (lf 105015642742935)) (node (lf 102762974726248130400518164) (lf 882794046778015752) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905641205973) (lf 738665108095533064) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1253401) (lf 3506559) (lf 7748371183765775745046) (lf 1253401)) (node (lf 16980091053) (lf 7822230222052832739358) (lf 16980091053) (lf 16980091053)) (node (lf 16711885013) (lf 88520752545812) (lf 16711885013) (lf 16711885013)) (node (lf 140204713140443) (lf 9076870015751124008968) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 99517413531813) (lf 900815587818102830) (lf 134148203626522) (lf 99517413531813)) (node (lf 12027664488512367419458) (lf 7822230230848925761582) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 778333) (lf 141303619682330) (lf 778333) (lf 778333)) (node (lf 3178761) (lf 108856349179916) (lf 3178761) (lf 3178761))) (node (node (lf 3154436111) (lf 7379481334988652527632) (lf 9003056033251550101540) (lf 3154436111)) (node (lf 12322920488879407095878) (lf 8855392018564662329398) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 16980517069) (lf 1157552660871446598) (lf 16980517069) (lf 16980517069)) (node (lf 3457327) (lf 90163309215758) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1207006484530069517) (lf 3211625) (lf 1125991174495322132) (lf 1207006484530069517)) (node (lf 12416639145) (lf 8855220867485170778140) (lf 9002956971651933814852) (lf 12416639145)) (node (lf 48934106587159) (lf 10804690956) (lf 48934106587159) (lf 48934106587159)) (node (lf 1684415537923154006) (lf 1125974681820807176) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1270064574955225115) (lf 1116971880478695440) (lf 945838390623223830) (lf 1270064574955225115)) (node (lf 12819292319) (lf 8043708244528061857822) (lf 12819292319) (lf 12819292319)) (node (lf 16846135515) (lf 127554154201108) (lf 16846135515) (lf 16846135515)) (node (lf 16980599029) (lf 90162369560588) (lf 16980599029) (lf 16980599029))) (node (node (lf 1384489) (lf 981886979388497978) (lf 1071972167417741338) (lf 1384489)) (node (lf 57730333745221) (lf 7896044228741662457902) (lf 57730333745221) (lf 57730333745221)) (node (lf 2105565) (lf 1157562554194542628) (lf 2105565) (lf 2105565)) (node (lf 3522833) (lf 1071965570347876364) (lf 3522833) (lf 3522833))) (node (node (lf 3288702993) (lf 7822338300747308433424) (lf 1125991174495420454) (lf 3288702993)) (node (lf 7583965263) (lf 9371927876426256826426) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574767) (lf 1157552661676752978) (lf 69826572574767) (lf 69826572574767)) (node (lf 3506497) (lf 107756703334414) (lf 3506497) (lf 3506497)))) (node (node (node (lf 44533509398537) (lf 3277173) (lf 945864778902454292) (lf 44533509398537)) (node (lf 4228341787) (lf 7822257242551085383708) (lf 9076743949046417866822) (lf 4228341787)) (node (lf 119311441748119) (lf 141301337702412) (lf 119311441748119) (lf 119311441748119)) (node (lf 1117028513516011702) (lf 9224119709167897591816) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1302559) (lf 900805692213452828) (lf 9002956946363166375958) (lf 1302559)) (node (lf 1564833) (lf 8043618178033072422952) (lf 1564833) (lf 1564833)) (node (lf 8389369885) (lf 1157516373765963798) (lf 8389369885) (lf 8389369885)) (node (lf 140204578824415) (lf 1098960780235292684) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 128104984289447) (lf 1117009263874179139) (lf 8560036937906308562980) (lf 128104984289447)) (node (lf 119310502109321) (lf 9150539919346505515054) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007269) (lf 115459526115378) (lf 2007269) (lf 2007269)) (node (lf 3293467) (lf 1108019656671526924) (lf 3293467) (lf 3293467))) (node (node (lf 168228903354419) (lf 7822131139562495524888) (lf 9002956955159259398182) (lf 168228903354419)) (node (lf 14027399313) (lf 9372062992111659581512) (lf 14027399313) (lf 14027399313)) (node (lf 1974385) (lf 1157559260625666158) (lf 1974385) (lf 1974385)) (node (lf 3424585) (lf 1044943972181000206) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1237015) (lf 3219847) (lf 1126030756914511892) (lf 1237015)) (node (lf 4094124077) (lf 9298140883638609985564) (lf 9076870056433054236754) (lf 4094124077)) (node (lf 9076798002144061472918) (lf 141298384551950) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854496202495295672) (lf 7748524298456525225992) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 999903581619609750) (lf 1116979577060089886) (lf 1107975676205760538) (lf 999903581619609750)) (node (lf 1613893) (lf 9372080988917983051816) (lf 1613893) (lf 1613893)) (node (lf 6376054863) (lf 91262015512602) (lf 6376054863) (lf 6376054863)) (node (lf 3187075) (lf 945846087204503564) (lf 3187075) (lf 3187075))) (node (node (lf 7181131823) (lf 7822122127965194256400) (lf 8781532974780047196196) (lf 7181131823)) (node (lf 1495245659191222340) (lf 7527109350565335220276) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 128108474212521) (lf 945863682545041476) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260711) (lf 891795194289242126) (lf 3260711) (lf 3260711))) (node (node (lf 134152768102564) (lf 9371783742546483036184) (lf 1071964470836232242) (lf 134152768102564)) (node (lf 133055538446547) (lf 88519813898248) (lf 133055538446547) (lf 133055538446547)) (node (lf 1126035163149394130) (lf 1044909887320064008) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3227987) (lf 1126030756914511886) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 110512261177481) (lf 3440993) (lf 1071946878649925652) (lf 110512261177481)) (node (lf 1107989974287311014) (lf 6862945485923151052828) (lf 1126030756914511922) (lf 1107989974287311014)) (node (lf 134704470319301) (lf 891787501667663880) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664330421) (lf 891787497707831304) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 84628054252200188107210760) (lf 711647910458277904) (lf 9224110709665224228886) (lf 84628054252200188107210760)) (node (lf 4228341791) (lf 7379535385880762466334) (lf 4228341791) (lf 4228341791)) (node (lf 16711884953) (lf 141298250317844) (lf 16711884953) (lf 16711884953)) (node (lf 1144052860663513306) (lf 9224479997138087886856) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1368103) (lf 981880382318731310) (lf 945863679390810138) (lf 1368103)) (node (lf 118211393167559) (lf 6863008546213539004462) (lf 118211393167559) (lf 118211393167559)) (node (lf 761937) (lf 90170758414372) (lf 761937) (lf 761937)) (node (lf 3195149) (lf 134148203626508) (lf 3195149) (lf 3195149))) (node (node (lf 61026049777679) (lf 7822230214356251344912) (lf 9076870031144286797860) (lf 61026049777679)) (node (lf 12322920488879339913230) (lf 9372062982216054931510) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980418733) (lf 1098987171535028294) (lf 16980418733) (lf 16980418733)) (node (lf 3277107) (lf 1044925280483049486) (lf 3277107) (lf 3277107)))) (node (node (node (lf 43433863553039) (lf 3244399) (lf 127550328553492) (lf 43433863553039)) (node (lf 12416622745) (lf 7379508363183486566428) (lf 9003056050843736145988) (lf 12416622745)) (node (lf 65426781003847) (lf 10804740108) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672243) (lf 7748371176069194350600) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 15944730714125) (lf 783709902542848024) (lf 1125982378402398230) (lf 15944730714125)) (node (lf 17114325151) (lf 9150566932148176764958) (lf 17114325151) (lf 17114325151)) (node (lf 16846119123) (lf 134151224066068) (lf 16846119123) (lf 16846119123)) (node (lf 16980549821) (lf 108856348934156) (lf 16980549821) (lf 16980549821))) (node (node (lf 26940786663433) (lf 927851479636181059) (lf 1071984262045827098) (lf 26940786663433)) (node (lf 99135164195684672269221896) (lf 9297996778346138517550) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1777825) (lf 1157540564095877158) (lf 1777825) (lf 1777825)) (node (lf 3326229) (lf 1044950569250865164) (lf 3326229) (lf 3326229))) (node (node (lf 7583703057) (lf 9298140877041540218896) (lf 8781532975879558823974) (lf 7583703057)) (node (lf 5436448785) (lf 9372080998813587701818) (lf 5436448785) (lf 5436448785)) (node (lf 13503521126143666798638) (lf 1098993768604794962) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3195205) (lf 130849266089998) (lf 3195205) (lf 3195205)))) (node (node (node (lf 96767761850504) (lf 3211639) (lf 1107994367903711252) (lf 96767761850504)) (node (lf 8254873651) (lf 9297996768450533867548) (lf 9076843028238220197958) (lf 8254873651)) (node (lf 122609976631495) (lf 141303619682316) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440393833) (lf 1044909887320375304) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 34636696870927) (lf 981870486714081308) (lf 9076843001849941131286) (lf 34636696870927)) (node (lf 1548449) (lf 7896107275837910876200) (lf 1548449) (lf 1548449)) (node (lf 14832853149) (lf 882787998994300950) (lf 14832853149) (lf 14832853149)) (node (lf 9445881521099197104318) (lf 107756703137804) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 128104984289445) (lf 1117024657037197379) (lf 9224119724561060380708) (lf 128104984289445)) (node (lf 8560226109437932765320) (lf 9298122879135705120814) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547813) (lf 134151224066098) (lf 16443547813) (lf 16443547813)) (node (lf 3490077) (lf 91262015406094) (lf 3490077) (lf 3490077))) (node (node (lf 31339638579237) (lf 6641584554839210524696) (lf 9003056034351061729318) (lf 31339638579237)) (node (lf 12470404365078758056002) (lf 9372026966613175435342) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 13577380161131920359472) (lf 1126034055449444385) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3375437) (lf 1126008766681628686) (lf 3375437) (lf 3375437)))) (node (node (node (lf 47832447049751) (lf 3342715) (lf 738672804676976662) (lf 47832447049751)) (node (lf 4094074909) (lf 9372080982320913285148) (lf 9076870068527682142312) (lf 4094074909)) (node (lf 5973401625) (lf 141300398063630) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979451) (lf 9076689871766028861448) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270361) (lf 783718698635870248) (lf 891803990382395418) (lf 270361)) (node (lf 1459212463588810818) (lf 7822230229749414133804) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 6375989279) (lf 3355713562) (lf 6375989279) (lf 6375989279)) (node (lf 3252619) (lf 1107975676205760524) (lf 3252619) (lf 3252619))) (node (node (lf 163834346553388) (lf 7526983229984559317008) (lf 7748524313849688014884) (lf 163834346553388)) (node (lf 14027432133) (lf 8855355988668131672116) (lf 14027432133) (lf 14027432133)) (node (lf 136904835670185) (lf 1157555959272161348) (lf 136904835670185) (lf 136904835670185)) (node (lf 3424553) (lf 90162369609742) (lf 3424553) (lf 3424553))) (node (node (lf 31339772796967) (lf 6346391615862070296604) (lf 945864778902454322) (lf 31339772796967)) (node (lf 51132995625029) (lf 134151224172660) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528305913909) (lf 1125974681820692488) (lf 66528305913909) (lf 66528305913909)) (node (lf 3375445) (lf 882787994900283412) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 1122313) (lf 3359063) (lf 107756703137812) (lf 1122313)) (node (lf 65424633159703) (lf 7379409283991684235292) (lf 1126008766681628722) (lf 65424633159703)) (node (lf 64327403610181) (lf 88519813005320) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028083) (lf 891787497707782152) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118209782161559) (lf 3473789) (lf 1071939182068449302) (lf 118209782161559)) (node (lf 12685107381) (lf 8043555122140730982430) (lf 9224471046013926146158) (lf 12685107381)) (node (lf 5973286937) (lf 130852689133582) (lf 5973286937) (lf 5973286937)) (node (lf 69827243630651) (lf 9076743914961557405704) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1319057) (lf 918828887084392492) (lf 1107976775717404698) (lf 1319057)) (node (lf 1026937276964864197) (lf 8855364991469339918380) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 14967070879) (lf 108862456250394) (lf 14967070879) (lf 14967070879)) (node (lf 3326211) (lf 945847186716147724) (lf 3326211) (lf 3326211))) (node (node (lf 4094009357) (lf 6641584550441164013584) (lf 9224263839749136498724) (lf 4094009357)) (node (lf 14027432133) (lf 9298276004821570879540) (lf 14027432133) (lf 14027432133)) (node (lf 1117024664621220008) (lf 1107993269130674244) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3195179) (lf 115454224056334) (lf 3195179) (lf 3195179)))) (node (node (node (lf 109962438312073) (lf 3162467) (lf 882796790993436692) (lf 109962438312073)) (node (lf 8120639543) (lf 6862963500321660567580) (lf 8560181070686570725444) (lf 8120639543)) (node (lf 1098999269854716114) (lf 1157555955245629448) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9298262528114529304756) (lf 7748308125674411048968) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7969822190145161576584) (lf 837748700024881168) (lf 8560036930209727168534) (lf 7969822190145161576584)) (node (lf 8523341871) (lf 8043618172535514284062) (lf 8523341871) (lf 8523341871)) (node (lf 52232909905947) (lf 107756703195156) (lf 52232909905947) (lf 52232909905947)) (node (lf 2072701) (lf 108856348885004) (lf 2072701) (lf 2072701))) (node (node (lf 161631833538599) (lf 837768491234181172) (lf 1126007667169984538) (lf 161631833538599)) (node (lf 1646665) (lf 8855256906177794457646) (lf 1646665) (lf 1646665)) (node (lf 1827037) (lf 1157540563961659428) (lf 1827037) (lf 1827037)) (node (lf 3260687) (lf 1044942872669356044) (lf 3260687) (lf 3260687))) (node (node (lf 1071961176731410598) (lf 7379535378184181071888) (lf 882796790993535014) (lf 1071961176731410598)) (node (lf 16040714439) (lf 8043699252721969889338) (lf 16040714439) (lf 16040714439)) (node (lf 138554572898476) (lf 1157560357452955718) (lf 138554572898476) (lf 138554572898476)) (node (lf 3522871) (lf 882796790993436686) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1216014783430770703) (lf 3408241) (lf 891820483057057812) (lf 1216014783430770703)) (node (lf 1531963) (lf 6863008536317934354460) (lf 9224444001326417690692) (lf 1531963)) (node (lf 103367511432038939215151174) (lf 141298384551948) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775308983) (lf 7231871349203642138632) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 51131384569877) (lf 1116976278525206552) (lf 9002893895968383074326) (lf 51131384569877)) (node (lf 466993) (lf 7379481348182792060968) (lf 466993) (lf 466993)) (node (lf 8389369947) (lf 137449758998548) (lf 8389369947) (lf 8389369947)) (node (lf 69826975227999) (lf 137447140917260) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 89464347826477860678582280) (lf 1117004865827602499) (lf 1126030756914511898) (lf 89464347826477860678582280)) (node (lf 128106595147973) (lf 9298059828740921819182) (lf 128106595147973) (lf 128106595147973)) (node (lf 23757406274) (lf 1157559255793827878) (lf 23757406274) (lf 23757406274)) (node (lf 3408153) (lf 1071984262045827084) (lf 3408153) (lf 3408153))) (node (node (lf 11879686313) (lf 6346382606463792283672) (lf 8560181054193896308774) (lf 11879686313)) (node (lf 14027448521) (lf 8855392028460266979400) (lf 14027448521) (lf 14027448521)) (node (lf 132507191861423) (lf 1157562557281550418) (lf 132507191861423) (lf 132507191861423)) (node (lf 3162439) (lf 945863679390810126) (lf 3162439) (lf 3162439)))) (node (node (node (lf 29139004497941) (lf 3408249) (lf 1126015363751493652) (lf 29139004497941)) (node (lf 137451705696443) (lf 8043708243428550230044) (lf 9224471024023693590598) (lf 137451705696443)) (node (lf 135804116164759) (lf 10804690958) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445950812216) (lf 7305793433487435923464) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86441664369572614550798358) (lf 837756396606275614) (lf 90163309215770) (lf 86441664369572614550798358)) (node (lf 1450145) (lf 8855392010868080934952) (lf 1450145) (lf 1450145)) (node (lf 16980353181) (lf 1157555956185153558) (lf 16980353181) (lf 16980353181)) (node (lf 1056889) (lf 134148203429900) (lf 1056889) (lf 1056889))) (node (node (lf 8560081976655523119240) (lf 6862873421732043227152) (lf 1071946878650040356) (lf 8560081976655523119240)) (node (lf 1695949) (lf 9371927869829187059758) (lf 1695949) (lf 1695949)) (node (lf 62129453998121) (lf 141304022384690) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227941) (lf 130849265844238) (lf 3227941) (lf 3227941))) (node (node (lf 64324987412517) (lf 6862999526919656341528) (lf 9224443984833743274022) (lf 64324987412517)) (node (lf 133605092925651) (lf 9372062998708729348180) (lf 133605092925651) (lf 133605092925651)) (node (lf 9445818464106941382832) (lf 1126035155430883446) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3359055) (lf 1126015363751493646) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 40134926082057) (lf 3539287) (lf 135247849275412) (lf 40134926082057)) (node (lf 101717107859607) (lf 7895918118056491204636) (lf 1126015363751493682) (lf 101717107859607)) (node (lf 64327135043605) (lf 88519813054472) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 1107960283042791432) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 117659959230615) (lf 3383707) (lf 738672805616582678) (lf 117659959230615)) (node (lf 12685058221) (lf 8855220868584682405918) (lf 12685058221) (lf 12685058221)) (node (lf 16711885015) (lf 135250735710222) (lf 16711885015) (lf 16711885015)) (node (lf 13946297033705294348346) (lf 9076842994153359736840) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 160531650773029) (lf 810743594935025710) (lf 115454224252954) (lf 160531650773029)) (node (lf 125358554316997) (lf 9298276000423524368428) (lf 125358554316997) (lf 125358554316997)) (node (lf 17114587343) (lf 141302814277658) (lf 17114587343) (lf 17114587343)) (node (lf 3482023) (lf 1107976775717404684) (lf 3482023) (lf 3482023))) (node (node (lf 103365905588388) (lf 9371702673355143708688) (lf 9076743930354720194596) (lf 103365905588388)) (node (lf 52232104501263) (lf 7822320307239519846454) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980517093) (lf 945864784204152902) (lf 16980517093) (lf 16980517093)) (node (lf 3326251) (lf 135247849275406) (lf 3326251) (lf 3326251)))) (node (node (node (lf 42334217707533) (lf 3309923) (lf 1071947978161569812) (lf 42334217707533)) (node (lf 8120639529) (lf 6862972507520915324956) (lf 9224263857341322543172) (lf 8120639529)) (node (lf 1761367) (lf 1125988426656464904) (lf 1761367) (lf 1761367)) (node (lf 69827109511223) (lf 1044909887320178696) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50031738724379) (lf 963849490866397200) (lf 9224119716864478986262) (lf 50031738724379)) (node (lf 12819325087) (lf 9371783745845017919518) (lf 12819325087) (lf 12819325087)) (node (lf 12765696389844770185242) (lf 115454224113684) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 114852675792889672658288700) (lf 134148203331596) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11678318759) (lf 927843783054745658) (lf 1098987168514752538) (lf 11678318759)) (node (lf 40136939708425) (lf 7379535394676855488558) (lf 40136939708425) (lf 40136939708425)) (node (lf 1826977) (lf 1157559255659610148) (lf 1826977) (lf 1826977)) (node (lf 3440913) (lf 1126007667169984524) (lf 3440913) (lf 3440913))) (node (node (lf 130854635823270) (lf 9297996761853464100880) (lf 1071947978161668134) (lf 130854635823270)) (node (lf 1712209) (lf 8855419042361449857082) (lf 1712209) (lf 1712209)) (node (lf 62129856929871) (lf 1044950569250865185) (lf 62129856929871) (lf 62129856929871)) (node (lf 3408193) (lf 1098969576328445966) (lf 3408193) (lf 3408193)))) (node (node (node (lf 26939175854089) (lf 3506545) (lf 1098986069003108372) (lf 26939175854089)) (node (lf 8254890043) (lf 7379535384781250838556) (lf 8560235114981610897478) (lf 8254890043)) (node (lf 103367511432038389123694614) (lf 108862456250380) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310192311) (lf 8781397851398063046664) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 120958896832669) (lf 783712101566103580) (lf 8781541974282720559126) (lf 120958896832669)) (node (lf 1564861) (lf 7527082322370501181480) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 1157515274254319638) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711701987074490430) (lf 82466727706636) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 92919941079177) (lf 1117005965339246659) (lf 7231871364596804927524) (lf 92919941079177)) (node (lf 128106595147913) (lf 9298086850338686091310) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443580645) (lf 107762944606258) (lf 16443580645) (lf 16443580645)) (node (lf 3522841) (lf 1099009158747635724) (lf 3522841) (lf 3522841))) (node (node (lf 16174686377) (lf 7822122132363240767512) (lf 9224263840848648126502) (lf 16174686377)) (node (lf 16174948557) (lf 9150548940839411433544) (lf 16174948557) (lf 16174948557)) (node (lf 131957436039342) (lf 1126027458379579425) (lf 131957436039342) (lf 131957436039342)) (node (lf 3293511) (lf 1107993268392067086) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1243039678521868309) (lf 3506553) (lf 1126027458379579412) (lf 1243039678521868309)) (node (lf 16778772667) (lf 9298122869240100470812) (lf 9076843034835289964626) (lf 16778772667)) (node (lf 9076798002144061571270) (lf 17247191054) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812360920) (lf 9002893888271801679880) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 122056529404054) (lf 954849988058832926) (lf 1044925280483049498) (lf 122056529404054)) (node (lf 565315) (lf 9371927866530652176424) (lf 565315) (lf 565315)) (node (lf 6376087631) (lf 1125988427595989014) (lf 6376087631) (lf 6376087631)) (node (lf 2105593) (lf 90163309215756) (lf 2105593) (lf 2105593))) (node (node (lf 3959808045) (lf 6420169578360718196752) (lf 7305793448880598712356) (lf 3959808045)) (node (lf 1679437) (lf 9372062977818008420398) (lf 1679437) (lf 1679437)) (node (lf 1621357445551554600) (lf 1157533969039278148) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3162407) (lf 82465117093902) (lf 3162407) (lf 3162407))) (node (node (lf 103366442524836) (lf 7822257240352062128152) (lf 891820483057057842) (lf 103366442524836)) (node (lf 119861130461395) (lf 9372026973210245202010) (lf 119861130461395) (lf 119861130461395)) (node (lf 16846348531) (lf 74770146230280) (lf 16846348531) (lf 16846348531)) (node (lf 3539279) (lf 1126027458379579406) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1188989886728962057) (lf 3318163) (lf 891802890870751252) (lf 1188989886728962057)) (node (lf 135802505322663) (lf 9297870667660967264284) (lf 1126027458379579442) (lf 135802505322663)) (node (lf 119311307530437) (lf 1157532865501102088) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641205941) (lf 747672307484491784) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13745439023113) (lf 3539327) (lf 8781388851895389683734) (lf 13745439023113)) (node (lf 16980091037) (lf 8043591150937750011934) (lf 16980091037) (lf 16980091037)) (node (lf 14564368537) (lf 141297310679060) (lf 14564368537) (lf 14564368537)) (node (lf 139105067229403) (lf 9224443968341068857352) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 125355869667493) (lf 918829986596020270) (lf 135247849472026) (lf 125355869667493)) (node (lf 1468216364308684866) (lf 8855247898978539700270) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 778329) (lf 135250735710234) (lf 778329) (lf 778329)) (node (lf 3211529) (lf 115454224252940) (lf 3211529) (lf 3211529))) (node (node (lf 7449468967) (lf 7822203192758487072784) (lf 9076843009546522525732) (lf 7449468967)) (node (lf 12322848423588720590862) (lf 9150539923744552026166) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16980517037) (lf 1071965570347876385) (lf 16980517037) (lf 16980517037)) (node (lf 3162419) (lf 882795691481792526) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1207006484530167821) (lf 3309929) (lf 107756703334420) (lf 1207006484530167821)) (node (lf 12416639129) (lf 9150368772665060474908) (lf 9076743947946906239044) (lf 12416639129)) (node (lf 52232641470535) (lf 8657207308) (lf 52232641470535) (lf 52232641470535)) (node (lf 1684415537923153974) (lf 738665109035188232) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1270064576834273307) (lf 1143993478645571600) (lf 1044917583901769750) (lf 1270064576834273307)) (node (lf 17114325175) (lf 8043735266125826129950) (lf 17114325175) (lf 17114325175)) (node (lf 14967070931) (lf 141302814277652) (lf 14967070931) (lf 14967070931)) (node (lf 139105067245789) (lf 91262015406092) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 26940786663461) (lf 1080966172667043898) (lf 1098993765584617498) (lf 26940786663461)) (node (lf 48933166948361) (lf 8043618181331607306286) (lf 48933166948361) (lf 48933166948361)) (node (lf 1810593) (lf 141298384650278) (lf 1810593) (lf 1810593)) (node (lf 3178773) (lf 1098987168514752524) (lf 3178773) (lf 3178773))) (node (node (lf 7583703085) (lf 8043735258429244735504) (lf 7305793449980110340134) (lf 7583703085)) (node (lf 5436465169) (lf 9298239979323086733370) (lf 5436465169) (lf 5436465169)) (node (lf 62129856700463) (lf 1071972168693039186) (lf 62129856700463) (lf 62129856700463)) (node (lf 3522881) (lf 108856349179918) (lf 3522881) (lf 3522881)))) (node (node (node (lf 82209907429036952849072140) (lf 3309941) (lf 1044943972181000212) (lf 82209907429036952849072140)) (node (lf 8254906427) (lf 8043618171436002656284) (lf 9224317901636362715206) (lf 8254906427)) (node (lf 135804250415303) (lf 141302814277644) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050661371592886) (lf 882780298319118344) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 17044242358287) (lf 918820090991370268) (lf 9076743922658138800150) (lf 17044242358287)) (node (lf 2105535) (lf 9371783751342576058408) (lf 2105535) (lf 2105535)) (node (lf 14832853205) (lf 88520752775190) (lf 14832853205) (lf 14832853205)) (node (lf 140204578824383) (lf 1107967979624251404) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 101716168335497) (lf 1144031961552699459) (lf 8781397866791225835556) (lf 101716168335497)) (node (lf 128106595131529) (lf 9298113871936450363438) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876165) (lf 141301337702450) (lf 1876165) (lf 1876165)) (node (lf 3391773) (lf 1126034055449444364) (lf 3391773) (lf 3391773))) (node (node (lf 168229171789875) (lf 7895918115857467949080) (lf 9076743931454231822374) (lf 168229171789875)) (node (lf 16174948497) (lf 9372081006510169096264) (lf 16174948497) (lf 16174948497)) (node (lf 13577380161132323209296) (lf 1157560360137310318) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3457353) (lf 1071965570347876366) (lf 3457353) (lf 3457353)))) (node (node (node (lf 30238650343447) (lf 3244411) (lf 1108019656671526932) (lf 30238650343447)) (node (lf 4094124061) (lf 9371927859933582409756) (lf 9224444009022999085138) (lf 4094124061)) (node (lf 1777753) (lf 10804936718) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 8560181037701221892104) (lf 2056315) (lf 2056315))) (node (node (lf 1318945) (lf 1134993975838007326) (lf 1125990074983677978) (lf 1318945)) (node (lf 46734412161093) (lf 7600842279266732589100) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 91270269943834) (lf 8523604055) (lf 8523604055)) (node (lf 3195139) (lf 1044925280483049484) (lf 3195139) (lf 3195139))) (node (node (lf 163831125229612) (lf 8043483056850111528976) (lf 9002893903664964468772) (lf 163831125229612)) (node (lf 12249052440094493409292) (lf 7822257255745224917044) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136905372803273) (lf 1157540566109143108) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309863) (lf 945838390622994446) (lf 3309863) (lf 3309863))) (node (node (lf 134153036538020) (lf 7822338305145354944536) (lf 1098986069003108402) (lf 134153036538020)) (node (lf 1744981) (lf 10805583884) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 1071931485486940168) (lf 2007157) (lf 2007157)) (node (lf 3277139) (lf 1108019656671526926) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 110512261243017) (lf 3473761) (lf 1098968476816801812) (lf 110512261243017)) (node (lf 1107989974287310998) (lf 7822176177757792567324) (lf 1108019656671526962) (lf 1107989974287310998)) (node (lf 134704738771141) (lf 1157533965012746248) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298276040563618513108) (lf 1044909887320129544) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 84628054252200188107194376) (lf 756683906732064784) (lf 747680004871340054) (lf 84628054252200188107194376)) (node (lf 8523341883) (lf 7527109338470707314718) (lf 8523341883) (lf 8523341883)) (node (lf 1794139) (lf 91270269943828) (lf 1794139) (lf 1794139)) (node (lf 1144052860663513274) (lf 1342291980) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 30239724216359) (lf 1080959575597277230) (lf 1044942872669356058) (lf 30239724216359)) (node (lf 117661570236615) (lf 7379517380278345973806) (lf 117661570236615) (lf 117661570236615)) (node (lf 729169) (lf 882795697723179044) (lf 729169) (lf 729169)) (node (lf 3244301) (lf 135247849472012) (lf 3244301) (lf 3244301))) (node (node (lf 91277957943850287122137102) (lf 8043591143241168617488) (lf 9224443983734231646244) (lf 91277957943850287122137102)) (node (lf 14027448519) (lf 9372080996614564446262) (lf 14027448519) (lf 14027448519)) (node (lf 16980222125) (lf 1157559257941311558) (lf 16980222125) (lf 16980222125)) (node (lf 3309875) (lf 1071946878649925646) (lf 3309875) (lf 3309875)))) (node (node (node (lf 43433863667727) (lf 3285391) (lf 130849266090004) (lf 43433863667727)) (node (lf 16711622837) (lf 7822230220953321111580) (lf 9076843027138708570180) (lf 16711622837)) (node (lf 47834326425623) (lf 17247191052) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775538391) (lf 8781388844198808289288) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 33537051025429) (lf 810731500307120152) (lf 7305793441184017317910) (lf 33537051025429)) (node (lf 516153) (lf 9298140884738121613342) (lf 516153) (lf 516153)) (node (lf 1126021967399051474) (lf 134149076582420) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445872513900345000124) (lf 115454224007180) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57727649128487) (lf 963880277192015939) (lf 1108013059601661978) (lf 57727649128487)) (node (lf 99135754527527676485877768) (lf 9371783754641110941742) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105553) (lf 1157552658723962918) (lf 2105553) (lf 2105553)) (node (lf 3211543) (lf 1071972167417741324) (lf 3211543) (lf 3211543))) (node (node (lf 11879702701) (lf 9371927853336512643088) (lf 9002893904764476096550) (lf 11879702701)) (node (lf 7583965257) (lf 8855365006862502707272) (lf 7583965257) (lf 7583965257)) (node (lf 13503584177088541343790) (lf 1098993766457311314) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 3227973) (lf 134148203626510) (lf 3227973) (lf 3227973)))) (node (node (node (lf 114359947894920) (lf 3252619) (lf 1126008766681628692) (lf 114359947894920)) (node (lf 67623924949019) (lf 9371783744745506291740) (lf 9224416980828165046342) (lf 67623924949019)) (node (lf 135804653068499) (lf 135250735710220) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528440393817) (lf 1071931485487251464) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 52228882915343) (lf 1116978477548462108) (lf 9224416954439885979670) (lf 52228882915343)) (node (lf 2105533) (lf 9371846801737359360040) (lf 2105533) (lf 2105533)) (node (lf 14832804045) (lf 1157533965952270358) (lf 14832804045) (lf 14832804045)) (node (lf 9445881518900173848766) (lf 108856348983308) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 101716168319113) (lf 1144046255204073539) (lf 882795691481907236) (lf 101716168319113)) (node (lf 8560262138234951729288) (lf 9371909855430677545006) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 141303619682354) (lf 15369543845) (lf 15369543845)) (node (lf 3359007) (lf 3355607054) (lf 3359007) (lf 3359007))) (node (node (lf 31339638579221) (lf 6641602569237720039448) (lf 9076843010646034153510) (lf 31339638579221)) (node (lf 1522263958689046594) (lf 9372062995410194464846) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 16175194345) (lf 1126034055919255668) (lf 16175194345) (lf 16175194345)) (node (lf 3391821) (lf 1044950569250865166) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1252030385236410391) (lf 3375485) (lf 747680004065935382) (lf 1252030385236410391)) (node (lf 8389107765) (lf 6862945487022662680606) (lf 9224444021117626990696) (lf 8389107765)) (node (lf 5973385289) (lf 108862456250382) (lf 5973385289) (lf 5973385289)) (node (lf 68727732002907) (lf 9224263824355973709832) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 270353) (lf 837761894164414504) (lf 945847186716147738) (lf 270353)) (node (lf 1459212463857246274) (lf 9150395803058917769260) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 8523603999) (lf 10804936730) (lf 8523603999) (lf 8523603999)) (node (lf 3260675) (lf 1125990074983677964) (lf 3260675) (lf 3260675))) (node (node (lf 163834346553390) (lf 7822131135164449013776) (lf 8560181053094384680996) (lf 163834346553390)) (node (lf 1712333) (lf 9150503893848021368884) (lf 1712333) (lf 1712333)) (node (lf 1117024664621449416) (lf 1098986069003108385) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3457321) (lf 91262015455246) (lf 3457321) (lf 3457321))) (node (node (lf 34638307680295) (lf 6420178592157042720796) (lf 1044943972181000242) (lf 34638307680295)) (node (lf 64327672045651) (lf 137449759055994) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329169461) (lf 675614712372772872) (lf 68727329169461) (lf 68727329169461)) (node (lf 3391829) (lf 891795194289242132) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 22541666230281) (lf 3424599) (lf 108856348983316) (lf 22541666230281)) (node (lf 93694038668630720082395158) (lf 7526983236581629083676) (lf 1044950569250865202) (lf 93694038668630720082395158)) (node (lf 48933972254741) (lf 141296371138568) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576213) (lf 945830694041534472) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782210711) (lf 3506557) (lf 1107967979624284182) (lf 118209782210711)) (node (lf 12685107373) (lf 9371720695450234617886) (lf 9224480053213180903534) (lf 12685107373)) (node (lf 8120901657) (lf 141303216979982) (lf 8120901657) (lf 8120901657)) (node (lf 69827243499579) (lf 9224317867551502254088) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1351717) (lf 927836086473351212) (lf 1125991174495322138) (lf 1351717)) (node (lf 116561924391109) (lf 9371873825534146887724) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967038159) (lf 115459526115354) (lf 14967038159) (lf 14967038159)) (node (lf 3350935) (lf 1044926379994693644) (lf 3350935) (lf 3350935))) (node (node (lf 11068316686594672459788) (lf 7379454313390888255504) (lf 8560235096289913225252) (lf 11068316686594672459788)) (node (lf 1695823) (lf 9372080995515052818484) (lf 1695823) (lf 1695823)) (node (lf 8255299691) (lf 1157560357318737988) (lf 8255299691) (lf 8255299691)) (node (lf 3244331) (lf 127550328356878) (lf 3244331) (lf 3244331)))) (node (node (node (lf 900812294652559497) (lf 3195235) (lf 891803990382395412) (lf 900812294652559497)) (node (lf 3825639449) (lf 7822194192156302082076) (lf 8781541999571487998020) (lf 3825639449)) (node (lf 1098997070630109380) (lf 1098966828892192776) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9298276040562678857908) (lf 8781325793804024987656) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 972878685320454280) (lf 900799095143686160) (lf 8781397859094644441110) (lf 972878685320454280)) (node (lf 8523341855) (lf 8855274911780210950174) (lf 8523341855) (lf 8523341855)) (node (lf 67626341195803) (lf 107762944606228) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732084797) (lf 115454223958028) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 100617059377319) (lf 837769590745808950) (lf 945864778902454298) (lf 100617059377319)) (node (lf 44535120453701) (lf 9150404811357684154414) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827033) (lf 1157552658589745188) (lf 1827033) (lf 1827033)) (node (lf 3293455) (lf 1071964470836232204) (lf 3293455) (lf 3293455))) (node (node (lf 130853696299174) (lf 7822257235954015617040) (lf 891803990382493734) (lf 130853696299174)) (node (lf 16040845519) (lf 7896134307331279798330) (lf 16040845519) (lf 16040845519)) (node (lf 138553767592108) (lf 1126008766681628705) (lf 138553767592108) (lf 138553767592108)) (node (lf 3391803) (lf 891803990382395406) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1187857) (lf 3441009) (lf 945863679390810132) (lf 1187857)) (node (lf 4094124083) (lf 7896026204447548293148) (lf 9076897070334237114436) (lf 4094124083)) (node (lf 103366625961301253300994070) (lf 10804936716) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310421719) (lf 7305658325498614562824) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 85837127663781805736280076) (lf 1143997876692082712) (lf 9076680872263355498518) (lf 85837127663781805736280076)) (node (lf 1056825) (lf 8855220874082240544808) (lf 1056825) (lf 1056825)) (node (lf 6241869853) (lf 141304022384660) (lf 6241869853) (lf 6241869853)) (node (lf 115457138711704186634747998) (lf 82465117093900) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 89464347826477860678565896) (lf 1144026463994478659) (lf 1126034055449444378) (lf 89464347826477860678565896)) (node (lf 110514274869385) (lf 9371846805035894243374) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990885) (lf 1157560355305472038) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 1099005860212703244) (lf 3424537) (lf 3424537))) (node (node (lf 11879686289) (lf 6641530511643681980440) (lf 8781541983078813581350) (lf 11879686289)) (node (lf 16174948559) (lf 9150539933640156676168) (lf 16174948559) (lf 16174948559)) (node (lf 140203773255855) (lf 1157555961688080488) (lf 140203773255855) (lf 140203773255855)) (node (lf 3211591) (lf 1044942872669356046) (lf 3211591) (lf 3211591)))) (node (node (node (lf 46731190542357) (lf 3424633) (lf 1071984262045827092) (lf 46731190542357)) (node (lf 137451705696443) (lf 9371873816738053865500) (lf 9224480031222948347974) (lf 137451705696443)) (node (lf 135804653068487) (lf 17247141902) (lf 135804653068487) (lf 135804653068487)) (node (lf 113643749955258445145505848) (lf 7748515291257270468616) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86441664369572614550798350) (lf 900806791725080606) (lf 882795691481792538) (lf 86441664369572614550798350)) (node (lf 2105521) (lf 9150539916047970631720) (lf 2105521) (lf 2105521)) (node (lf 9298154428528259072156) (lf 1098966829831716886) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1056881) (lf 135247849275404) (lf 1056881) (lf 1056881))) (node (node (lf 8560118005452542083208) (lf 7822104113566684741648) (lf 1098968476816916516) (lf 8560118005452542083208)) (node (lf 1794253) (lf 9150666020136072118318) (lf 1794253) (lf 1794253)) (node (lf 66527500509225) (lf 891820483057057825) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260709) (lf 134148203380750) (lf 3260709) (lf 3260709))) (node (node (lf 64324987412501) (lf 9150395792063801491480) (lf 9076897053841562697766) (lf 64324987412501)) (node (lf 133605361361107) (lf 9372081013107238862932) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 1157562559697469558) (lf 16577896691) (lf 16577896691)) (node (lf 3440975) (lf 1071984262045827086) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1188972293469110281) (lf 3359067) (lf 137447140966420) (lf 1188972293469110281)) (node (lf 135802102669479) (lf 8043492070646436053020) (lf 1071984262045827122) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 747686057956655112) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104933028053) (lf 1125974681820708872) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 963870386419859607) (lf 3441023) (lf 7231862349700968775702) (lf 963870386419859607)) (node (lf 16980091061) (lf 6862999530218191224862) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 141303753916430) (lf 14564384921) (lf 14564384921)) (node (lf 13946306040904549089338) (lf 9224416946743304585224) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 160532187643941) (lf 819750794189783086) (lf 127550328553498) (lf 160532187643941)) (node (lf 1630279) (lf 9372080991117006307372) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 130852689133594) (lf 14966972575) (lf 14966972575)) (node (lf 3514795) (lf 1125991174495322124) (lf 3514795) (lf 3514795))) (node (node (lf 1433647) (lf 6862963493724590800912) (lf 9224317882944665042980) (lf 1433647)) (node (lf 61028197523471) (lf 9371846809433940754486) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175112397) (lf 1157540566243360838) (lf 16175112397) (lf 16175112397)) (node (lf 3457325) (lf 137447140966414) (lf 3457325) (lf 3457325)))) (node (node (node (lf 42334217805837) (lf 3342691) (lf 1098969576328445972) (lf 42334217805837)) (node (lf 8120639513) (lf 7822203199355556839452) (lf 8560235113882099269700) (lf 8120639513)) (node (lf 48934106587207) (lf 10804641804) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440148023) (lf 1098953083653931016) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50031738740763) (lf 981863889644314640) (lf 882787994900512790) (lf 50031738740763)) (node (lf 17114325179) (lf 8043681222930297585694) (lf 17114325179) (lf 17114325179)) (node (lf 14832853203) (lf 115459526115348) (lf 14832853203) (lf 14832853203)) (node (lf 14020102025499227422780) (lf 135247849177100) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12215189671) (lf 954865381221621818) (lf 1107994367903711258) (lf 12215189671)) (node (lf 57729259986953) (lf 7600896323561772761134) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810649) (lf 1157560355171254308) (lf 1810649) (lf 1810649)) (node (lf 3457297) (lf 945864778902454284) (lf 3457297) (lf 3457297))) (node (node (lf 1450033) (lf 9371783738148436525072) (lf 1098969576328544294) (lf 1450033)) (node (lf 5436465229) (lf 9150566947541339553850) (lf 5436465229) (lf 5436465229)) (node (lf 62129856929839) (lf 1044950573076250706) (lf 62129856929839) (lf 62129856929839)) (node (lf 3440961) (lf 1107976775717404686) (lf 3440961) (lf 3440961)))) (node (node (node (lf 26939175837705) (lf 3539313) (lf 1107993268392067092) (lf 26939175837705)) (node (lf 67624059232283) (lf 7527109337371195686940) (lf 8781596043866528170054) (lf 67624059232283)) (node (lf 119311441748167) (lf 141300532297740) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050661371822294) (lf 9002758780282980319240) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 120958896832669) (lf 810733699330375708) (lf 9224263832052555104278) (lf 120958896832669)) (node (lf 1564857) (lf 7822230227550390878248) (lf 1564857) (lf 1564857)) (node (lf 8389369933) (lf 747680004065992726) (lf 8389369933) (lf 8389369933)) (node (lf 140204578889967) (lf 882787994900283404) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 128104447402149) (lf 1144027563506122819) (lf 7305658340891777351716) (lf 128104447402149)) (node (lf 128107132035269) (lf 9371873826633658515502) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 141300398063666) (lf 15638241477) (lf 15638241477)) (node (lf 3244315) (lf 1108016358136594444) (lf 3244315) (lf 3244315))) (node (node (lf 16174686353) (lf 8043483061248158040088) (lf 8560235097389424853030) (lf 16174686353)) (node (lf 14027432081) (lf 9150666034429723279432) (lf 14027432081) (lf 14027432081)) (node (lf 1144046262788145326) (lf 1126027458849489000) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3342663) (lf 1126007667169984526) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1243039680132481045) (lf 3539321) (lf 1099009158747635732) (lf 1243039680132481045)) (node (lf 1548349) (lf 8855419025868775440412) (lf 9224416987425234813010) (lf 1548349)) (node (lf 8191327264458147414166) (lf 141298250317838) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302812229816) (lf 9076680864566774104072) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 999903581619609750) (lf 963857187447791646) (lf 1071946878649925658) (lf 999903581619609750)) (node (lf 581699) (lf 9372026945722454507560) (lf 581699) (lf 581699)) (node (lf 8523604059) (lf 1157562553255018518) (lf 8523604059) (lf 8523604059)) (node (lf 2105585) (lf 882795691481792524) (lf 2105585) (lf 2105585))) (node (node (lf 7181033517) (lf 6641530507245635469328) (lf 7748515306650433257508) (lf 7181033517)) (node (lf 44535388872717) (lf 9372080992216517935150) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621361843598065704) (lf 945863679390810145) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3211559) (lf 747680004065902606) (lf 3211559) (lf 3211559))) (node (node (lf 1098981675520925860) (lf 8043618169236979400728) (lf 945863679390810162) (lf 1098981675520925860)) (node (lf 133055269994707) (lf 9372081016405773746266) (lf 133055269994707) (lf 133055269994707)) (node (lf 16577880275) (lf 891787497707765768) (lf 16577880275) (lf 16577880275)) (node (lf 3162451) (lf 1099009158747635726) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 92919001391241) (lf 3375457) (lf 945846087204503572) (lf 92919001391241)) (node (lf 135801968320663) (lf 9371657643955939688476) (lf 1099009158747635762) (lf 135801968320663)) (node (lf 121510330785989) (lf 891787497707937800) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641074869) (lf 74770146295816) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 84626873552489231146975240) (lf 684626312694005776) (lf 9002749780780306956310) (lf 84626873552489231146975240)) (node (lf 9298010295745849426076) (lf 6863008537417445982238) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711885001) (lf 10804740116) (lf 16711885001) (lf 16711885001)) (node (lf 140204578857179) (lf 9076897037348888281096) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 125356406538405) (lf 954858784151855150) (lf 137447141163034) (lf 125356406538405)) (node (lf 1468220762355195970) (lf 9150395804158429397038) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 778321) (lf 137449758998554) (lf 778321) (lf 778321)) (node (lf 3227913) (lf 127550328553484) (lf 3227913) (lf 3227913))) (node (node (lf 4228243471) (lf 8855220860888101011472) (lf 9224416962136467374116) (lf 4228243471)) (node (lf 12322920488879407095822) (lf 9371900852629469298742) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16174915757) (lf 1071965571623272518) (lf 16174915757) (lf 16174915757)) (node (lf 3195187) (lf 891802890870751246) (lf 3195187) (lf 3195187)))) (node (node (node (lf 25840603766799) (lf 3342697) (lf 108856349179924) (lf 25840603766799)) (node (lf 16711622839) (lf 9371729701549977747484) (lf 9224317900536851087428) (lf 16711622839)) (node (lf 65427317907539) (lf 17247141900) (lf 65427317907539) (lf 65427317907539)) (node (lf 1684412239320891446) (lf 7231862342004387381256) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1270064576834289691) (lf 702645109250031640) (lf 1071939182068645910) (lf 1270064576834289691)) (node (lf 12819226783) (lf 8043744273325080887326) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356819) (lf 141303216979988) (lf 138003676356819) (lf 138003676356819)) (node (lf 16980599005) (lf 3355607052) (lf 16980599005) (lf 16980599005))) (node (node (lf 22542605918217) (lf 1116994970222878778) (lf 1108000964973576218) (lf 22542605918217)) (node (lf 57729259970569) (lf 8855274920576303972398) (lf 57729259970569) (lf 57729259970569)) (node (lf 1777873) (lf 1157532867514368038) (lf 1777873) (lf 1777873)) (node (lf 3277077) (lf 1107994367903711244) (lf 3277077) (lf 3277077))) (node (node (lf 3288670225) (lf 8855391997673941401616) (lf 7748515307749944885286) (lf 3288670225)) (node (lf 5436448841) (lf 9298276008120105762874) (lf 5436448841) (lf 5436448841)) (node (lf 69826438324303) (lf 1157555960211685458) (lf 69826438324303) (lf 69826438324303)) (node (lf 3547567) (lf 115454224252942) (lf 3547567) (lf 3547567)))) (node (node (node (lf 82209907429036952849072136) (lf 3342709) (lf 1071965570347876372) (lf 82209907429036952849072136)) (node (lf 67624193450011) (lf 8855274910680699322396) (lf 8781695123058330501190) (lf 67624193450011)) (node (lf 119311441649815) (lf 141303216979980) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050111280234678) (lf 891787497708077064) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 34636696870935) (lf 927827290380328988) (lf 9224317875248083648534) (lf 34636696870935)) (node (lf 1548473) (lf 7600959370658021179432) (lf 1548473) (lf 1548473)) (node (lf 14832853197) (lf 141297310908438) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099734106334) (lf 1125982378402168844) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 128104447402121) (lf 1117012562409111619) (lf 9002758795676143108132) (lf 128104447402121)) (node (lf 8560262142083443769540) (lf 9371900848231422787630) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1876133) (lf 141302814277682) (lf 1876133) (lf 1876133)) (node (lf 3440925) (lf 1126035154961088524) (lf 3440925) (lf 3440925))) (node (node (lf 168229171806259) (lf 8043492068447412797464) (lf 9224317884044176670758) (lf 168229171806259)) (node (lf 1728595) (lf 9372081008709192351820) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323012656) (lf 1157562559160598638) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3490121) (lf 1098987168514752526) (lf 3490121) (lf 3490121)))) (node (node (node (lf 47830836387863) (lf 3277179) (lf 1126034055449444372) (lf 47830836387863)) (node (lf 8389107771) (lf 9372026939125384740892) (lf 9224471030620763357266) (lf 8389107771)) (node (lf 5973401685) (lf 17247387662) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979499) (lf 8781541966586139164680) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 270367) (lf 1144001175226966046) (lf 91262820859930) (lf 270367)) (node (lf 11953868503918762827842) (lf 8855220876281263800364) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 6376054815) (lf 91268122460186) (lf 6376054815) (lf 6376054815)) (node (lf 3219847) (lf 1071946878649925644) (lf 3219847) (lf 3219847))) (node (node (lf 1342130966965370924) (lf 6346391609265000529936) (lf 9076680879959936892964) (lf 1342130966965370924)) (node (lf 1495245659191222284) (lf 8043618184630142189620) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 136905372803241) (lf 1044942876494856260) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326247) (lf 1071939182068416526) (lf 3326247) (lf 3326247))) (node (node (lf 1098981675520925860) (lf 9372080980121890029592) (lf 1107993268392067122) (lf 1098981675520925860)) (node (lf 48933972369477) (lf 10805583898) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867093) (lf 1098953083653816328) (lf 68727597867093) (lf 68727597867093)) (node (lf 3293523) (lf 1126034055449444366) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 92369178460297) (lf 3490145) (lf 1107975676205760532) (lf 92369178460297)) (node (lf 3825655861) (lf 8043537106642709839900) (lf 1126034055449444402) (lf 3825655861)) (node (lf 134705007206597) (lf 1044923633363648520) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513076) (lf 1098953083653881864) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 119307280507017) (lf 774698305241579536) (lf 7231871356900223533078) (lf 119307280507017)) (node (lf 4228309023) (lf 7600896314765679738910) (lf 4228309023) (lf 4228309023)) (node (lf 67626206978131) (lf 141298384551956) (lf 67626206978131) (lf 67626206978131)) (node (lf 1144052860663316666) (lf 1744945164) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1324087980348211239) (lf 1116988373153112110) (lf 1071964470836232218) (lf 1324087980348211239)) (node (lf 13826064583) (lf 7600878309163263246382) (lf 13826064583) (lf 13826064583)) (node (lf 1056857) (lf 1157532867380150308) (lf 1056857) (lf 1056857)) (node (lf 3293453) (lf 137447141163020) (lf 3293453) (lf 3293453))) (node (node (lf 131403519221927) (lf 6863008529720864587792) (lf 9076897052742051069988) (lf 131403519221927)) (node (lf 16040730831) (lf 8043681238323460374586) (lf 16040730831) (lf 16040730831)) (node (lf 138554573095116) (lf 1107994367903711265) (lf 138554573095116) (lf 138554573095116)) (node (lf 3326259) (lf 1107975676205760526) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1215997190170869775) (lf 3309935) (lf 134148203626516) (lf 1215997190170869775)) (node (lf 12416524441) (lf 8043591149838238384156) (lf 9224416979728653418564) (lf 12416524441)) (node (lf 65426781003799) (lf 90170758299660) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775538359) (lf 9002749773083725561864) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 51129237069845) (lf 837753098071392280) (lf 7748515298953851863062) (lf 51129237069845)) (node (lf 516145) (lf 9371927861033094037534) (lf 516145) (lf 516145)) (node (lf 1810525) (lf 141303619682324) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 130849265844236) (lf 2089087) (lf 2089087))) (node (node (lf 31338833174537) (lf 1080973869248479299) (lf 1126027458379579418) (lf 31338833174537)) (node (lf 99135754527527676485861384) (lf 7600959373956556062766) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1712289) (lf 1071947978161569825) (lf 1712289) (lf 1712289)) (node (lf 3277079) (lf 1098993765584617484) (lf 3277079) (lf 3277079))) (node (node (lf 11879702697) (lf 9372026932528314974224) (lf 9076680881059448520742) (lf 11879702697)) (node (lf 5436416017) (lf 9150512912042392404040) (lf 5436416017) (lf 5436416017)) (node (lf 13503584176538449985582) (lf 1157559258746617938) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3260741) (lf 135247849472014) (lf 3260741) (lf 3260741)))) (node (node (node (lf 114361021759633) (lf 3277175) (lf 1071972167417741332) (lf 114361021759633)) (node (lf 8254873627) (lf 8043681221830785957916) (lf 9076870049835984470086) (lf 8254873627)) (node (lf 122609976631447) (lf 141303753916428) (lf 122609976631447) (lf 122609976631447)) (node (lf 66528306077753) (lf 1098953083654127624) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 52231030431771) (lf 1144000075715338268) (lf 9076870023447705403414) (lf 52231030431771)) (node (lf 1515697) (lf 7822338313941447966760) (lf 1515697) (lf 1515697)) (node (lf 16980353237) (lf 945844442500841494) (lf 16980353237) (lf 16980353237)) (node (lf 2105473) (lf 115454224056332) (lf 2105473) (lf 2105473))) (node (node (lf 128104447385737) (lf 1144050653250650179) (lf 891802890870865956) (lf 128104447385737)) (node (lf 8560262142083443769480) (lf 8855419035764380090414) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 135250735710258) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 107756703088654) (lf 3490079) (lf 3490079))) (node (node (lf 33538661834789) (lf 7822194189957278826520) (lf 9224416963235979001894) (lf 33538661834789)) (node (lf 1522266157712302146) (lf 9372081009808703979598) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 16175194321) (lf 1157562559563251828) (lf 16175194321) (lf 16175194321)) (node (lf 3457357) (lf 1071972167417741326) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1252047979033067543) (lf 3391869) (lf 82466727739414) (lf 1252047979033067543)) (node (lf 4094009373) (lf 8043537107742221467678) (lf 9224471042715391262824) (lf 4094009373)) (node (lf 8120901717) (lf 115459526115342) (lf 8120901717) (lf 8120901717)) (node (lf 68727732002875) (lf 8560235080896750436360) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1319071) (lf 918826688061136936) (lf 1044926379994693658) (lf 1319071)) (node (lf 117111747322053) (lf 9297969755648862617644) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 8657453082) (lf 14967070935) (lf 14967070935)) (node (lf 3285391) (lf 91262820859916) (lf 3285391) (lf 3285391))) (node (node (lf 1417261) (lf 7895918111459421437968) (lf 8781541981979301953572) (lf 1417261)) (node (lf 14832738501) (lf 8855392017465150701620) (lf 14832738501) (lf 14832738501)) (node (lf 1117024664621449384) (lf 1098986072023400516) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3506473) (lf 3355656206) (lf 3506473) (lf 3506473))) (node (node (lf 30239992635415) (lf 6641539521041959993372) (lf 1071965570347876402) (lf 30239992635415)) (node (lf 64327135158341) (lf 88519812939784) (lf 64327135158341) (lf 64327135158341)) (node (lf 1675407239156768852) (lf 74768535633928) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3424597) (lf 945838390622994452) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 40133852274697) (lf 3473751) (lf 130849265893396) (lf 40133852274697)) (node (lf 93696104730989123407855638) (lf 7600770212876601507868) (lf 1071972167417741362) (lf 93696104730989123407855638)) (node (lf 64327672045637) (lf 725162012505718792) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664576181) (lf 1071931485486956552) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100066162573463) (lf 3539325) (lf 1125982378402201622) (lf 100066162573463)) (node (lf 12685107357) (lf 6862972508620426952734) (lf 9224480056511715786868) (lf 12685107357)) (node (lf 14564384981) (lf 134151224066062) (lf 14564384981) (lf 14564384981)) (node (lf 67627146502203) (lf 8781695088973470040072) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 29140078370853) (lf 1080958476085649452) (lf 107756703334426) (lf 29140078370853)) (node (lf 125358017413317) (lf 9150539918246993887276) (lf 125358017413317) (lf 125358017413317)) (node (lf 17114587351) (lf 141301337702426) (lf 17114587351) (lf 17114587351)) (node (lf 3416479) (lf 1071947978161569804) (lf 3416479) (lf 3416479))) (node (node (lf 11879686309) (lf 7527028265980833103888) (lf 8781596025174830497828) (lf 11879686309)) (node (lf 44535523106831) (lf 8043618185729653817398) (lf 44535523106831) (lf 44535523106831)) (node (lf 909419) (lf 1126007669787672644) (lf 909419) (lf 909419)) (node (lf 3260715) (lf 130849265893390) (lf 3260715) (lf 3260715)))) (node (node (node (lf 24740957921293) (lf 3228003) (lf 945847186716147732) (lf 24740957921293)) (node (lf 8120639541) (lf 8043555121041219354652) (lf 9002902928456405270596) (lf 8120639541)) (node (lf 1098999269653364932) (lf 1157559253780561928) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023543) (lf 747672307484540936) (lf 2023543) (lf 2023543))) (node (node (lf 32437673631771) (lf 918813493921603600) (lf 9002758787979561713686) (lf 32437673631771)) (node (lf 12819325111) (lf 9150422816960100646942) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694811) (lf 108862456250388) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102025499227619420) (lf 127550328258572) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 100067236446375) (lf 900822184887869498) (lf 1044943972181000218) (lf 100067236446375)) (node (lf 48933166964805) (lf 9297978763947629002798) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827025) (lf 1157555957124677668) (lf 1827025) (lf 1827025)) (node (lf 3375377) (lf 1098986069003108364) (lf 3375377) (lf 3375377))) (node (node (lf 130854635831471) (lf 7896044212248988041232) (lf 945847186716246054) (lf 130854635831471)) (node (lf 131406606491847) (lf 8043708259921224646714) (lf 131406606491847) (lf 131406606491847)) (node (lf 1957999) (lf 1126008769299300422) (lf 1957999) (lf 1957999)) (node (lf 3350935) (lf 945847186716147726) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9346855575561) (lf 3457393) (lf 1044942872669356052) (lf 9346855575561)) (node (lf 33539064487963) (lf 8043600157037493141532) (lf 9224471022924181962820) (lf 33539064487963)) (node (lf 103367511432038939215151126) (lf 107762944606220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310421687) (lf 7748380183268449107976) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 85837127663781805736230924) (lf 711654507528044572) (lf 9224254824853300346902) (lf 85837127663781805736230924)) (node (lf 1056817) (lf 9150368779262130241576) (lf 1056817) (lf 1056817)) (node (lf 6241820749) (lf 88520752578582) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186634616894) (lf 738672804676943884) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 97318121824421) (lf 963883575726948419) (lf 1126035154961088538) (lf 97318121824421)) (node (lf 114912455614601) (lf 7822347324439237607470) (lf 114912455614601) (lf 114912455614601)) (node (lf 1982692) (lf 1125991177113255974) (lf 1982692) (lf 1982692)) (node (lf 3473689) (lf 1108013059601661964) (lf 3473689) (lf 3473689))) (node (node (lf 16174686381) (lf 6862891440528599253016) (lf 9002902911963730853926) (lf 16174686381)) (node (lf 14027448465) (lf 9371900862525073948744) (lf 14027448465) (lf 14027448465)) (node (lf 139654084813006) (lf 1157559260223012968) (lf 139654084813006) (lf 139654084813006)) (node (lf 3227975) (lf 1071964470836232206) (lf 3227975) (lf 3227975)))) (node (node (node (lf 46732801155093) (lf 3449251) (lf 1099005860212703252) (lf 46732801155093)) (node (lf 137451705696443) (lf 8043735265026314502172) (lf 8781695129655400267858) (lf 137451705696443)) (node (lf 122609976533143) (lf 88520752545806) (lf 122609976533143) (lf 122609976533143)) (node (lf 113643749955257345633878072) (lf 8560172030501967134728) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 86441664369572614550765582) (lf 918821190502998046) (lf 891802890870751258) (lf 86441664369572614550765582)) (node (lf 2105505) (lf 8855401018067335692328) (lf 2105505) (lf 2105505)) (node (lf 1826911) (lf 1157559254720086038) (lf 1826911) (lf 1826911)) (node (lf 2105599) (lf 137447140966412) (lf 2105599) (lf 2105599))) (node (node (lf 8560118009301034123400) (lf 8043465042451602014224) (lf 1107975676205875236) (lf 8560118009301034123400)) (node (lf 1794255) (lf 9298239972726016966702) (lf 1794255) (lf 1794255)) (node (lf 1621361844068098120) (lf 891820489163980868) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3309861) (lf 135247849226254) (lf 3309861) (lf 3309861))) (node (node (lf 33538661720085) (lf 9297969744653746339864) (lf 9224471006431507546150) (lf 33538661720085)) (node (lf 133605361377491) (lf 9150666042126304673878) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 74768132964360) (lf 16846332147) (lf 16846332147)) (node (lf 3457359) (lf 1099005860212703246) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1188989885655154697) (lf 3391835) (lf 747687700647411732) (lf 1188989885655154697)) (node (lf 135802102669463) (lf 8855148809891132719132) (lf 1099005860212703282) (lf 135802102669463)) (node (lf 102762974726248130400632852) (lf 88519813251080) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028021) (lf 74768535683080) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117659959279767) (lf 3473791) (lf 7305649325995941199894) (lf 117659959279767)) (node (lf 12684992669) (lf 7527082316872943042590) (lf 12684992669) (lf 12684992669)) (node (lf 14564368585) (lf 141304022384654) (lf 14564368585) (lf 14564368585)) (node (lf 140204713140467) (lf 9003083039456151584776) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 160532187676709) (lf 837765192699297838) (lf 130849266090010) (lf 160532187676709)) (node (lf 47834058006599) (lf 6862999539014284247086) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587295) (lf 134151224066074) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 107756703334412) (lf 3547567) (lf 3547567))) (node (node (lf 3288719375) (lf 6715398548333900709904) (lf 8781695104366632828964) (lf 3288719375)) (node (lf 61029271330831) (lf 7896125297933001785398) (lf 61029271330831) (lf 61029271330831)) (node (lf 16175112365) (lf 1044943976006484038) (lf 16175112365) (lf 16175112365)) (node (lf 3506477) (lf 747687700647411726) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1206988891270283277) (lf 3178857) (lf 1107976775717404692) (lf 1206988891270283277)) (node (lf 12416639157) (lf 8043564128240474112028) (lf 8781596042767016542276) (lf 12416639157)) (node (lf 65426915254355) (lf 17247092748) (lf 65426915254355) (lf 65426915254355)) (node (lf 69826975031351) (lf 1107960283042889736) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1270046982769180699) (lf 1080943082922860560) (lf 891795194289471510) (lf 1270046982769180699)) (node (lf 12819292335) (lf 8043699237328807100446) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139091) (lf 141301337702420) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025498824769596) (lf 137447140868108) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12215238823) (lf 963872580610580538) (lf 1126008766681628698) (lf 12215238823)) (node (lf 44535120437257) (lf 7822257252446690033710) (lf 44535120437257) (lf 44535120437257)) (node (lf 1810641) (lf 1125990077601628196) (lf 1810641) (lf 1810641)) (node (lf 3490065) (lf 1044943972181000204) (lf 3490065) (lf 3490065))) (node (node (lf 3288719377) (lf 8043681215233716191248) (lf 1107976775717503014) (lf 3288719377)) (node (lf 5436465225) (lf 9298140900131284402234) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574799) (lf 1044950570928767058) (lf 69826572574799) (lf 69826572574799)) (node (lf 3473729) (lf 1125991174495322126) (lf 3473729) (lf 3473729)))) (node (node (node (lf 44531361882121) (lf 3178869) (lf 1126007667169984532) (lf 44531361882121)) (node (lf 4228341811) (lf 7600896313666168111132) (lf 9002956972751445442630) (lf 4228341811)) (node (lf 135804250415315) (lf 115459526115340) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050661371822262) (lf 9076545756577952743432) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 120958896832669) (lf 837755297094647836) (lf 8781596017478249103382) (lf 120958896832669)) (node (lf 1564849) (lf 9371765736944066543656) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 747680010172940310) (lf 6241755165) (lf 6241755165)) (node (lf 140204578889919) (lf 1071939182068416524) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 97318121824393) (lf 963886874261880899) (lf 7748380198661611896868) (lf 97318121824393)) (node (lf 114912455598217) (lf 8855392014166615818286) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 108862456250418) (lf 15638241445) (lf 15638241445)) (node (lf 3277083) (lf 1126030756914511884) (lf 3277083) (lf 3277083))) (node (node (lf 32439284441139) (lf 6862900447727854010392) (lf 8781596026274342125606) (lf 32439284441139)) (node (lf 16174948553) (lf 9372026963314640552008) (lf 16174948553) (lf 16174948553)) (node (lf 139654017433774) (lf 1157562558757945448) (lf 139654017433774) (lf 139654017433774)) (node (lf 3375433) (lf 945864778902454286) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1243039680132513813) (lf 3187075) (lf 1108016358136594452) (lf 1243039680132513813)) (node (lf 4094124085) (lf 9150566931048665137180) (lf 9003083080138081812562) (lf 4094124085)) (node (lf 9076798002144061571222) (lf 91270269943822) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302006923448) (lf 9224254817156718952456) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 122058542678175) (lf 981871586225709086) (lf 1098968476816801818) (lf 122058542678175)) (node (lf 680003) (lf 9372062974519473537064) (lf 680003) (lf 680003)) (node (lf 6376087583) (lf 90170758299674) (lf 6376087583) (lf 6376087583)) (node (lf 3162371) (lf 891802890870751244) (lf 3162371) (lf 3162371))) (node (node (lf 7181131821) (lf 6862891436130552741904) (lf 8560172045895129923620) (lf 7181131821)) (node (lf 51132458639373) (lf 9371765743541136310324) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835899561) (lf 945863684692525124) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227943) (lf 82466727706638) (lf 3227943) (lf 3227943))) (node (node (lf 134153036562613) (lf 9297996766251510611992) (lf 1044942872669356082) (lf 134153036562613)) (node (lf 133055538430163) (lf 9372081032898448162936) (lf 133055538430163) (lf 133055538430163)) (node (lf 16846315731) (lf 945830694041518088) (lf 16846315731) (lf 16846315731)) (node (lf 3195219) (lf 1108016358136594446) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 110511187435657) (lf 3408225) (lf 1044925280483049492) (lf 110511187435657)) (node (lf 855785096552431766) (lf 6641584557038233780252) (lf 1108016358136594482) (lf 855785096552431766)) (node (lf 134705007206611) (lf 891801246032773128) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664461525) (lf 882780298318872584) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 84628054252200188107210772) (lf 702640711203520528) (lf 9076536757075279380502) (lf 84628054252200188107210772)) (node (lf 4228341815) (lf 8043600158137004769310) (lf 4228341815) (lf 4228341815)) (node (lf 14564270233) (lf 90170758299668) (lf 14564270233) (lf 14564270233)) (node (lf 140204578660539) (lf 9224470989938833129480) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 125356406571173) (lf 963865983540813870) (lf 891820483057057818) (lf 125356406571173)) (node (lf 1468220762757849154) (lf 9371756733043346669614) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 761945) (lf 141304022384666) (lf 761945) (lf 761945)) (node (lf 3293449) (lf 130849266089996) (lf 3293449) (lf 3293449))) (node (node (lf 7449468943) (lf 6862999522521609830416) (lf 9003083054849314373668) (lf 7449468943)) (node (lf 100949364644900102929432590) (lf 9372026953419035902006) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980418765) (lf 1157555959406379078) (lf 16980418765) (lf 16980418765)) (node (lf 3227955) (lf 945846087204503566) (lf 3227955) (lf 3227955)))) (node (node (node (lf 43432789811215) (lf 3211631) (lf 115454224252948) (lf 43432789811215)) (node (lf 12416622761) (lf 6862999529118679597084) (lf 8781695121958818873412) (lf 12416622761)) (node (lf 52232641470487) (lf 88520752545804) (lf 52232641470487) (lf 52232641470487)) (node (lf 1684415537855774774) (lf 7305649318299359805448) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1286173) (lf 711652308504789016) (lf 1098960780235522070) (lf 1286173)) (node (lf 17114325167) (lf 8855419026968287068190) (lf 17114325167) (lf 17114325167)) (node (lf 16846151899) (lf 134148203487252) (lf 16846151899) (lf 16846151899)) (node (lf 16980598973) (lf 107756703088652) (lf 16980598973) (lf 16980598973))) (node (node (lf 57727112241189) (lf 1144016568389754938) (lf 1126015363751493658) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 9150422825756193669166) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2105561) (lf 1157533967026012198) (lf 2105561) (lf 2105561)) (node (lf 3293461) (lf 1126008766681628684) (lf 3293461) (lf 3293461))) (node (node (lf 7583703081) (lf 9150539902853831098384) (lf 8560172046994641551398) (lf 7583703081)) (node (lf 7583965261) (lf 9372062984415078187066) (lf 7583965261) (lf 7583965261)) (node (lf 69826438094895) (lf 1098993765584617505) (lf 69826438094895) (lf 69826438094895)) (node (lf 3178821) (lf 127550328553486) (lf 3178821) (lf 3178821)))) (node (node (node (lf 82209907429036952849055752) (lf 3162487) (lf 1098987168514752532) (lf 82209907429036952849055752)) (node (lf 3959840795) (lf 9150422815860589019164) (lf 9003056051943247773766) (lf 3959840795)) (node (lf 135804250415255) (lf 134151224066060) (lf 135804250415255) (lf 135804250415255)) (node (lf 2039929) (lf 945830694041829384) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915351) (lf 963856087936163868) (lf 8781695096670051434518) (lf 52228882915351)) (node (lf 1548465) (lf 7822320299542938452008) (lf 1548465) (lf 1548465)) (node (lf 16980353243) (lf 882794047717539862) (lf 16980353243) (lf 16980353243)) (node (lf 9445881521099733975230) (lf 3355656204) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 97318121808009) (lf 1144034160575987779) (lf 9076545771971115532324) (lf 97318121808009)) (node (lf 7969930299079227113608) (lf 9150548926545760272430) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547845) (lf 141303216980018) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 1744994318) (lf 3473693) (lf 3473693))) (node (node (lf 1482805) (lf 6420223625954293252120) (lf 8781695105466144456742) (lf 1482805)) (node (lf 50033618231379) (lf 9150666037728258162766) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991730552880) (lf 1157560360539963508) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3539273) (lf 1107994367903711246) (lf 3539273) (lf 3539273)))) (node (node (node (lf 47832447000599) (lf 3309947) (lf 1126035154961088532) (lf 47832447000599)) (node (lf 4094074925) (lf 9372062967922403770396) (lf 9224480037820018114642) (lf 4094074925)) (node (lf 5973401673) (lf 107762944606222) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979483) (lf 9002902895471056437256) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270365) (lf 774711499381112872) (lf 882796790993436698) (lf 270365)) (node (lf 1459208065542299714) (lf 9371729710346070769708) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 8523604047) (lf 141298384551962) (lf 8523604047) (lf 8523604047)) (node (lf 3227907) (lf 1098968476816801804) (lf 3227907) (lf 3227907))) (node (node (lf 163834346455084) (lf 6862900443329807499280) (lf 9224254832549881741348) (lf 163834346455084)) (node (lf 12249052440094493409292) (lf 7822338320538517733428) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 132506789159081) (lf 1157552660737228868) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375401) (lf 1107967979624251406) (lf 3375401) (lf 3375401))) (node (node (lf 1499191) (lf 6198817663272125448220) (lf 1126007667169984562) (lf 1499191)) (node (lf 64327403610195) (lf 141302814277665) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867061) (lf 1107960283042775048) (lf 68727597867061) (lf 68727597867061)) (node (lf 3342675) (lf 1126035154961088526) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 109961364504713) (lf 3514795) (lf 1125990074983677972) (lf 109961364504713)) (node (lf 3825655849) (lf 9371702679952213475356) (lf 1126035154961088562) (lf 3825655849)) (node (lf 9003002018649834406084) (lf 1157552656710696968) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298276040563618382004) (lf 1107960283042840584) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 119309428007063) (lf 783705504496336912) (lf 7305658333195195957270) (lf 119309428007063)) (node (lf 8523341879) (lf 7822257243650597011486) (lf 8523341879) (lf 8523341879)) (node (lf 51133398278171) (lf 10804936724) (lf 51133398278171) (lf 51133398278171)) (node (lf 1135045111048782010) (lf 3355557900) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 161631296618535) (lf 1135002771931029550) (lf 1098986069003108378) (lf 161631296618535)) (node (lf 14362935495) (lf 7822239238048180518958) (lf 14362935495) (lf 14362935495)) (node (lf 1056849) (lf 1157533966891794468) (lf 1056849) (lf 1056849)) (node (lf 3211535) (lf 891820483057057804) (lf 3211535) (lf 3211535))) (node (node (lf 131404458746023) (lf 7896026197850478526480) (lf 9224471005331995918372) (lf 131404458746023)) (node (lf 131405666967751) (lf 9298059835337991585850) (lf 131405666967751) (lf 131405666967751)) (node (lf 138554573095084) (lf 1107994370789785670) (lf 138554573095084) (lf 138554573095084)) (node (lf 3359031) (lf 1125990074983677966) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1216014782356914191) (lf 3342703) (lf 135247849472020) (lf 1216014782356914191)) (node (lf 16711622825) (lf 9150395794262824747036) (lf 9003083072441500418116) (lf 16711622825)) (node (lf 65427317907479) (lf 141298250317836) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204444672215) (lf 9076536749378697986056) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 33537051025421) (lf 927825091357073432) (lf 8560172038198548529174) (lf 33537051025421)) (node (lf 499769) (lf 9372026940224896368670) (lf 499769) (lf 499769)) (node (lf 6241869909) (lf 135250735710228) (lf 6241869909) (lf 6241869909)) (node (lf 69827243729007) (lf 134148203380748) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 57727112241161) (lf 1144024264971190339) (lf 1099009158747635738) (lf 57727112241161)) (node (lf 114912455614661) (lf 8855337970971087274030) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445732885817342951584) (lf 1071947979437228070) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326231) (lf 1108000964973576204) (lf 3326231) (lf 3326231))) (node (node (lf 11879702673) (lf 9372080975723843518480) (lf 9224254833649393369126) (lf 11879702673)) (node (lf 7583965201) (lf 9371873840927309676616) (lf 7583965201) (lf 7583965201)) (node (lf 140203907735759) (lf 1108000967859552338) (lf 140203907735759) (lf 140203907735759)) (node (lf 3293509) (lf 137447141163022) (lf 3293509) (lf 3293509)))) (node (node (node (lf 936845490254913672) (lf 3309943) (lf 1098993765584617492) (lf 936845490254913672)) (node (lf 94905178124558541550665754) (lf 7822338307344378200092) (lf 9224444002425929318470) (lf 94905178124558541550665754)) (node (lf 135804116164807) (lf 137449758998540) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950943320) (lf 1107960283043086344) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 34636696838159) (lf 774706001822973982) (lf 9224443976037650251798) (lf 34636696838159)) (node (lf 1515681) (lf 8855364989270316662824) (lf 1515681) (lf 1515681)) (node (lf 14832803997) (lf 1157540563022135318) (lf 14832803997) (lf 14832803997)) (node (lf 1056895) (lf 127550328356876) (lf 1056895) (lf 1056895))) (node (node (lf 6789194545579406164104) (lf 5756068777307456864272) (lf 945846087204618276) (lf 6789194545579406164104)) (node (lf 8560262142083443753096) (lf 9150566940944269787182) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642313) (lf 141303753916466) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178789) (lf 108856348934158) (lf 3178789) (lf 3178789))) (node (node (lf 33538661834773) (lf 6862972505321892069400) (lf 9003083055948826001446) (lf 33538661834773)) (node (lf 1522266157846519874) (lf 9150548947436481200212) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 16175194289) (lf 1126035154961088545) (lf 16175194289) (lf 16175194289)) (node (lf 3490125) (lf 1098993765584617486) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1252047979033116695) (lf 3416479) (lf 882787994900316182) (lf 1252047979033116695)) (node (lf 8389107757) (lf 6862963501421172195358) (lf 9224480049914646020200) (lf 8389107757)) (node (lf 5973385241) (lf 141301337702414) (lf 5973385241) (lf 5973385241)) (node (lf 68727731871803) (lf 8781596009781667708936) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319069) (lf 1144006672785104936) (lf 1071947978161569818) (lf 1319069)) (node (lf 125908377215173) (lf 7527109346167288709164) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967070927) (lf 17247387674) (lf 14967070927) (lf 14967070927)) (node (lf 3293443) (lf 882796790993436684) (lf 3293443) (lf 3293443))) (node (node (lf 3288702989) (lf 8043492064049366286352) (lf 9002902910864219226148) (lf 3288702989)) (node (lf 1679557) (lf 9150539922645040398388) (lf 1679557) (lf 1679557)) (node (lf 1080992018976014504) (lf 1157559257807093828) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3522857) (lf 107756703137806) (lf 3522857) (lf 3522857))) (node (node (lf 65424633258023) (lf 6715326497336932417564) (lf 1098987168514752562) (lf 65424633258023)) (node (lf 46734814781461) (lf 141296371073032) (lf 46734814781461) (lf 46734814781461)) (node (lf 1675405039931916340) (lf 74770146246664) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3473749) (lf 1098960780235292692) (lf 3473749) (lf 3473749)))))))
set_option maxRecDepth 524288 in
private def p34836 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x146c2a985490aa2371c2fa84291729146e37386eb17321bb437485370a62167428d870708fa12045ca8b8d05fa10824d0c1b9077e176243ec27b0d5d1c1e28d86e70a620b9c16d89a126e6292437386eb17321bb45cb86e917361b7429b82e705c2134414086af0ef621f4161822b045a1c1c56789e9108602942ec801b07762e324d0c6e70dd62e643748b9b0a6e14c42f985f526051dee14084d10cce1abc431870990fe21f228dc51b020a4bea28dc9a10dce1bb45cb8b6f159e06dc3758b990456292436e853705ce0b843bd86670a3612142ec89e9108a029438480030ef205124d0c6ed0dd2167437386eb17322e6c29b85310be617d45ca837f08511dee37386ed172e06dc3758b990456292436e853b05ce0b9443288690e121c2c422877b0bb205141df800300c226825c4c7670f7f204c3df4b6f8dda1ba42cf86e70dd62e645cd82e105b60b4c9b785470bde4cec5b785f726f24df2524ca4917124dc62a8936f8bd2151a5c4ca490dce1bb45cb86eb1732158456786e917360b849b8859f26762dbc2fb854726de17bc9bc8b88a6e31b9c3758b990dd22e6c17082db0aaa07b45b785f71ab64dc46954a498dce1bb45cb86eb1732157c5c686e926fe4e242cf859d270a0bf437486e717361bac5cc8b950bea29229c2c6e70dda2e5c3758b990ac22b3c17082db270a4e2e08881f4a7134dfc37386eb17321ba45cd85370a62154c20f8b950bea36f49c08d7ea70f1c3c3a553858dce1bac5cc86e917362dbc2fb8dbd0a6e14c420f8d7f172a4e061ff8cbca6ff1bb437485510b3e4e049bf5383822205829bfc5370a62108437386eb17321bb45cb8561159e1ba417082db26fd4e0637686e90aa216742cf86e7172e1bac5cc855f171a158456782e105b60bf49bfc625022207aa9bec26317114dee055867f1a2d4de66ee82591ab51ede2a187b726ef21bc41152fb8dd21bb417282db25f5292637382db0a620b9c0678a4918b232f405c8d10a6eb14c417382db019d4dce0678a48a6e3078465e536f85b60b4c9b6c5ef04c54dae37686e90b391fce1ef86fb80021fcc41d86fa8ddf000400987110ddd4da608f80110ed61c464378710a6cf1db4091536583fa1bd29b1c46106414d860f4810ea6bf0aac0774a298aea19c213fc27f04ea09c4514427f944609fc52c535d859219949a387aca6b30f249ac5345a68a031a9adc2d30a5203ba40ec81d0a414d6617e8356a6af123c2115355878613fc9a7853f06c24d4e247830aa6a3311c62482e8a69f134c26a830a8f571eac164534d8b0e4a6e2a1929b02ed4d2e3878820a693049410b53478e1221929a2c5210ea621fc40b440d8a42103440ec8170ff721fc3fd470d8e1a207429047df84fe13340c283770f1e207c3ef48899116222239dc8710e754d0e24a866e8e9b216c3a64d1b9a3a346c17453418a9a0c2261fc5790ce130f60e1828b022230fc61e82e8a67f070c1458111031534be6978d3105d14cf62f58546a677044414581eca67315242a340e981fa03a299bc2fd06bd327664d8c9d05d14cd61538260a6671d3c998c83b0f0d028e080849701454cbe08080a2a65b03f415580e8a657010c3b7932990b61c82365c6df09e61b2a21bc43708621482993c6cd0ca94c9636f86caa64721fc3a953218dca175c98fc2c9108e21243d7531d8fe24c6e42d8872a63315642a348039116200a3f1c88b0fc52fb63b6811e904b20942a1473d8ee21a1e41d873c8d0314ec17382e500b919ee37486e70cf619f4341868717d919ee37486e70d022ec433d8bb88d031a0433a8bae8f97204c3e55317832205ea98ad2c90ed54c4e37b874c97cf1bb43758be68e0b1c143c547758e0a1dd238fc8710e3d4c46230808e8deb1bd4091530f8f96204c3b946fd8f321bf4986c6fb00012f9e2b1856517cd4c2e37686e70b8d1f163e288710fdd4c26130869ca60f0bec378c7b70de24c163778000a607108c5ca47859b6a0bbc6e886eb0dce14dc298841f1af20ff41ed8b930c522e5237cc78502161be43b147698e0a1da2980c58725494bfe2a98546a5fb1bb437492e4a5f7062c2cf43dd85de0f7297cd2c90f014a462c39290a5ef4af43f652b180024ac4087473390de1cca97ac0b901654bce17785f70bea074c97083dca5e3204c3fa48299052150a977c2ef0bf64bb62a183dd105320a4975c83b0fe54ba62158320a5cf064c0bb476d8a861db44388824a5cb0dfc2ce52e385de0f7c0ea92e18fea204c3cd52df8332048a96ec13702414b6e0ff92c58a864b140ea46f58eda1bd43ca81d4a5b302e403752d7a52a1e5296ac1d10f2a4b4e37a876d02414b460fe8ce8a59f07fc0ea52cd9052150a965c793259321bc3af52c783c6074a962c829258720ec3cc46f790b61bda960c62f16d54afe37b8000a57b21bc3db52bb8dd61b9c22f864ca573095c0ea52b782464aae955876c8e03150c41586ff8e021bfc00052b5821a4ace00092b18ebe21bc37752af862e4ab63e292ab8dea1bce3798000a5532094953c8710f894a962a1929b02f54a8e42d8784a5431be4413c8270a854a7e23083f0a5234a4494ec54325371e1442d8826a533048c94bc783252b21c43b652938326161c0bd5291832605ea947c1931b890f6617783d8a51b0eec0db85630bad4a2e17282e1024a0582944c31906a9) (ReplayFast.packedGroup 6 0x5c2ae86dd0cce21ac40f874901f20ec40388099044614ec29882e505b6032c17e80cf00c229e44df93b5000a2e14578933f276d032e37486e70dba17cc00b855d05ce0b8429b80a513ea1bac5f783b100e2345c29882db17ca01940658a788763088c37486e70dd62fbc2f982e705c214dc05289f5045a005c2ae86dd090a199c4328867108a1544236834319ee10fc18c8bdd137a0ec42a89385002e157437486e70dba0b8416d81eb02222c340d985d8887f1b9c37482e705c214dc05289f50dd610fa236c2230dd21b9c17382e10a6e02944fa853b06ae4c7c29b852908da1bac373843f887e1794326443f8dd21b9c17082d314e5088e37580170aa20206376857a802f0b9c29882db0196005c29d8537010203341aa40818dce1ba453c86eb17de26f45e9855f1885005e37386e914f203dc2f986eb17de26f436e82e70a6e0b84178931f002e2f4c1dd855f090232cc6d8843f00062b3c19e82bb0586088c115822d0f9e1f543e88b9b15e227d4445881f10ce0054050875b10d61cac4df80710106020432f805717d22b0405c843501c510fe4de86e90dce1bac5f7855f05ce14ec29b82e505c2029460f89f5000e01844df40178dce1ba453c853b0a6e005c066835c802f1ba437386eb17de005c21bc22b045a2bc400d89f4802f0d14001931f0be61ba437386eb17de26f436e85370a52005c4fa8485086e15845788019137e06e41df86610cc6189c2358be9087e2f5417e8be500ca32bc9de8ca8887f03dc267802900ae1cc439687b5109220843a38521087e0262330c9bd077e06e437486e70dd62fbc24280f710ca21ac433881f0e561d2402b809b005201945ea82fd17c910de37486e70dd62fbc00b89f5090a0d14001931f01ee17cc4de86dd0a6e14a46598db10cce0194432886b17ca219c40f82fd10321d245ea8099076e133c038843708da2fa200bc34500064c7c07b85510be61ba437386eb17de26f436e8017003626fc57881b9077e15846d88d91277a372433085e510ca186c43382fd0e562f540148056a77b1ba437385370a52189c21c846b17d12b3e1dd855f09022b3a539c21b14e62e6a9d8c5e5274b152c2a3539b937a1ba4373853b0a6e0b94170816906ba2bc49ccd39b17a5342e26893a51a161aba9bdc46101114c861a28306a63f155c9d84a738dd21b9c9cc8a7317d1345e07c822d090a025c9d686669a1722143acc81f0eb133fe2f2854699ef1bb4375857c94e701dc6744a5b8aa2151a50ac5570a8d262e4c58a7314b602b450a498b93162aac0548bb09887314c68580b9196530ee2f4929e95db2bb412e82571ac52bb668b825919fd033637686e9019a2bb2575c56104562b4e98f85d894cb0d14010498b8156029c55e412782224e12066c6ed0dd214ec29b82e505b60b4c0c5855125fa16741b1930b034e03349b9831d0256052c1af40cd8a620b6c17380cd05a60b9413086ed0dd215442ce83650dce1a741b1930b034e28d410b851b024e046c6a0819718e1049e2a892fd270a14ec17282e700ba1b9c99f8127131528d63738c3b1469287e12e8178824f0b9416982db0dda1ba42a8859d06c64c2c0d386e706ca098434e933f024e04ac10b41278a3626f40dc83bf01f614c416d82e7019a0b9417082d3034e049c50f8a6518762b4c67b80b919392b4e37486e70236064c5758af115a619fc6ea4c3b8dd21b9c5b68b6326f62cea53bc0ab1a2d29963738c2f1886318461d819104ba2cea50fc9bd0dd61ba43738a7714f2296c50f8a65146a088c13a82970ac216cc99053bb9a7637240ff8d54a7730d1400f53b78dda1ba42d14c138ab60c224dec9bd18254ed611380f7090a018c04b53b381f2134403193a48ea703e43a953b18dd61ba420c85e90c351eb616480990f5a1d164338744a75f07ac9c2535b8f5a0b22635c54d0af52fae07c809b00ae2f663a288670e551e8e2a7857a8e1f1c3c3d14abf832e35023cfc88b0f3d29d617382e10a6e02824dec6ed0dce14ec29882e705ca0b6c1b2836317d60174066935b17b226f453a8abf006e02a463553ad90d64eae40f8748a7534e9c69b8329251f4a3c69d4d379a6e064c6cb53a79af2064c69a539b8ac64e6a9d2c281018d21f62fb887ca72f089c3334b6fa72e2dbc6b5832d1aed2f3e37686e915db15442cf4adb8dda1b9c56d855f15d92b6e37686e715b62f3a9d1c52127431d1443388188e171c2c396475381361d4c063485990e221629cfd2e103a1085e37586e705c20b4c10b82190bca11a4326539796de0cd49cb4aed8aca2bb29cec55902292b6e2b08adaa737002460f53998dd61ba43738bef0c5a2fa29cbc32b1b214b466af92d11a894e5637686eb0a7614dc1ab857aa7270d4c183539185f64e3e5c4810ca71b1c3c3985389a552150a9c2c6eb0dd214dc298861d0c3e17a4210537f8a760b9c172801900c14df64348666a6e7153c37686eb029a15f2981c1ff0a35306e3db82fa9047208c2a14c138dd21bb460985550b39304e37486ed172e168a3a9c75310fe1d0a5ccc70b108d2e5e17282db03152e5637686eb0afa006c2bd4b8d8dda1bac6e38d2b02ba160a5b7cc1b18260ca460f4acf8cce0cf4434862590921f4a30fc6250a8a187a524c33d05e210a24f4c70f0efd1c1e95e87c28a371b9c3758b990dd22e6c29b85311492)) (q (ReplayFast.packedGroup 6 0xd140b440e18dda1bac1a18c6a802f005c06580e11911032e0618081019608ac1a58343002e1ba437382e70a6e14c417082db03ea02942e68429170a27d40788cbc8457032c0618081002e1ba437386eb17de26f429b853105ca0b8416d81f504562e142b08af102d20d1400d8437085227d4078c06717c9032e06186e90dce1bac5f789bd17a6157c06580f10457005c6e38d250dd21b9c17082db0cbd03c64de86e90dce2f4c1dd86eb17de1204040830d0abe0cec3ea881f10d6030c00b86ed0dba0b8416d857b0a9a07d42e693971709032e37486e717a60b9c29d82e50006017c4df80470195030e37486e705ce14ec172822b0102005c37486e70dd62fbc4de82e70a6e14c416d80c3019e29e40788345069610a40708be51b8e32f462c80690ac2009c5c28af102222c32078c6e90dce030c00189bd077e020418686eb17de1b745e9855f09020cec1d887d481c31ba437386eb17de005c29b853108522f9417082db0bf207bc5c240df8bda4aea065c6e70dd20b9c1708537014a27d400b86eb17de26f400380cb184e11b460240c38dce1ba417382e10a6e02944fa8105002e26f429882db019e037c53c806500c62f945c284290ab6030c0138029161a2f5408882fd15e233dc9cc40c385e21ba437386eb17de26f417082d317fe032c0028bd315e20bf461e93b681031ba437382e70a7614dc29882e505c20b6c061805f137e038405280cf13ea29e406f8065080e2f942ad808126b24daa040c6e70dd214ec17282e70186017c4df86eb17de26f45e9855f0102320460f804718a50206070855b0101038637386e90a760b9417380c300be26fc37686eb0a6e0d5c0708bd30f462dba070d39b0a924e5206fcc35180a011c63240cb890a0efc0dc80fb0abe001c02b833d0e621ed43eb40c38dd21b9c3758bef137a000c065855f0ac22f4c578843f003600644fa89bf01f208b424283bf0812015c5f5872f0e621cb440f87b510921ec4410874701321ba4373852905a60b9c03880f115821b7429882db185e033c06f80e114f20b24061852088131b9c37489bd0dd62fbc065855f17a615845788019137e006c4fa843f00060b9c29882db0ba6052c20485a70e92033c53c802700c62c340888b848e9326f41df86e90dce1bac5f789f5090a08b407c86dd01361d2440f884b0ba9174e4de86e70dd21bac5f780cb0abe2f4c2b08af1003627d42038437802e1ba437382e105b632f40fa8c99170a078c6504407802e1ba437382e70a620b8416d80cf03ea29e40318b8481971ba437386eb17de101c21b8407087e032c1a985d30dce1ba43bf8847109221a43758bef0dba1d6c578801b02ba27d424285cd0ccd1dfe4de86dd0bb11d6e098874b8dda1bac2a4857c8cc3019426587528ba71ba437389bd05ce14ec17286608197101c21f89bd0dd21b9c36e82e70a760b946408d910ba6032c2eb8661877e08ae02e89be8197101c00b8dc7087e000c37486e70dd62fbc17082db108e213442487b50efe032c4fa801b15e208ac0a281050cbf32cc0fa81e91709032e3a3886917ee364437486e70dd62fbc36e85370a5208b424286650132189c2208071019510fe4de86e90dce06dc0dc8af1003226fa203c003002e1ba437386eb17de26f436e8bd30776120420389f5087e371c6408d91196611b419e87d5103e212c2e985d7251a06e45788015137d174e37486e70a7614a42d3838d07522f72236c0170dd21b9c29b853105e2102c236443f8dce1ba420389f50dd62fbc5e98481137a0eec00b86ed0dba0b8416d858302aa057400a81f5137e2e140dc82270812169c2eb857b108e153442485cd26f9102629d852905ca0b4c21f4407881201c437486e70dd62fbc5e98481137a0eec00186ed0dba03e411680990e921d2c40f87b510d61f5c333833d05e2101c2c1815d0b9b005c37486e70dd62fbc29b853105c20b6c0fa8429170a17e45f244078dd21b9c3758bef0dba08b45e984810006102403880f901321d2440f89bd07761d2c3da87d706762084425853b0a523204203852107162f741d485a70ba5101e4de86e90dce2f4c1dd80030dd62fbc240807101f208b404c874b0f6a1f5c19e82f10dba1d2440f886b0cce005c29b8531080e11b2204c6e90dce2f4c001801705ce14a416980f1158229d44fa85cd1b8e32042048ce08b9b1b9c3748a7513ea2f4c00186ed0dd6160c0ae865f0dd21b9c3758bef045a005c4de86dd0a6e14c417082db03ea2e142e68acf197a0bc4033846c8cbf1b9c3748a7513ea14a416982e701e22b045e98003002e2e34665840918d9173637486e70a520b4c17380f1158207a46498c650813038407a86e90dce1bac5f78481137a157c1dd80170dba14dc2988529045a01d45f484710c4e1994432886910d6219c424881f10321f4c3a48521067a026c20482f108db10a45f2443f875206a437486e717ba26f45b685b30dd21b9c5ee86ed16da173401c8c848447207c397406183720efc0294017802e15742a885f30dd21b9c3758bef0dda1b74111806113ea08b4242866710ca219c422843f26fe15f221fc55d137a1ba437386dd134226fa030c01700c215445ca43b1903e212c4d040cb88e22fa2040c6eb0101018629d853704460184066835680c31ba437386eb17de0b9c1708537014a27d4242822d0be6) (ReplayFast.packedGroup 6 0x1be6097812d031a04c437c4c65831a04ba37cc6f902ed310e0c685d10b9521fe1ff887e987f011c95f871b006130f60f18c3583a230be965810e984f042c0bb8131031a04aa611c5e71429307e12b8c0583a605e40eb817d022d2ffe1fe83da97ef1c344484be984022ef2586c24302f52bae2ad830a94630bbc0004a29a5e20f6a4cac6f311174a9c18a487f87b64bdc17d487d8bce4c62438c6bd0c6121be2ea88679732205a42dc2ef1619214624d8a30909f06dc575484981ee4d123e9c3bd0fa5211e2db8994845703e4115483b81ee342a3bdc6e10ef5198623f8660906311fc4234409876a102232fc6e10cbd20be371887c903f1bac514481384624d22408c6eb187d0bee17582fa8ccf1b8c33346658dc61992062c0f70189031e07b80c68d8f1b7c36346c98dbe1b22362c6df0d890bd617582f485f30bac17c42f785d60bda331c6e30cc51aa637086a886230bb4188431585da0c5202bc0fb00ad014e07d80528bb31b942ec409b81f2026a04bc0f9012d025607c8094813303e404c46ab8dc21aaa357c6e10d5d1a9e37086a68d5b1b8435645d58dca1752404c81f10211fa640f88088fab207c3f447a7903e1f523aec81f0eb900063d380008f3b1e9c3ce473f8f4e1cfa39cc7a70e711d4640987508e6f204c39b471d90261c7238bc8130e2d1f9e42487e68fbb21243ee479190921e423c6c8490f19201643388048ffb219c3fe47d190ce1f423d0c8670f41203e43f880e8fb721fc3ed47a590fe1e92406c88b101920ae41d88508e9f20ec3a7473590761cd238dc85b0e35208643888308e2721c4389481b90de213a40cc86f105d150e41585428a43208429048179036148240ac8190a411ec640b85208f5f205429042c98f620b22381c7af05910006381800087b70bbc1ed43df85de0f7a071c0f501c5039607a80e480ab03ec02a431785da0c5a073c0f501cd1866374861897cf1bac9a1477f82061dfa396c1030e59032e08080ca80c303ec03049a18dca26825f2c48f26b12f7607e935e97b708dc99d405b8206016a02cc10300b1017e081805e80bb040c02e40c981fe0322076c0fd01d9178e37685e2814b040405240a182020282338c6eb0ce11b6e37386da8cdf1bac337466d8dd619b2335c6eb0cd503ae07e80ea81df03f407746d98dce1b6236bc6e70dad1b5637386d48d771ba435d435b82060d6a2e6c1010b991de6433877897af07540d581788f670b24290934b0f651ea63d482c88f6b0b243da87b28f3307540bd81aba6621e620d2c1a5059e06aa574c58515d12f5695387608b5716d42d589bc8feb1bac373864f03ee1fd25d2caa1174a00dc4d347f58a8620ac962881315161fd2439c5850d7e21ca061c6e90dce030a5e9cd5703fe374a5e4d32b02450c4e95683128e4b204c3924b4d8dd21b9c5968b4d16962c7433c8b41968235225dec6590c692b563768ad5177a15942b08bba977b1bb43758bd70ac62ef25dfc5f516a92e6e37486e709721a625cac6350f92217641d885c90eb20ec43a4ae195da2b82573cae71ba52b163758ac495ab1bb43758ad495ff36a45ca8de495b336446e484391b612b1e94e9316958b2b1457f8ac70abe2b0a55fc191157d2b3e3758acf15b12e5621c8dc295cf365c21c8db4959f1bac5738be7159d2e36176831295b32b9c5e5856115b12e1617682eb1ad51d7e087854326ee1d7a57acaf5191d1c8637686e70e4120e642d883896bb21bc3af810a90e71a3495088729053129c4144ac58dda1bac5624b5b9a82355c0fe8ce29683358c0fe8cec967b19e437a4aef95de2d046d14aef967a2bba5abcbdb169216c45eb4b419b1a10f466d4b3d8872110466f4ae78dda2b9a590c43b15e12b7e56f8cd125a208046994aef9b8210ec6744ae795ce2f9c5e44adb8dd61b9c4de8adb15de158c5e84b0d8d1a4c741ef4aff8ac2158c5a04ac596ca2b142b28b3e95eb0b4c1708219190a31c46468c750d7e4c0a579c1f725891e2e3c5868d0f4e21e2578c2ed255d2b8637686eb0dce2cb459d8b37166a2c6431585af1ba519f633e8683002d20a641483de8feb1fd41ef4adfa5a207fc1018cd495ab2b7c570855f15a92bbe37586e715b62bba574c6bf0b791d6e37586e70eb62ba4315862916412ba637386eb0eb6146c3168b5a906f21c441b4acf8abe2ba2416c82d0a852a2e342867f002d26562d78995006e2a2a53ccaf50b5e2bca4c6caff144600a44c64a778b5e2d72518ca3114eb16dc2d989bc94631bb451a85af166a28c43428a7694e735040a58c2290d300dc01c8a8890cb150c95483128e432cf45df85b117751bde069804300021bdc390484781ee0194114809a8fa7001c0d8802717d51e8e30286170a8d1dfe0e2805c8eb72c949608b568e9307fc12c81230e634a5c0ba435b87a6073402f435986b214d41ad472f8792135429f45d78dca175a396c3d100b9186630c84dd0d751b76374823b0c1e19b2067c0ff019d197e14086ac8ba715349c945cd810608cc065446d8aa60c1a21fc553061510de2448505078614fa204c47b05e60ce2203c0f704fa009c06343b183c607a481a42e780024c4c057422b845a1214078c5212742025a065c48d0141030e2f5869a8103154c18440178dd21b9c3758bef137a0b9417080810186032c00b80e11902157c2b08bd315e2))) (q (q (ReplayFast.packedGroup 6 0xb6c53a818b02964dcc1af8abf86c60c7253bc12b14eb31c43c24a3596a22d4c2fb8b1090ff065c64448518dda29d44288a771469146e2d78b34824f17942f485e70f0a00c40938dc11b861afc06641278a8a0bc409382e105b64eba093c5450dd21bb42ce85e50bd2179c3c2859f06d600c4a21851b019a049c190842b10fe331435f8cc0824f0bc45ad821705b60b4c13185370a622bd455f8127158a0c643ad8de51abe3304210825907fe2cba5adc1270255146e17882eb02fa2d6c28d9373019a373c35f8dc88a371bb410b851b186a2c8c2d4929a986b2afc57a4bd38b52150a5adc1f7025e4eec0938cf694e709645eb4785a88600c42a286e90dda16742cf94471af22d6c53981191aae0bac1b582e105a630d46e982190f0a36d42f78dd504b2162496d47859af21e141ff8cb48f0b0f546bc82fb17a61ef46ea92eb0bce1e12539cd5706d63504097812b14e6374c61ac0df0bd617946da8dd51ba20ff45e94a739aae0b841698627043605f41b586eb0dd229cc6e885e70bd237546da8bd307e6187c0eb8111186a349a5e9c2fb0f821ef43ce92eb03aa2a2c1ee4a7382fa0dac5398db506c64d8a539c1311a820ff417d8c3d0f72349c410937314e6371419a94128e971d2c6e24b5ba88600c40fb812f1a8207dc37586e717a62d6c2348652a6a34b841ee4b618dd61ba43738b6316be2d84979c67925e54d2e17082d304354b4e085928fa5a61d8269bd2ab02412d760c08b5c98e3065c0c98c709a3f17d46ee4a798dda1b9c53c4c4d83264a6a447cb99111d2c0e0a5812a95ab29d437686eb0dce2d942d78b6a8e4336a46c483291b9d00c6a2186ed0dd20b9416d944728924e9c01885550316168c1b587211b8a349c56a8af7826e04c40958d408e430b6c172818b0a6e14ec1aa86ed0dce1c845828b3f030229e65818a7915ed2cfe17282e105b60b4c6928d1b0652347a582c2e505c20b6c1698c53189a0ca49a84b0394ea1bb43738b030b622c1256acd791b2e37146938c5503020ca49f14031a8924e9c29b853b288e0d54a2186ed0dd2167c2ce817d06d62cfc01887210b0e04ac9d4944a806314dc29d8355170a35e46cb8dc518aa0ca417b8ac515b62b543dd87bf09ee0a8c38d8543006216241d980390d920e543f3888e967f0b6c172818b02fa14dc29d8355170a34dc5b78721277e35e2390c6ed0dce1c8453a8b3f0b5e2d1269bc00302621bac3738d371af2365c6e28a7306520bdc3dc92a7252a208418a81210ada10ac0fb862d0ca6374a69bc14b026234dc69d8587251e4d2a69bc14b026234dc53a85ab28972e1494d5449a88e1bb437586e90a7614dc17282db0a9215ec2cf857d06ae05740c553a78a5214eca2183a89a6f2e149d38d3726994e9e9d393a90652161c69a934ba696047a9d3cb8d0f861f3495e877528920bdc9d35449823e0bdc69a54478aa64bf2a22c7071719510e37686e70b9151062e286daa87f08d4337543d80ba016c0e48022a877137c14380cea87306940d381bd025950de15a80eea86b006c11e80a4a867123c243831a98f331dc63c853e8ad319642b45431864615fa94cd2992525324e32b863495e70634649416b831a05ac579542f88720c5aa16c2af04354d7e12b935ea85710f469954298e121eaaa13c1f7025950960ff812095e72bcc0975423885650861f983eca58305f4960541f870a0c5aa0ec2d705ba07baa0dc20103a95066986874f0161505e14581bb05d131466288c4f05d150566838d0505d1504e32c856ca7af05f49eb8112823b07fc08e541183fe0742a07c17702fa044ca06c131023d502e1a28166a8130ff48165407822a044c0eb817d03a206ac0bb540589260282a01c1d702294ef60ff812102624ef408a54019f620cac6ff53ff88720c529fec3c506394fee0a6812aa7f310ac1ed53f78a9e05741a5857ea7eb0f6c9f9c32308560c7a9f8c42b062d4fbe1a99340a7db080495c53eba566042a9f4c2af034d4f9e25f82faa7cb08d433653e385ee4f865c4810aa7bf05e49eec1ab03a54f6e1a2831ea7b3095c96753d782622fb29eac32905ed4f4e10092c4a7a304fc09053cf8a9a0d0c18353cd8aae106418553cb840607fc7b753c98c4a205a25ac4af096a14fa9e3c41507dd4f168da81911f854f0e20c83eca78317bc1f853bf8de20bda9dec1d703a14ede20083daa76b179c9d253a18e4a1e229cfc20126394e6e1a28308a73308b43d95397867e0c729cac34306394e4e09a810aa70b065c0bb537f832e4a6a9bec6590acd4dde0c8820302454dae39d807ea6bf07fc3cc53598eba0b229a5d29702ed4d26514885ea68b064409153438fce205a99fc343063d4cee9c48314a663078c087532b8a9a151a98ec1e303a14c6619183f306114c4e0c88176a5a30ca418a4bf78c6a18c436f829f17ee1b22965c32d06294b060988112a57707dc957c13102594aa632c85fea54328a42a1528d862a1f163e283da9a67024c03e86872619345e37f879b03a1342e118821a99db07940e84ce98ab6045a671c68f0a8d0a4e2718293019d336e36885c699ab06740a3812a99a317fc40d87929997011c0184cbd83ae074a659c32b062932a61fe8401202132868b983ff203532660a0810a992707dc0974c8d88560e141904c85a5e21d9a63ac40103ca4e7c1ed4c6b83ee) (ReplayFast.packedGroup 6 0x37e06f8dbd0dce1bac326842b0b0e1ba496692eb07be126c34c8ddd0fea356a10bd447002e00c4a2186eb0dce29dc10b83d90c66374c3a580df0c9a36d421583fd07b61fb496492bd05c2042a319c8510b0e18ca428c031002e085ca219447151615241ec82eb0be61bb437586e70a6e14c46e48ad501be193420f8db1108e10ac5aa8b4f14522f4a319ca77288600c400b9447042e0f64175882325924af4170875f0216075c0f18131026e18cc0958d448c6717cc29b853101be107c6a983fd146a0be4191885085c329dca218031002e511c10b83d90dda1ba417282e105b60b4c0be81810b460dac17d8c5d07fa037c62843d98dd61ba43738d791b0a161c06f864d1ae610ac17792cd25d60f7c24d86991b121fd46a6421795161524a23801728861bac37486e70a7614dc2988529042e35e46bb85870cb231e40cb8b6b123a1afc4168d890e0a2b2210bca7715161524a2380170062510c17582171b8a1d2c32c83d9105a1da4085818118a90f662f986eb0dd21b9c29b85310b12375434c84b9093636d420f83fd16a20f640b687670215085e2c382eb10464b3440c885d042e2b5432c8c71025e04ac0fb81310c6616c42b44ad5951615240cb8c80842f2a2c1758a77104e20e441687050a92005c3c282e505b6085c56a818b18a629e60c08a7895ab1ba4373838515d2373c564cb0d0d35085e1758a77104e20e441687050cb22b5410b8ae9159205dc0c08c6095931ba43758b6914ee0bac2f99447002e1bb437385370a621a6425c8361083e168c5a8817d0bf61d7a53bca8b0a92005c3c2944728861ba437382e505c20b6c1698d271a360bac2c38a771a5a20b441387051072349432c8ad518da065c0bd8ae904861a6c6974a8b802e151a53bd4430062005c3c28d270b0e0b8416d944705ca0b4c68d82eb0dd61b9c06f864d1a4610ac1fe92a094eb066408f4a358dd61ba451a43d9a5e21efc1fe83d927e60be21ecc3fd07b11ede3db82f8937b064c08f47858aaa151a3a5d44302622bdc3a5475b8e121ec2340d3f30ad9085e56a86ed0dd61b9c5ab41278c66038642e92cc802f1bb437485450b3a0dfc00b40cd85de50aa00bc017024e1e1429d85370a6214a40cb8c78802f151437486ed0b3a0dfc01880e1025e07dc09581270f0a1bb437485450b3e05f42ce86eb0a6e14c400b80cd1afe1a046c286bf042e36245b485ef083e2f6c5a885fb16291a066bf86e90a6e14c406f85eb0c9235cc20f8d891a9a0c841b08b610cee2d641eb8b52842f03346bf86591aee4dcc6a68c3d1a3903362f385e51b121afc6c240178062038409581270dda1ba42a2859f0dd61b9c00b8b6b042e03346bf42178be617dc5ed8b1681c3049c2a286e90dda167401886eb0dce14dc2988217002e2dac07080df0bca0dfc3ad40e18dd61b9c10b8b6b137a049c01882e505c21a046c280e114ea3722340c217024e151437486ed0b3a0dfc3404a758ac2157c564940b16891d6e6bf841f177d1a0669a82e105a608649818d4c842f049c3c286ed0dd61ba429b853105c20b4c10b85e70bde17ac10c8adb1a6a35346c2841f1afe07fc3408b250bea2c9a10bc1270a8a1ba4376859d00620b84169875b03ee085c53b821901be0c8453a8adb1a6a35346b98d7f06c22d8454586f495b7151497e4a7586fe36223adc1270f0a00c437686eb15b61d6c2348ae1164a2c8c2d78ae3163a362418c80e114ea2c6a3adc1270a8a1ba4376859d0dd61b9c3ad865315bd2b8609387850a8a1ba4376859d006211a45708d491bca07fc6b14ae38f0a049c2a286e90dda1674570c6bf15bf0dfc6c24adb824e1e142a286e90dda167401886eb0dce2b6c06f85e50ca62b7c5768b4115c62d9c5b28ae106fe3532571cb4108561bb437586e90b5e2b8c5b48b4b063215ec5a1855f1a7633840fe8d5495c716bc375867715c62d7c1b08b4895db356c67381fd1a852b8e33b85f515c2354c17783d925e22f4a570c67725e6337c0fe8d3895bf1bb437586e9164a2c8c59385af163a0c642bd8b1b0abe373c6d88dc71aaa19dc9794adb8dda1bac37485370a522b7c5928b2715b61afc3ad8d8908de0f8c98f8d1f0d012b6e56f8de51abe2cf46a24a758abe373a428c6ed0dd62b6c2d88be115c615945e148479b620ff46e34681972216c458f41278dda1ba42a2859d0dce0b6c1698681024e0d84984451b8a364e046de451b87fa102c65741278d0217bc53a81270f0a0b6c16982610a620bc429b841f10a2211c28d8b2c908f211c1fe8d5304ae341a428c6ed0dce2d545a785af168d211e6ad82571a211a0657a8a750a8a1ba4376859d024e0bc43c2859f0062510c37385370a6214a416d82d304c62c445ed868115c2037c20f8aed06c60c843248469025e03b45a6885115aa126c28d9379108e005c2fb8b16908f16ac37686e9108e16bc63f8b6725de2c4a28dc6ed0dce146c59d4aed85b60b4c13186ed0dd61ba418f864926ea2bb45958b0f165e2cd459c8b3714562c6410e85f908f6157c3bd4ae1957e14ec29b8ae102964dcc1af4ae185a60b8410c836305b60b4c1318ae096230b6c57a8545024e0b840f7811490a314c416d864908d20c645a680cf10a12bd62a292fa958b1dcc3df82f694ef19249a584610be129d601885450dd21bb42ce8a7705e2167c29d853705ca)) (q (ReplayFast.packedGroup 6 0x52c5ab4b5ba3f60cac8f74b5989b609aa5abc113051604525aac46901152d4e0a6812c969f193c32a848b0ce12d3628586d89697142ca204b49847a021a5a3c65916272c4c2b64b45892e50d25a1c32905f12d0625c93c0967f0554095453f891214fa59ec235287e19c431e8a5a810b0ac4042850901d92ce6286850f0b9d2cae20582f8964f05342c04b258e721fda591ccc9180e2c6e081810116352c7e05c8cc6963b33cc05c8c9a9637052c00e4b198fee0f6a58bc36b05f5138627086ba962b0f142e181c10bc52c4e3e5883287970f2c2f14b118a1203aa587c4870a0a09aa2b1c5890ac52c36366864c8c5b4a5495383150c5a0482582c1fd1a6d2bfe11a93e50ce218f499c4af78c864f9257ac48707c211ba577c4630bda0fb2408c23f1021087614b821d0f550316268870926461ab412e80c495db141c159864b0dad15c62b8854695cf11a41904acd893219c24ecc9d9159a019450b4ae5897217bc1f74ae38bb62b8415b85c695c3176c2e544d589aa136c1f74adf8bb61682397c71f0e76010c646807e802f005ca0b44b5802e12d229fc0170e5d10de00b843685d3005c9aa426b802e14fa134c01705d107ce13482cb04d507c60f982d503e1290637882f88f431e8455d49e79702279c0328a4095b702a452c4175a58205d256ccb39167619dc5994ad78f7e214a56ac60107ba2b3e978885295934e3c17c4a8b82620452541c2eb0e0129fe15286c894f3298455780a7174529de4fc8a83015629fa51ac82110b215b495d8634945304fc08f488d84ba05ea432c1fd03a121463828178908f4acc9c947c388d208623d0cbaf014e29c2390c2590f311bb638f80408dd74d1c40a453187fa0be2070c0e10a611ba696181d08dcf0dac24d83688d8b4f8417c467d8eda4b7a33dc2ed0e0119769d080428c632a8454a8077139d16ae33b8aaa8ac70964962453b8c4e1b1a29bc14b004514c635f86308a5304dc08f42e58296044a16dc1e90219085e3e38b8c81bf4d440e940c3826e042c98a811e806304c4a014017802e16244284017806219ec29b853b288e037ca248355042e17cc298852905b6005c6e78865083e11ac56c88471781005ea23821701be512433d803105b6158c42880c3070a14dc29d8355002e063437686eb0dce0b944328de50cb2161c5e68bd1191e2e343e187c710324ca42b68043008206dc15284fb077e1b2428dc88f0ba90b9616d88510062005c06f82e5023214dc29d944728920d5410b85f30dda1bac37385310a52107c235851b17822f1c5e28bc315de13cc32c865d0b52158403886c515ae223409287a117160a7c104451b842e17cc28d867a8ac714dc29d83550be61bac2988da91b22368c4328659083e28d46c642db8062005c06f82e50cf6512410b85f3288e1bb437586e70a6e14c42948b6f0e42219420f846b05b636446c68da307fa19645f08be317be158c3178ae51726052c94542dba88e085c06f94490cf600c442880c30e4221942f9838506522b646d8884705a71f1418b40c38a6e14ec1aa930b0186161c6e283291b2d030e98585f30a6e14c429480c310ca107c23585871b6a2b9c51440c38b0e3752018c0df2892511c061885105b60b4c9858589006216ac6ea42db8b121c82169c0df05b60b4c061826310a214dc29d944728920d5437486e714ee19f45d08675173d29de1c280df018619ec6b18da9171a1f0c96492bd07b2085c37686e90b4616740be8555266234c2018c0df10a2030ca2494470b121c8406f80c30cf636a40188dd485cb0b9416981a0946b0ff45e240c385b60b4c0614a2987fa2f02061c26101852146a2380df002e063437686e910a215542cf817d2895214633d944701be2e14a248017031a1bb43748b970b460dac41192bd05ee2c1459f8181289519ee37686e905ca0b6c514867b0316168a33dca2925f61514a238d1d01be005c0c686e90dce31240c08a351b12219434c8d7306c22144985867a946b1624a254a29842e511c06f94491aee35ac29b853b06aa005c0c686ed0dd61ba429482e505a615543c2859f02fa512c2c48d8910ca17ac0d08d7308d6361421c8659159e2f2c0a58b6e90ff196431848658bde2e6a428c017031a1ba437382ef105a1c1497d8545159119ee2c38d788c67034c02142e18b0e05da06fc01701be1bb437383a30b8d085e00b82e505a6085c33d8217070a511c17086331afe0baca248d9b1b8e0ca42c48864842f4c2c10b478b8f1605ea319c01705ca0b4c319930b034d1fd610d812c8c67005c17282d30c6619ee1d181a68c671ba437685510b3a0d8433982db05a6098c33d8bcf02fa511c00b818d28950b86a2380170dda1b9c1708bcf02fa18cc6c487f50bd2179442885c7070a0e8c6d48aff15e12146175818d269a37523facbcf05ca0b6c3a5c785031518ce17282db10fa062a170cddd288e35fc00b818d0dda1ba437382e11ba2171c1c283a32892366c6e38329171a1f0c3e392bd254618cc2d1859d02fa15140b982430d3518cea238d7f07b30dac17b42e18b4e085e00b80df85ca0b4c0d340318b0e0bac43240178dd21b9ca218031002e511c54582170aa237446bf82eb0b0e037c6eb8827254620e41ec82e110fe2b246ee43d9842e2a2c2a880170f0a34aca218dd105ca0b6c0c58a7918b10b861c2887f15d1) (q (ReplayFast.packedGroup 6 0x19b44df49ef9376345429582d90a660b4436c861912c61aec4f78a5915b21a1455e4b378bda117c1f84abd95b219fc5b64a5994b234324f7cd0d13de344c35f8b6314b3065c63449ef9a1e34345fa853905be03cc29e82e30202189c67d825915b227b45d78bb1054606bc2d881930d4a2eac67985e30aba04ac55e881f175926fe07f8d0d17ea03cc0808baf14b227bc5da84c50cb21214684886f0bb62eca4ddcd1519f609644dd89630c32162417182d1137e068259ac1e5192926fe67d8d0f031a31a40bd878725864b1c6778b1b1872011c60549bb831a03f468a85890a560b7c08182d905c60b4408086d90dae17146348cfb04b205ec3c392c31abe26ec2f686450c8e5054190808d174a340c21d8cc69377343c67d8785258e33ba4dcc25919f526ce0f78b74935b06e42ea49ab966a2cdc242886f83720efc437499b890a4e624b3c6bf0c6d258e68a861914b615442f285e919f609644b1817d12ce169461c818119de181c08b496785a20b6416f82e3282a14e407f853306fe30e46808027084232541ff8a5092c70964689858901fa04045eb81f70402021c66346199a2a186467d810301fe040412c896312de4bb44cb461985b203fc68a810312ce26ac080861919f609644b1896f25de26924b3c0ff1a2a040c16c810112e6259c4d489bb0cf226e44cd861925de26ca4cdc1010206259c07f897325da266a4d5c9ab0cfe19dc4d649ab93561a144df52fd9872011c63452fb898619fc25552f782ba044a979c01d18152af6116848526b916ae2d5867f0cf22af22d5c5ab15454bbe0328c94a5db018c64a52db81fe03f408089c108f21214505863f14213796956831094ff4e1c9c68de481bb13ec53f406181ba0efc0dc87b3059202f4060822327560184069809681bb06e406e425583721214116828125b6037606e80db01ae0b2411193ab04a94b6e14084d1077e06e4242822d0f66148406c80d5271a018405c822aa57703f455180ff054a0a744c58641170d37769d5822309064a2a6bcc53901fa08a41128a7d152618544084d1d8a720b7c07e8893110e1b1c313866d0be6183495d463f8a7214ac16f82d10c7e19bc6bc866c8d8719044c546ab845206d400282c91a3a088c6ee45d781fa03fc05386411316040c4bf83bf04e614e416f80f30dba19bc9f28dc715761a742ae85f31bc21aac441888517321c3436185d68c8314e429582df05a219043378d7927c94aee3558abaa517001c1de8de58136377605c80569a3b00140da8d1d0135375e001835c9bab18545334dd3902a20142234dd181fa03fc05680ab0cfe284a6e7c10301fa25dc0dc8aa49b9303f407f8aa70152295a56dc0fd01fe2b6a538c10301fa25dc1df83b3154a16fc54e4a6f81fa03fc08089c70152273a12ac0610172025a126c10301e603fc0808a5314e229bc4b989cd14da093412a86e1045a06e41df87b5109a175255cca6f014e2ae26e3c0a709a22aea4eac0fd01fe04044ea80a713993716039822126b2039a6e1c0fd01fe1a1433c87a09b8303f407f867715b72b6c5544dbd83264d7a6dac439276d36c6640826a9b5310ac6364ca1995232826d1c6fb07b9366e17782eb1cc9365e0c0810a9787358c5e14d9185da0ca499d4d8d81ee03ec0174d898472124c0524d85832e161c2dc4d7f89b2033a6bcd3b50dad35de11d86150ce135ce0e2805e9ad7106c20e826a9ac70c7c1e183209abf179452d4d5b8522355e0dd818a9aab17ac350465d8cba05ea6a9c5e70d621a7a1e2c3c50bc535362f487849a934c3439a92c300de02ac0e9450f8a1e1b5a587c5870a8513561e085ef09aa17bc9e08b0f07dd35161ff83dc9a87117c1904d4183024b6408787350ec9306e1758c1a9a770bbc9764d39868615342bf47c385be03f41688101010e1f0c0444d358d9a171a698c43d25c534b621580889a570c8c09885809a4f047c9878b8c9a4b30bc0e94d2381fa04049bd4d1f8bda195268ec74526b529061758a409a371bf40ea4bfd820604040988005004a2ff2564c06500c62b2260bc3350652305a688c3c7174108de11b822f0259341e2a2828b051a169267bc2eb0dfd339e25383de99c30d2c18e4cdf803a008c1e8877e998b08bc2aa81149983008c00e848907a209aa65ac38d06522e322ebc1b9077e175a5ecc22d090a02645ec8054995f12242354c9b8772131c40a4c8f846206f40928166991b08b43314c898a1e03b2640c48f090e0c7a63fc459064131e632a864f08a619c2638c189030e09a2636c3db18c34bdc17c4c5d8566141c32586da98b30a3430c4c5586fe0c1c57587850b3a16841a0833f09ba18140c4826b0d760e84349836898a71efc4194c4996c24ff42f14c3d863a0c84244835e986b070458a8b6106392f8e245866a97c31c440084bdf842204ba5e8c43b07b52f3e66a8058979b052c1728b0319aa04540cf8537002d2f2e09682af045e005a5e3c55b022914de29b8bc5846604b229bc01d0e5a14da5e1c35f063d2f0615c850f01dd2efe0a6823502592e860df805c973f140434b86d697370adc5a54b978a162e4e15986d697230ab436b4b8b886e1414609848704d514fe18e832109fa14fa5c2c509286d2e063dc82f896df137c0674b6b822e08dc0894b6987ba2b3c9544b67866a0bda5b2c04700212d861e785e296bf) (ReplayFast.packedGroup 6 0x2eac40f87bb0bee4e2c5ba40bf818e1e842688103135204245d5859517460ee401480bf020626a406387a102122eac2ca8ba3005204044f682df05b21d5c9d989b28213134437080bb020626a408089ed01fa2a8c072853905be03cc07f8255077e1eec33892bb0aba2684425884d1732088c3da89b904422b443af88110c822e744c5848309f6205a063c0bb020626a408089ed0b26166c5d58ba30052133c0848757018e09e40318b7484f30b7c16c81ee8213040c4d483bf017f1f741ba40bb81ca040c4d4810113da0afc160827d017e09e405d828116022dd45d785931756181c002810915a217cc5ed4607820626a41df810113da14e402b8beb044611fc242884b17521eec2ec855d1aed04265808b75020626a408089ed12620b7c1718003000a001c5688b9d0dfe04443b38169021215c43038d28946b1abc1dc875a942f06e41df8ad293eb03fc081897314a603940d881b9144e164c4df4605820203fc4e686050c0e299c51e8067193d27c629582d119fe1b5a4d3c5911b81219e1df8867134120061dc80290f621f6c1ba404f81fa03fc0728d5313de1a9c0548619131613b436f810312ee131453785f301e618343078a9f151a11fc0328225009d1a9e07289ef14de354c2f9810301fa03cc07f896f14021864277898b0dbe1a9c306860f14a228dc25f847f044a019c027ccc3094e103c40087fb18624e1c3d8804f01351a9e07e80ff14020a94277810312de29bc29c82df02022b6c6e084c30d4e21ec441888917321b1c36486270b4e19bc2ae89a114aa15d42b989a7143127be6a985f301ca14e416f810301fa03fc08080ab015a25a44e0861913161a14276829b13de284c13a86a910f6220c4448b990d8e1b2431385a70cde15744d08a0f0aea15cc4d389f693df03f408080ff138218343078a0913fa277e0338cc2937f03f407f8a6d014e2ada4d7c0fd01fe039429582d10dae262c29c82df0cde275408181010bb615d42b980251376267c002800b135d26ee07e80ff143a029c53e49ab99fe26aa4dcc0050452015c05f87b4935714e416f866f020626a408089ed0bb615d42b98ad1134f0094002899f985630a435f8c208c3314ac16886188f7703943dd8bac8f43039407e80ff0f41258e14d86c6921714e416f82d90a66019403181ef08462dca3ddc0fd01fe2ae23afc0e501fa03fc5c38a950152290a072c0e518711a9629c8533084507b632c8a3481cb1a940728d531a1e0b7c16c82e305a21eec1b48c6912c61a844cf86cd1a1a069c3c28cfb03da161c0cb8cef03c60604485875e933f14e429582df020614f417182d102022d2c36d867f0746151c3c2812b0aa605a41aa801e92c714e429582df020603f407f82d905c60b4408085ef0bd633eca0a8d1312c6021c663846f040210f45c78a450052267a4b1c2d105b20b7c171941519f6343c07e810103ee086c044842b18ea32523ddc6a501ca354c687836b06fe34044d582fb0f7a4bac3dd896312d71a7c4cb86a092c70b7c07e82d905c60b4408085ef0bd604bca0a821b1a5a0f6a3ddc2d101ca0dfc680836b1aa6343c4d582fb0f7a20ac3dd871b0d4a0b64171896318d2069c4b585c1132e1a7c2a2859f02fa062c6658b1b1815265e2cb8ce292d71a742c885c692c703946a98d0f1a0226ac16889630d46180459a8cfa92c71a7c34e85eb16951a9667980e51aa6343c08182e305a204044b18d090d4a34042a9837f06d20c1c63481a1070a0c8c0c8896b2772007468181311a4d25ae6848cf305be040c1718c0b02ce04fc97e89808d4b26ac4b5836b05f61ee494a810302021a9408f8131027e4bca4b5c2eb06d20e144b582f90f721efc9538b0f171a34341d18d0292d7040c0808323066a007c605496381fe33cc0728d531a1e040c17182d112c63404175899702fa269c68681a303262c3c3df89ab05f600ac016896a9357102c64a49a78a92176c2d0836b134d265e07289631a020bac2a48cf31aa6265c1b5899d1a1a176c4d3ccf30a720b7c17182d118d206842e481910d9a19b42be857b02620c8c562811e933b161c626499781ca258c68082eb19e60b8c1688c69034219fc68685871307209c95193128cff152433f49638a9214ac29e82e305a20dfc1b4830703420d0c33f83a88d4b0644634467f8bb64ce4125868f0b39094e4c18029142d03960728d15137619fc07e810319f609645518253135119fe4dc8b3281cb0b64299867f0d76039233fc52b05a2258c30ccd5f0dad039607e8d150a56040c168810101ca186436b8cfb04b225dc33f87850c8a191c04689a7133a01e4663467f99f6343c16f810305b233bc0f681e3132d03964f789bb1a2a14ac16880e50dae19fc6348bf5135618e435249ab97ea14e416f93390ce21a964dc85a701fa03cc07f8101150e277c51584ef006e131459685bf135519fe07e8d0f05be0b6433f878519de31a401a8cfb03da09640f18a8c8cff03f408086450c8e33ec0468259198e18c4129c03518d103962d389bf1a1e2fd429c82df157a0394338824b8bb61722072c1af01fa03cc08086a504a6092c33f89f515822fbc277803514b20392352c1af01fa03cc0808aab13e22ee45db84ef006a0a8407286a514b308b49ac49bf81fa343c29c82df0d7a1a14276867715b22aa4151803501ca1d7444893250c4e))))) (q (q (q (ReplayFast.packedGroup 6 0x3f4506829902022734081897301ca03cc0cd8679131602f4531803709f237144cd8a470c821eea05ec6730a560b4407e80ff01ca1e840298a530cf2262c36b86d90b4e14e416f80bd1abe093433886392671066e07f805314a609d4370810901fa283414c8101139a039429c82df01e61ab443d8885110e22243da8221045a089452387bb147a19044c584fb0d8e1c34313847f1baa19b2084c0ff00a6294c07e8a0d053204044e6810312e6039429c80f30a3e14641dc83bf076629e44df8a630b2a16443d0827f017a1ab444387b5045208841168a1d148e1eec2ba8b3c817b039429580fd01fe0b44339867900c3262c2df86d880a7039403080bd021209440294185824a068a084c10301fa039403080a712fe1b9437089bf15761644557802917e502f608180fd01ca0184053897f0a5603fc16881b1035e06e453b8a89137e164c05e85c1018b1b6436d80bf8bd61a7a05ec10301fa039403080a712fe06e44df80ff036229dc2c987a10d3a16ac12b8d6080a703f40728061014e09cc4ea80f301fe0b6429980530a26145c23c847f090a120c55a8ab30f762ab431f8d7913161ed468e86731b86183435d405381fa039403080a713aa03fc0298221045a089454b87bb152619044c580bb0f42371c34e8dc30cbe221443d8889017a13cc55a8643135e175c4df40bd820603f40728061014e25fc079870d077e1b1c4df8627135d02ee29c82d90a661b743078d550d75014e08180fd01ca0184053897f04e6275429c80f301fe14f438187b50f560b243c687dd1732221c99193ab1bba2ab405d86ab00a602fc3d98dc7099e02f42658a7901362acc2c8800305fa26fc1af855d142d02fe0728061014e03f453e8aad020625fc139853d05c6144405f85d5137e15dc2f180c50f421ab42d585bf0b8221a455840c5820603f40728061014e25fc13989d501fe164c2c88a77155e009c0c2840715920dda05fc51101fa039403080a7020625fc29580ff0a7a0b442d3838f15620ea418c8ab509e6262c36c86db0bd61a7c4cb8aaf00520dd2029c0f300c209cc3d580bb0f6a221c3818b990e16040c07e80e5014e25fc29580ff05a209540298511004e00a453b8a790b3616543d089bf0d5a26b433985ab0b4e1b6205dc10301fa039403080a712fe09cc07f83b9077e29e44df85910b2a1e8453b80270189018607282df020603f407980ff0a7a0b8c1688101154627b44d480bb02120b1428e87bb0dc6121405f85511aa627c44c582a509f601845d587570aba178c2d3875b174e2c545998d5f035e00d43818dc50f221d7c0cd811904311d6e07980e501fa2a8c08189a9020227b428e87bb0dc6121416280bb01fe02fc2a88d5313e2262c1528061175613ec08483b3006e09540d88b010b261e84268870d110a1aba12ac7030f661c2c0608052817f04044f6851d0f76121437182c50176040c4d480fd1546039407980ff05b214cc05f8bab04aa06e41df8061175e0a9406c80d505420a7435d898b17b22ccc3af868f000600140038ad1173a15c464740bf81fa2a8c072852b01fe14f417182d1017e0a94150898b166617042f187598db21b6c063c5eb267102fe08089ed0a3a1eec24282c5021202ec08189a901e614f417187570aba178c06380bf1602009c62b40c7820227b428e87bb090a1b8c08480bb020626a407e8aa301ca03cc07f81b1035e2c0459980c70b2a17043d08ba31316134435783b909f61d6a3abc6e30ef6199c5d7886d0b261ed40d88b008a3b0b1408480bb020626a408089ed01ca14e416f80f3257614745fc86710aba285c5d5881f0ae62b4401280051849147607292bb058a042405d8103135204044f680fd154603cc07f85511aa627c44c586df0a3a2eac0dc80610f6a145c23f888717521abc3068bae8a3b03f407f80e50aa2354c4f889ab13150b1608480bb020626a408089ed01fa2a8c07280f301fe0b14110822d044a1d7c3dd8b750c82262c27d851d0c1e18543d08ba909a211fc03286af1076221401380290e1a2c0453c83bf0b2a2eaa28ec10113da08b43dd82210ebe14e457f4109820227b429c85f302120884116875f15fe1eea084c2d90a6617cc0848baf0d7604044f685390a3a01945d4842908461d562a986078bde151a28ec1031352181c58081b1017604044f680e501e61d5428e8517090a101c3dd875925760b223aac2d90a6617cc0848baf0d76040c4d486071602009c0d8810113da039429c80fd01fe14f43e98b9d0eaa146426784cb17d629e45d48003000a0bf4568835f083e17bc2b84755820626a408089ed0c0e2c043e98b9d004e06c42f980bb01fa2a8c072853901e6101c3a987550eb200143a28ad1012e204406a87bb0dc60b22084c1090f7617d45d485f716ea04044f6822d0eae040c4d486071602009c0d885f30176039429c82df05b214cc0fa8429020a0bf40c28b9d1bba1e3a084c5f3020626a43038b01036204245d586e1017604044f680e50a720b7c07986712576207c2b98ad1173a08a46ee82c88eaf17cc08189a90c0e2c040d881091756009c08089ed0a720b7c5d187570f7619c440f857317fa2b423abc10313520ee43038b01004e06c42f9853905be0b6429985f70bea2dd45d481f50852041417887de8c0f17cc08189a90a720b7c16c80c70f4202fc0da81b915a2) (ReplayFast.packedGroup 6 0x19c42ae80f30a6604043958223271a1f4442585d914aa15cc0128a4b17e2120c19e852105e212fc2148a5080670b7c29c804b0d4e19c42ae80bb0c4e039408180fd01fe0b6408080ad12d2270406e89f7045206d40028033141e15cc2ed8025140630846128483077a039c3be81450286041408380550e561d1404d81e903ea27f2083c11901fa03fc17182d1033206a44fd40e781fe040c07e8969077a04044e084830a5614f411187a700aa0cec186838d0752281a019c0fd020203fc072804b015a27040818969000a06d411488c701e61b941df89a11082212c4268889044627a402b8145261a4afc39a871b00664b6c4c5868512c500ce9d582290e1a026c26084bf25b2041c019405381ca012c06b82df0a721a9c338855d00a62044073810301fa03cc07f8a6f12de233c5008a55149613bc37283bf1342120c003884b0f4e1c3419e84c1097e4c1a073c2df0a72012c35386710aba039408180fd01e603fc08080ad12d2231c4e08a0f14061b941df89a10906001c4258b990f4e0cf400087c101ba205c26093e681bb012c07280fd01fe13b4274898b0c7e282a06bc0fd01fe37240568a108177012c29c82df0d4e19b2029c04b0a720b7c07f805314ae1a9c40f40538096039429c82df01fa03fc0568a1113de207a025c0e50a720b7c08180ff00a6294c4b980bb036206d40dc8a27143a26fc2c7804b0f76207c2ba80bd99fe19ba025c053017603fc0818973009606d450e81af145e0b0c07e8a0d020227341688485017a026403880731026291a05ec053017627d43d080ff020625cc0d88a2701ca294c0dc89bf0b2a298426683b905820b1c07e8a0d01e61d0c3a28709102a1ab427c80bd14c5013606980db27460262025c0ff020625cc026804b185902ee07e80ff00a6283408089cd020625cc52980e505be0b6417180dd01ae034c01a8037145e298c12a819b057e09c4123826f144e28f405d87bb090a039c04c8003000a001c50e8a5d022205a40fa86050ae1039e07f805301ba035c07e8a0d020625cc01a8a2f006e298c12a8a53033609bc51e80bb0f7603941388a270b2626fc4c580e701b6042414c87410e8e22245cc82490bb215844dd419b81fa03fc072805301ba035c506810312e600d4517803714c609544c586df01ce036c0698a53053204044e6853905be03cc12682c50f76066c3d4935b11121d1436380990c4e11fc336860d14cd0b16242822d0f59095617182d10b8a069a126c0e701fe014c07e8a0d020625cc06b8035145e039406d80dd14a60a6408089cd11b20b7c07982e3000600140038a1d14ba1bfc12687bb0dc608b43d4935b11124d1c12a8249058a262a124c0ff05c60b4436386c90c56169c0c28a4681cf03fc02980fd01ca037452988d905b214cc07340d781ba03fc0298a5301ca03f446c82d90a66035c073c6730d7615444f8898b0d061c0206bc0ff00a6294c0728249020203fc02989cd01ba040c4b980d7000a28740038a5d049a1eec11686e314a603f450688d90dfe000c14c82df01e60b8c16487a926b61d74444934704aa039c162c68f0ae2068e3c2816881cf03fc0298a5301fa283414c8101139a039416f80f305a2262c6aa84fb01ce371403881a284ab040407f8053139a287452e824d0f7608b4242883314a603f4506829911b2039416c85330d7617cc2a889f10cce262c27d86c917a615aa126c10101fe014c4e685391022354c307860d147a277c53340d781ba042407f805314a603f45068299020625cc29c82df01e6015411180d7049a1eec336819b0dba354c51e8bfb04de0b22126c0ff0206014c4b9810901fa283408089cd05be0b445ec807100e6068e10d8a4681af03fc081805312e6042402a87271112088c52980fd141a0a6408089cd01ca189c0d187bb17b201cc03a80d7148e29a4363864b1315068e06e80ff00a6294c07e8a0d053203cc0cd81a3059209c41378a27147a166405d86390a8d068e07f805314a6039407e86e50dbe2fec4df898b0d1e162c2a3419b820203fc02989cd044208945238a3d0c8202ea06ec10901fe014c52980e501fa283414c810312e61e840cd8511099a132453c8a67034609344c5869d01ba0b1402a872704aa222429d42c5820203fc4e6810312e623640038a5d277e09ce17e8d8684ab068c07f805314a61e8413a86e101fa283414c8101139a14e416f80f30e52088c38482c90d5208b42f9866d0f750376126869d01fa03fc072819b0346014c3d084c914ce133453c8a0d020625cc29c852b0a7a14cc069803719d6298c06e83a91a460dfc21040dd80a603fc07e8a0d020625cc01b8a63006a28bc072824d1316068c0848a530b4e170c06e851b137d093607f80fd01ca1e840cd84cd14f2014c506810312e614ac168824d14c6095401a8a2f0b8a2d2c36c85eb12d5095602980ff049a298c3d0819b0992299c07e80e5099a29e42888a5304ea1b840848a0d053204044e6810312e603cc6e28a470c821eec116870305921c2c3ae805501ce000c003807514ba29a418c8be4849b03fc02987a10336132453380fd01ca133453c851114a609d43708109141a0a6408089cd020625cc07980371b8a291c32087bb045a1c0c38587e700aa000c0038a5d17ca0c341c941a381fe014c529825d01c9066e07f805314a61e8413a86e10212)) (q (ReplayFast.packedGroup 6 0x16a4380407381fe2934467810312de001c0398a4b277e15c417e85ef1add035608180ff12de0efc0dc85390a660154111884b1342157c21482fd149501ce08180ff12de14e429e8003000e4cdc525404d820603fc02580e5009e02a44b7805314aa0efc0dc88cf09de00cc537822d090a1b8c07980dd10de219c3d785210e1a28642ae879f271a015c1648277009a018451585ad0e010136026805480c303fc02580e50152233c0198a6f045a0b7c171800302ce323c37f81190ebe1e6c03981d30409015e01980e5009629bc242810301fe013c054896f00a629541df86e309de03cc290938d10ce157411680dd143206e406c82a1053a0154515875f0006323a029c10301fe012c072804f015225bc277803314de08b424286e30a5603f407982d101ce018450c80530a42205c386938d0fba221406b8a230362015c526859101aa2b6c13f86730cee1ecc4c582a10db2170451540d781ce03fc16f82d90b262b6c417938b146d015e08180ff12de14e429e81b10056015c1bb8003000e0bc4525857706bd035607380ff0b2a164413f86ad15b5014e02580e5009e02a407f80611432040c4b7803314de08b437180fd07720ecc1de8a4d149e292c2ca85771446014c0d8898b054a035c04d406181ca012c05480e7020603fc4b784ef006629bc11684850dc614ac07e80f305a203741dc83b3149a293c2c88adb01aa19cc33b806081ab02a407f810312de03cc53784ef01ce03741dc8a4d0b222b6c2ca827f000a06d404d86ad01aa22043a2809881cf03fc26184c115b6164452640dd800a06d405fc04d0a424e3402a409b820603fc4b780f30a320ee452685950b2209fc56d87b5110e1ab2027c0e50096040c07e80ff12ee2804027898b01ba035c1dc83bf15362a942ca859114ee1a740138c5e809f03f40278a7b020625dc019804b01ca14ac168809b07720efc5388a9b154a1b6c36c8591017d026e53780fd020625dc00281b501fe2804262822d090a1b8c07982d90a6629fc443884d0a421294275865f153a2b6c35d868f01362a9499c8052813715844d0404f81fa040c4bb80e501fe14f4171804f1b9e06c40d78a77150e165454d83b901ba026c2e085e2809f012c07e80ff14021314081897700660394537822d090a1b8c079804f131613b405e8a990176035c06e83b9077e0ecc54d8aa5153a16542c88b1514ee2b6c543827d0d5a0a8ca1440dd81ca012c07e80ff1316035c2768a01098a00cc53784850dc614e429582df01e60b6429982d102021c34442865f15b61aec6aa86a10bde242c1158071043611bc31840d785b214cc33986bb1b8102ee07e810312ee03cc2ae8577017502f600383bd012b29fc290404f809603f407f8a01098a040c4bb803301ca29bc11684850dc603cc02780950aba026c05dc8671549026e29582d10bb61d6204ac0fd01fe280408189770a7203cc29e82e3012a2a942f180530b4e29c42e08a9d0f5e148454387e3271a4e1c53f8039072e4a2c001830d06ba2a6204ac52b05be03cc17182d1077e21bc29085a714fe1b6c36c80030bd6068a027c0fd01ca012c53780330a560b7c17182d10a2a13ac2748a9d1542013c0298aa5012a1b6c322864b0f0a058412a812e812b03f407f8a01020625dc11684850a7214f42d383a3135a212c4268ddd14fe375c54c40538a7a0b8c2df85e2809f03f42748aa10a2a14ac168855d009e176455285db0db6191499c404f8aba03f42758a9d094a03fc50084c514de08b4242852b05b214cc1688843108a1c249a3865f0cca2b6c31386bb132e2d2c33f86da8067012c072853905be040c07e80f301fe040401980a9098a02ac4bb89cf154e025402788110ce2207c54c855d00a62a946e784830dca26844258ddd0e1a088427686c30ebd013e04a804b01ca00cc05480fd01562a9c26280ff0a7a0b8c2f985511aa627c4027898b15b613b46e082810d5e21ec444809b057a373c36485750b4e178a04dc5f30066039402580ab015203f4553804f15b60a0426286af11062e6443d888901fe15446a989f1131637042768095020625dc29c82df01360aec36386270cde15742ba80530bb22a9204dc5f30066039402580ab015203f4553804f15b60a0426286af110a02542a880fd0202273c08189770a720b7c6ee8a990af202f204ac04b01ca00cc05480fd01562a9c08089cf020625dc26280ff14f6001404a85f30aa2354c4f8804f13162b6c6e082810d5e22043a28831153e1854546806319850256072804b006602ac08080fd0152273c0818977000a06d4553853905be03fc336867100a6025402b8027005229dc54d859b26722b6c31c863d0c7617ac2d58631011a33aa04ac0fd020625dc16f85390ce2014c2ae8101139e00140da85330e56088c3a287d1109620c42ec8a9f154a15cc54c84831491014e1df83bd154a15cc54c40338096039429c82df020603fc06b86a7017619c4029803314de25bc04a809b077e0ef452a85731495026e08180ff12de286400281b50136015204ac10301fe25bc50c8005036a08a407e8a0105be14e4338855d01e60b64069803701b2293c06e8a550dca268450b884b109a4eac4f48095028a04140f381f5146d037629581030a7a04042b985db004a0ea46038469063d026e08180ff12de286400281b501fa280427782df0a72) (q (ReplayFast.packedGroup 6 0x9c213bc3fd07fe3d9213ac0f9133509ce17792a081c31614070427185d64efa12ac55b18a909462c4878a849b16243a442498dc6213a123c14b0a6d08ae07d8c9a84472f3c10ecb1b17990826137821c840b0bac95f41f585d64e42030c3c100c1079e1768000836308c466241658aa602520b1c16505ba058a0d4c4851919066e27e8af482c3153c59341438bd64c9a088c5eb16190426268865e820f08fc40f40f3892235da073c2b90a1d039615c8c8881bb090456640d789162bda06ac2ad173d03162ad8306817f0ff405ed3ff017710e43e240ab866a0be204dc3c700b902561bf932080e7176c2be40618a5e14d41e18307060a155c211405788820c52028c215025d013e26b86ba809b06ec0d0404b813208243cf8740806714ac07e80ff05a20394025804d015602b4027898b00e60144288851509d6281c0198a1304ea1ab44418b99018a03fc08180fd12d2169c2df89ad141d00ce07e80ff01ca013c4c5804b009a02b4055807300a21454288803302022704116810312d21b8c07980570d1e265c2a38a050b3229dc01583750fc20944030405785b214cc02b407385b214cc3398dd100af186435d405181ca013412880fd01fe0394027898b0066012c02680ab020202b44e08485020625a4371852b05a2015c426807314ee09c40d880510a32130c2608a13140a164450785d50b4e265c36c4051910e03f407980ff0a421ab40288a1280e703fc08180fd12d203cc039852107720efc5028595141d01ce07e80ff00e5015e01980e50096013405580fd020203fc05689c1045a040c4b486e301e6018453b805700e7130c2608a130b36281202bc0e501fe03f4025804d015a03cc01986e30156040c4b48101138208b40308a77009e262c242852b05a2015c50985930b32283c43785a719c61b62030c27103621ed202bc03301ca012c02680ab01fa040407f80ad138208b4242810312d21b8c07982750d5a1ed444281b903621c345078a7707721654502404f80660394025804d015603f408080ff015a27041168485020625a437180f30d0a13b414d804f1426130c13a86ad110a221c38687b507720efc0d88a05141e165453b404f809a0a6c02584ed0d0a00cc07280ab01fa040407f80ad138208b408189690dc614e4079853d009e130425f8a05141216442cd8a0f14ee06e41388a170f6a15742af889314061b2436382fd0b5e18a41aa8a070632282a027c0e50096013405580ad00a20a6c2768685006603f408080ff1382121437180f3009e280c3d78889101a1b2436386270c52282c02b83d50951015e07e80ff118e14e4295846b0632281c2da870080a303fc08180fd12d20ee41df8a050b22283a027c04d0536012c27686850066039405580fd020203fc05689c1045a121408189690dc60b7c07982d1000e0ef43d7852111124e1c36380990c4e18ac038821b13fd013601986e30096039408180fd01e603fc5378485045a01342f985511aa6013c05484c512ee27c44c584ed00a2001c1de80bd00ae1c3416081b1110a1abc53b859315b5014602580fd01fe039402685511aa6013c05489f1131613b40818977098a00cc53784850dc603cc400804b01ca013c05480fd01fe01342a88d5313e2262c276810312ee13142f9803314de08b424286e31536014402b859514ee09f4013875300c62a3433085470c122a7a02bc0fd020625dc0798aa51b9e0efc04a40538ff61d0a028c0fd15362a64471810312ee121437185390a7a000c0028a7b0dfe4efc05d805306be218c17e87fb153e0194208404f809a354c072804b14de040c07f896f119e013c0038a4b00a2130425f84a1149a4efc1398a5080a3012c07280fd01fe2804081896f14de013c46786ff000e001402685511aa627c44c582a509de17cc019822d090a1b8c079805100a621ac436870d0f6a0ee41df8a4d14aa16542c8827e80a720cc11684850dc603cc333856b17a621ba028c0ff020625bc072804b14de013c0038a4b000a286407e8a01009a15446a989f113160a942778033090a1b8c07981b9036206bc0288a55144628ac3d7870d0aee164c3cf888515b620bc030404f81fa03fc072804d0aa2354c4f8898b00962804277810312de17cc0198a6f045a121437180f3009e014c52a8057058206c451185950b26293451a8ada80af03fc0798a6f020625bc07e8a0109de014c52a82a5017e0ee404d89a71499014e0dc83bf017d013e07f80e5009a354c02588cf098212fc2508a4d06fe4c1c6c3404d806603940258a6f045a1214371810301e603fc02784ef015225bc0298a5503720efc0268a2300ae02fc26184c115b6166c526405781fe012c072804f01520134511810312de014c52a83bf09de00cc53784850dc614e4079853d0006001c525805715b6166c52684c110ce205c2ae87dd06be0bc41b840578096039402780a901fe29bc081896f000a2864001804d1446014c52a83bf037213bc019822d090a1b8c16f80f305c6130c433852100ae15743da816904f6044451b404d820603fc02580e5009e02a44b78a6f05b214cc02684c3098212fc24f8adb14a21aec06a800500e6286206ac0e50096013402780a901fe130452684bf14a2040c4b7805314aa0efc0dc88cf006629bc116848501fa03540698035006e02645158a4f0e8e09545cc898b0baa) (ReplayFast.packedGroup 6 0xff44f84a9f84b6129c102c2eb040a4c343f9874d258627a254ecf8d0b0a3e1a54dc23d265d2a660cb817a935f07f44d74a9787fa1aaa4d7c259135d112640184488a3f078428f8a2e857307841ff82b8952b162454a4a698b0e29a254ac259158d2a4e26f8420857b0b4429982d904ca0af2546c5870b1241c2544c79d04b2074a52cc20114b129fe0028dee94fb07f410091d28a7714ec3e94a7b8a3e20b24b3c0d312ce4c324efc4a704b626b606989df261919364d6864c92cf1a1c03f485da59a21744b349d587fa2752172c78905c908de58d82368c4319a43104a798f3a33b2359c193281d1876310861d0d661082172c79b183d08de5af8b0302960b94096811503760abc11b826894ef1bf4a0d4a71a7f6053408a8bcb022529b65458120802f08dc00b42b38ca21934159832094d3064c9eb899c94cf1a64531c2ad0db52986413882d25461e7460f4a5d84b2506a52cd08503fa440a52bc6a314ad0f6619183d894af075c3114a5584ae07f40c9929894a707f495b4a4f8a92492a526c1e522fd292e3c9881b255128c61ff80ab14621f02500c137140129262a284690ca1171615b85c51699291e1758b0e948b082c2d64a438262509c0ea4a198f0a286251ac24303a928be1ff87b6944f07f468b4a2384ae28760fe8d1a943315448cb4a1785d61bf2509c587150528460148a3a941f0bac19d4a0d8ed21e7428e4a0b88164b62036c09300d9281e0a087d2940715448e34a01a55629d2198c331080a0be24fdc3fd05d6078c4fd482f905e07523b6c76d268927fe2c3816a93f7146c98249f785d627c24fac2eb000127c600087b693df0bac98349ed84b207524f4c0b500f207524efc74f0169275621e820126922ef24e7c257252526fe15781a08f6f1fdc3e086aa872f0ffc17583970f6d26ee0fe92de9373095c3fd49b383221bd20b5d29d04ae1e340b5817a935f064c37a49ad8ca20ace1598b4c93570d8429f49a988a60c7a4d3c40107b9268609b93ea933707a4819499783ca15e24c5c7dd102d06ae12b878d03564b1a4bfc5550aa215248c847b787fe1eda357c3290d5d1ff63fe840e92e715442a4906692df0bb495686ae903b103c6dd8db7103925ae6d58daf1029213e2aa884e92c715542a990e48eaf15443ab490b9026405a3fac0d30fe923665ca8056912715442aa9188910f102c28d48858aa21524907488383024ac2440c5510a923d1243cc38527e11ea62a987a890df04dc6cb486d83024d82435c1e91a8121a63bd886783ce1f02432c3fd17a1218e2a99010909f154c776484d803a1cb4011478f87fe1e3a404c8091109212e1ff83fd1d7d1d4e2aa87529087078c12b81811a4921060f08ebe907710045e8470986521c223bdc3fd16850dde1bb92d70ef520c638f803e905f02d43a8879a903f1e6c0e9481383ca1862400c1e30dfe4ac43cd92c702de150a3fdc19126c91fd6220807e8fc3079482e47d383c204323e2c1e103fa04d4947810c8f770ca413847b583c218623d6c6570ad91eae17686fe8f5315442a492388f4f448c12b91f68f43078428a477b826e1dea3cfc12f046204aa3c8d36b0f291e3e1fe90668f1b095c0bc478b826250923bec1550e8d1dee0fe81208ebf0244036475b825604bc11881688eb3458409f91488eaf154c8b947538aa615248b747498aa645c23a3c215025907d61ff81e103e91d0e0f2806c8e831e7443c472b86a20c12394c0011a921fdc1ee472782824ad2386c32b16551c2e3b482da8e130ffc17c470786561c0e1fe86c28dd30bb414d46e586562e3236ec32b097d1b661fe83ff20ad1b2637880aa8d870be438386af88760c52305c60b0d351aae9fa82f88d53118418f46a795ae17fa341c23b0ce119e624384288cef1c5c3b3466797a20cac63046658b12208a330c2eb0f6d145e2a285168cbf4b841ed439f873e17742e386910b45192e00086438b0e20b2320c32b04e1054616782dd02a21fd231fc5450c961a8434c8289266918ee1d08c7e8c1304bc685812a854f0a9c30446318a8a113464083ec8c33095c0e9461584162d24096460f8bba171a306d33504c21826154812e8c0b148c29284288baf14bc29a84288b6b1b3434c45ad82a604b22d5c5450b8e162e2c586988b531f0417c459b8a0603aa2ccc5450b8e162c34d45798dfa074a2bac2b501d915c60df805e8a3314647b281e11f7515be2268349063d1596086853b8dd21d9229bc2b70db1147e3b4879d0a2514760f185128a374b2495e881b021a0be42b285fe8a33078c0f48f5a8a2f1b3432745158ece1e6c289c10d0262509c0e84511a55e0432287c545042a1b340a1812d0c9e115c2b7823f0ce113be0c9852889db161c2c48ff089a3097494944cf86560be21cbc323072e0c7a266c34908aa0c7a150c5871f5109de15082771fbd0a861fe82a0898b024400944c386520be438393fe897f511417c44838656109e17c87070629109619480be8823134c1354407826e0bac203870102da4faa203d2ab0a510e5e215827287270d2c18f438f88be0fb21bbc1e310c90cf6213852d08490cee12b82c78dfa4b1a162c42b03ee195c32842c3870a0b060c685ce857f096c25392e2857b12ec01942bb959e17fa15cc25b094e037a150c40b1ec10a762c48700853710ec13fc001163109f61b5827b8646)))) (q (q (ReplayFast.packedGroup 6 0x8140ec829c85731abc4fa87cc835f08043c8407b8d621a6203cc2b900f601e417581af000228bc3db83fd057e182c55d9072857f2aec4ef9076853b2aec83441af85d606bc14e8abb1f3a21f454f429d90362eca0d7c2eb141a06bc14e860b087a080415f82eb04ae4f4c57f941b0b0e126c3cd8ff10f7e0e8c18e83d906d10a765068430835f3fcc2a885470bce0a747fb407980f60bac18889df157649940d7918100f221f436c4311862201ec1028fd71fa227547ea41af835e0c46188860b8bce296a188c25700f60bac55d92bf261a49943a692c3094e27a441441af80f6081417581af13f62cb20d7d259157a495a03dc2b9035e357c175807b0622000451787b707fa406c4ef90750a9717ac3c243119abe0f54175827713e101ee188854b00f6357c30546c387460c72305c2eb260a4b2495f932907ea0fe40008a2f01a6283457b81f7025e04b40c681310dee00f4085810d076607740e789ad05ce128c65d80271091152e5068d5f08630bac755818108621fdc3e086431fda0e8c310831d08560c8c1ef86e705ed10c612b8705170e2bcc0b9431185d600043db81d99abe08143c741af80f20ffc1fe81ae80f30bac98692c304ae07540fb92bf254600043fb82b9260e0f741ed836b093601e41b482e7070a04bc0c686f702e600b475141af9abe415a03dc2eb0de61cec98292c9257e4ca400087c10fee034c364930706d60f741ed82f9093610c41da8369070a1bdc01f818d035e04ac097813103ee1f4c085810d00f600ac0ec8bea85730ae4560831105d62aec175854b00021fdc5cf83ff205d152e175864b23c10c4656082b905d6472421e820112ce3e9215cc20505d60ae43618ac10622152c30585550c96454a2a5c2eb0aaa152a501c55122a90c4656086c305d64cf4501800113be1bfc3fb8a4723c633fc5cf83fd0621280e175829d1f5d1b0e15c86c3158215548a646c385d60a7499e8b8e8573081417582b90d86280c560860b00021fdc42a854505d64c3437f92c3058a154458791de8c1715141d186cd1a6a173c0e081a1059a0abc1548c790c16145a501c2b9040a2b048e189fb14051b0e15c8adb04ae283c2a88b9485734cf467f82b88c430e8c19042b9941e2b048f382b92059152e7c789df22b10c468f389df1f550816310820506224ed42a582eb157610ec3f984a717623a622a5c54b06224ed431082eb040a2aec21d8bad03ee0afc5d4829a8623188410286c305d62aec21d80010dd21fcc3e683fd09363a54195831104e11b0e31082eb040a2aec2a5807102aa04ac5d68549055e086c11a858106461b0c1ff8baa95ef1bfc57ac79b257118862a4862086230dac1888ab5870a0da2310c205267a18849d88baf08762ec457b8e968c43152c99e820508760bac5d681f712ce0afc5d793b11fe9152e310820515ea10ec1758abb0536095c37f87f307e60ff43cd84a723ca074c8f4854b15692bd61758b328c4308141758af50a96179414d82570dfe0fcc3cd8cbd0c412cce0fe843b261a1fcc5998a1c97630cac4b74af5840a2bd45d7c2eb07fa0a6a57ac2eb15ea0ffc511902c94e3153c5384205840a206e1758aba840b2ebc40d820505d64ed45d88a9f953e3fda5d7c20510360bac5d74bb385d62a847f94bb18002277c5179076975f00043db8a2f17570ff4839420585d62aec5d5881b04ae081425393b524c92eb60aa812c9757206c175926104ae1bfc3cd81d303ca41625d4c3ff20ed2e9e1fe89f6974b153c2a34ba387fe41d240dc0c710352e760ae8114858b0ff40f185ff07b60b140e84b878f3a4ae240dc549153e2e1c9d8881a971f288c8e5481b90360e8c5c78ba307fa2e725d1cb9f13ea1fda5cfc3a325d20f6a5cec2eb1446479a5cac2eb143a479a40dc2571582472c6d3881b14e2460a40dd26307fa078c96387932592206c08685ff0262195c0394b8f8a8e0c7419086490c8a04b42bb85c6970f0bac5098a9f24be0004517907096eb1ac42d24b6d83fe4d122bdc5db0af52c660f3843916312d8e2e8859c96bf02440464b4b8dfa4f625a4c7c90f9a4b0c3ba93bc8cbf10e432f4ac7a54e4a545c68ac7023d2cd61fe928c825307dc0944ab583ae179c55a4b338d0e02b403f47918f22506a596cabb24c1197e32f83db0fde1fdc94a879d0e625042586c3230cae1602536c23718562c323cbd2a32586301207cc0f701f11cc60eb81cf14d903e607c806a8cbf10e432f92ce82eb1cc40eb81d30f2a1e5c94a92a302ea047a398c115022e04c40be8731023d2c9e36f86e10d112c3653882371d192c0621c91a094af10e41ed468ba58621d40e98a570d152bfe1008d308b53079c2d44af785d620a62c4882895eb0bac14d4adb8b122a0a56cc5890b0e497a56bc58921992b4e8b1858522d1017e0e4805e95a3141c36a4acf8b0e162486f4251832e1afc1284acd8bb615fa3a0c7410d192b2624d92f4958f04c4a184ac588164aa2560c2eb14452af621e83fd0cbe4e7a55dc43d04024c343f98687258601fc056941a90bb161442e4ab98b0e0e5a506c3fd141a1eda55bc17d0b41299e3588a671aa52aae12b8aaa956b1ac43114ab38b0e36f2558cb1101d60e841904aaf8d261692556d2ab25bd2aae0ff89b28e5f034c3974aa98936354a553c14d02252a962c4858724e52a8e06980b49543) (ReplayFast.packedGroup 6 0x27061768981a556047a4b0cd03194e02e462547c39586260400389d6814f029c4af46a598020c546598323010231da29ec961262d07ae2a985a4814f029c29e8d51093603f408081eb1a9627d43fb8d2d07bd07ae0538c450a7a354429585330976126c0f5817d030234642ad837f022e2bac2d281d707e61a8c3588ad51ab107ae05381eb1a320dfc5758a3f0d4907ae0538c4505b20b8c082818b020a029c67d82df01fe0b6464f81eb017228840f48a3f1ab114f6053853d18891c6651089c300ce289229ec0a71a46353c67d84b91ac209741768cfb0936327c0b0d2f50e9a4afa056c2d905a212e45e940a7815a029c69180fd0202021c63d81f71a06040c16c82d104ae09840ea80330f36126c37f882f0a82228c01a8798815b14f429c80ad014e348c0b0835517de2f6c07e8101138202220b0c95f014e0b7c07e82d102020224043846307ce07dc10c871902c2153c553471985b20b8c3a540ad8f860b7c053810101fa021c168808908c6086458d842b03ee1c6419180ad1117222c3ca453b83c214ea3e1c0a701fa04043e1895f07c202224afc2d905a22f4a3e1c0a712be1f0a4e0c42b12db0bb44ca495f8a72029c691853d0e320d7407e810101120f9c99547c385b20b44019936d07dd1c66053810101fa022438c8309060a15141b283ee8e330b6416883e117a516061bf846c82c302b43d5879a815b07440ea8243006612e405681e11986096c64a40ad85be0b6417182d11a5e096c67740a7814e02b46dc853905be0b64299842303de32b40f289e2814f029c07e8101010e02240fb842b05da1edc37f849b0f3628d401940ad814e0c3405640dfa67a0af2056c5390a5603f408080891abe11aa053c58102c20bbc29c82df01fa0b642998101084607bc0538ca71972325405687c3011230442158cbf01be2a8465240df9636300c5758c130ab618341b58323022e32c40be81ed18c630c438c8cca815b32e416c82df03de325c0f180df07fa02b4652460d86864d02056c10102064ee46018cb903c603f4043808903ee035c2b28131028232c41a18a9e814f05840538d0f08020bbc16c82d104c200cc24d8da2814f14cc29c842302c203f416c82d1020225b40f28d99015a018c03489d1014e09844f540ad83ca078469482d905a202b41b0849b17a50d861778da2815b0b6416f81ef0a6614e4211810301fa03fc171810107fe019c6be895f13822bac6098bc7179a02b44e68361139200dc64340ad820203fc07e89c105b202b43068a6e92db0b6416f81ef0a6614e421182ef020603f407f82e30202037c1ff84011afa36649dc8c25152227144b689fd000a001c4ec8a39068605a45758a3d015a15e251ec0ff147a0d8497487b6952302e462b40df81fa03fc51d8a910152029c06f416181fa04046c5816103ee021a50bc10301fe011c05c896c93c7341407f82d905a20404130825713c62dcc0328a3682c332b40b087c31ade305c50b81d103ae14f40e881d503c2090c69080330ab22c6c08a814d06ce30f260bcd6f0a720b7c08180ff05b214cc6dc841f195a07bc67681e508161e6c51d89990f7e0bec0148c4e82c332b408087c3182203f4044842b02c2160630582bc82c336fc29c82df1b7219b467687950f2621649648bbd1b5a0d0c2a681610b02348409882da947f308c15ec52b0579279651f806513c9304607e810108d202225fec43b088236fa5edcbfd17b6359a605c5ed0a8d30160fe82031ab92ff65ed8d75065a30424b0d2972689002e005800912c12fee2f7878494ab31bc6398c6914aa319a5fcc5872709030e0c880c28b6b17ac2da4bf5988a30dc61c825713592fce16c82d106ca2f4a5f8c36b04e12fbe0818101003d2fae0c8811e97b7305c60e832b1b1d2f6624d824300652f4e1308032973b153c5ce4bcf8386059a5e6c3450686059a5e5c4db08452a7e2a68580804b156c0ab8a9f00492ee61948426976f12549f24bb589220fb25d9c12d037a04ba341c48b0d052ec6246808e975f10fc1aa4bab89124a225d4c2cd0ae715cc3378d5f0ce12e7e12e825921c52e562a792f6971f121c26e826a901f0ac404580ea89571ec440784aa970f06fc0d3487b851e062a0e2c1c503151ab6406887b0d592aee2ad811287a70f4c55d4b5996b235b4655840b1b6d2d665ac8ca3080235ea5acc3fd07fe32da54fc1c502251e3626f84228ebb105c54f42c984ae4f743c6424585de1bfa0ecc19f17bd04e60c882ef008e260c37f92bf03b21dcc3c49329268a047c0b98041007a07e40fd813904ae0914071c4f905921d74071450189a614041354b2d9b620ea257fc5550b3d2ba641b8ae895ef2b048da91bb0802408a560cac12812409a560c40b07fe474255ec4890639138e27180ce9577073402e4a9f8bd20fba539c2af038209a250fc4950cd50e9e1d38cda941f115405280868af715242bd4a0d8a92176c4fdc5a10b3a0a444f8c4dd0d750c4e196831293d308e404549df89a6121c27e826a93ab0c24183848716b122360c88197239d20a61ff901890370ffc81d47f385d608123dbc2ef0fe51e4617683128db31624539424785ba091a218c589143d0c462c4888c80e7152403942bf8bd24f0a15cc1930b0e4d9a14ec19114a50a6e2c3937e840b1c040ecca1d02e2294a03cc07905720bac03c829b07fe)) (q (ReplayFast.packedGroup 6 0x78482f49c7a012078488849ab935607840f4920e9357419c0f19038933f41040f19074931f0eb41ca497d92fa3c7412b8ee692fb097412c8ed68ffb11d43fe8814837316fc34c40558372015239ec089011e124c057467d82461cf403f41538b0a19f20a7c14f02a609a24bac9611c6638f40f28e1092c3258472e81e91c2925860f181e11c390f0617f86a5063d0d361e0834d060d0d2e1a58020921b121c23548cda26e096488548b5823e4c3c18b403387860f3c69a40178066005a41cc03313a91a960198b8e8c2300cc53945018066140229fc03313bd14e60198b2c8a5700cc53844d5806626aa25ac0331ad510de019853e885300cc63844118066330212ac03304a90ba601984d485c700cc5c542df806612d216cc033086d0b4601982e884d700cc1354269806609a213cc033064213fc6b183ed0c621042107c61109220374338820f0115099e2158bbc834700cc1d083a304d613740d1423386fe10fa0d1c59d0b4a040e0e38b6082032aec2a780c50b2a15fa07fc18703962aea07ec83925460e340cb85871b0a05dc2e88ab681bf0224057c233014902b62ab8cfe814f1e6ca0d4033815a068c06f82d905a2029c6f08d131b3e316c17692bf0e9a32fc133803304ba2b22053c0af0206037c29c80a70a56068c238827901fa03fc0808961116a231c03a88d682070b7c057c279085211044b683230b0102b605780df0346340c13c82ed085202b468282e3261a0c8c9758bd107e60202057c0df0346040c6cf82ed015d040e06f8539014e14ac0d184711682040c6c582ef05bd040e06f8539014e14ac0d18471168209e435280d3020603f408082ed08820b8c4b389d312fa0c8c1008007003e303a352c27901be14e4053852b034611c463d8c8b05da1104379930d12da4a9c9758323168231f41ed83f304f211040818101003e1a92057cc5b191632fc05c80ae8c1b075c67442e384f22ff44b642df8346340c4b080af18f5068e16c82d117a6068c29580a70a72037c25c846f057b0d9c19041a385a2029c06f82df043604042148103277214ac17182bd0dae23341d185cf03421834190812d07ce068a466c49b085214ac16880df0dae040c05382df043604049dc827905c6069c0978975119a0644602890d131e2ca44e88047133d183621480a7267e066c30648cd85a20b64133827905be03fc1718101188232746068b1d119a024c4e349798b1206aa06fc0df0aa610a24bac0a714aa320a06fcc0b01bd25a667b876688532fcc214495f8bde4ce2214c95f188e09e44af8d0118ee034c4b482d905c610a424d80330486062c4fc8ca51ade02e417782e6885309e44af84291a0231dc06980fd12ea0bbc47784b91add25d64af8c7712ea34024b4c95f1a0209e44b480d318ed25d64ba80ae92d3257c4b48c4692eb02e465240af84f24c343a780ae92bf0bac13c82d905c60b444af897512f2034c4b4818b13f20984019849b13ae02e413c8c9f00f232b24fcc5550c0e10a24bcc429015a25d44af82eb05be0b6417182d1282a00043fb8979192a0ffc1ed497985d609e4379871f085610ec6818621063e0c846868323070a065c14d8271005601024bacc69085209e40568c7d00f231ca4afc42905d60b7c16c82e305a200043fb895f093612e46288d45186125a64b48974815f034c0578bd913ad25a608180fd01fe25a4502802712f125a608180fd01fe00b4015896893d715445ba4975820603f407f8a8113f200a44ba49e786561e424f2c58902f1278e06989d98d7e23d24ebc0d328312336679825d1a8d14ce21d87b6885314e416f82d90a660b4413189e3119a07bc21489d913ce03fc08089d713ca343c65c80b914a2271c0338a3693cb275c4f589e5192927ae07f8adb198602e42058a5093cf03fc6be8d01194a07944eb80b9146d27460538bf5185906ae0c081aa919b278c29c853308520b6416f81ef193e352c6ac840b119a3584168826319f6311412e89d093cb102c0f28b7293c74dc415e49d9988a275c6238c5f04f216244ec817b031a33dc3cd89ed03ee07f40978c4093b333dc3c449d784ae096468a49d1820603fc4d2802914a1259638d802e84f3029c13c8ce512ca17a42f382bc92cb029c4b2499786521e424b2c27914b6339245dc5e9142909ee13d831c8df702e444b42798df617cc13c46fb8be6029c29c80fd01fe14cc17182d10df622ec6338997186e2744082842912ca00a40238a09164600d40d08a2c92cb029c29c8533192210a44b249d1814e33240538c37132e22ec37d85f30a7203fc2998c91085207a45088964932f22ec05386fb19ae0bec3e080a70df627d466b48cd81fe04045bb8a5f00c627ca45dc0a70df6335c2058c908df7029c64889d10df60fcc0538c9101fe30dc66392d901721cd4466930c8df7029c6488cd303ca319c37d8c07014e30dc50b8cc68df7029c64886fb19ba275c66981e51176265c2f9853905be0b6429993ef0ce2276425c86ba93b303fc08089e70bea279245dc0ff0202233403288ba932f029c0198243132e334a4ebc0a7192230dc58f80a7192203fc51d89d183ca334a4ccc3231825259608180ff020226644b8806312c91bee0538cd3014e32440f2840105de1bec17783dd093600cc1218578939b095c0b949c98bd619424e2c38515e1270e089817d005d) (q (ReplayFast.packedGroup 6 0x45aa160c877058101b6986873500d9002e3e1800b132200144f04bab956e318c7d14ab78322065c8dc4a0f895a09aa309c1e30c251a0632c8681177920e6507808e8a03123c280457385aa15ca341c30f08ee0ce2210c26b08420e0c2ee859c80c34f6c1a2806110720c72030c061272d184e0a0810c8443184c341404b8442012a208c5f30821296652c8c5e820f176c083405388fe014a553c495154d1c662918ab680c7018c38c4a4b8802292a599c2ed166529660388a588d930bac36443b189a60ec25d4c1c32705186e2a8861a8cdf13c43374a99892a2ea2152c4fb054929562c38a98853f0a7c52a434d8a9a0d32539c55325c9299e1e18baa920b123c53946b38b0e1aca30ec5e70c39180e2f38a6687a3151c301859c80330f4400c805e91bf241446f8037007622745d0890098f330d4095427f85de09fa63bd43d003d31ce1e8805a866f0bcc26393c9066d31c60b48163046204ba637c5050a0e173a634c2572549319e28285070b8d0a5e0f2829698c7064c7e34a4d89120f44135448583263e92204c47b08110726135848d0391104661c8401081647b20e4c05d00b607242084097890a025a4c7c37b04d50ec61f09356845b13ac4c741a9949a47fc1d8915c812f08b404b81a8852f07848cb4209852e08224c7c98f09824d0a331c66318c6472421d91d298c710f422091c098c306440cb91d698bf41ec0ff9084949b29340f081e320ad2936526901298b70754628c2450f352eee305907294d70aa45e98260889311243d74a63856e0aa434d4a21877a0efc1d98bba8bb3141c53141b7836e176250bca1718a22882265c1c70bc513267bd8fa11eda01e47d143bb8996132453541b383660eec2ec4c57989a399c09b8e4289ff13fc258839b04d5025e9d68096985f30bc9634c1386a2304c249801e963b25b43e08b1c8e831d04a0d4c5589720da2456c91917b222b2574c37f0aa64d4c2c046c78d8e07940f18eb0946b117c1d08a35063d2b9e2c28a99032e2ba43c143538f7e4bc454b41bd8bda0fc20c2c1bd055e0612080c15d06a604024e4cae708d227245a68652985326f494b82e086270bb41894217868630a207ec38d0b020dfc19180fd042d040e3588557060e27ac081859c8a1f143c99e4c51826a050481446cb8d963ffc86183ff21a11b2e3658ffd081642f2627c14113551b2e20083fd1ff118be31786ca80a7019c112840f00a6025a337c30f075e0e42083c23f020e357c3374b5989760da207bc0fb01ee2d644b84c4d9c6a45bc09f914a98970bb4175916a942f386c50b8e10988f452c8a88329229931168aa8e4d02824762620c135026e3a1a61cd037207a0ff48194841a02a417c0f190368d970a7c36546c79dee210478c42a5854a1b1a61bc489091615ea385c1e9255204dc385885496571ce442a46b986f209aa088c3291655035e0888d5f0a8e035c0a1461b8d72186c683861e80f7179c03d4c3386d214fc1904bb585da150a59ec39b272d035e2a4854501ae2ed459e4c3188b210541354c2d8a8a30ae1948b1d25a130a62a6831f063a0d342a68838984b0e143724c2188a202740454c1f82622f1a3d6c7ad0ca1307669a85cf038226fa60bc4690c411cfe39f88609823151400bc12d022a04ac00b8112981f38146fd8dff00f237f246cc6590882080446c4c0d86524ffa603c2030cf905660ac8112932b0bb4194899497b705545ed4c058a0650da418c04710621bca0b0c2ed02c1300e068842b011d2afe55f83049803117c3d2c3f104df0fb41908d6309fe134c640826a84bf16142a1420984de073c10487a504bd2ff63d78803088919b624a866c9073141441c4bf58a9a0e4c9f7932119c2121c26d8505069a09aa5f9c55b046d2fbe23383a10635292e0f28a4b28212f6e09583530ba600845ecc3cd17412f4e16582d7034126661f98998979b17b41f783ed095a113c13542e183260b825c7c35b0b952e2e0ff93d08cef19dc0084b8986fe42f25bbc02b02e52dd6683811696e712c434a826b079e171a5add437011d2cb65ef8211056a021a594c023003a0f441aa4b238b962a442e346a78d4e0bea58fc54508c6194258ec42b28420be258dc555233d2b561058268959b118413cc54504f20fc2564c2ef261929562798a5495871b342e44ab7868a32bc25785ef278d2a9e29a848b063e0ea2550c2cb05ae069a54fc34506392a4615b86d69503105421f49dd8b3a356c2d049db85da37922bbc3a306d2151c1c0837b0b1a0c8418e83a7091209aa24cc23f04d101a60e5857716c1019628180ee80c7018c4ed806515f1018e034806313b9089e23e82268483090424c932e881308ac3e8840894e7136c538c3c904d529be24c82410cd9295631786c680ab0efc02a445b8bda116c1f84a51911a3e9a51fc12b025a2f1c55d8017855e005a51ec5db0b8d28e6176938927fd0f1e1e3805e946f152456642c18d1a05ec35e82c0946b12541e1826a945b477c0f191aa944b119419047598eb204d40a091a89443403c09f9016909330cc4244a17826e384a50acb5b065a0cd48f54a1184ae3852504d04320a23fec81a80792009198e84f90a908724282113c5f9044e198a502c25704b2451a4fec135138127e60c0929a93bf043c5c482f8901f203c07749d5994245b48c4840b2029274e0f48eb493a3) (ReplayFast.packedGroup 6 0x309a27cc4f9072117e630e923086130c245e583068b6700a44be4499838612621c7c38f12e200ac52f438f804e00b44d842c581a6064433e42bb87fa0aec5ff40238046066c2a287851dd5066e01185511e32066c162855f00460e3a28dc5871e0d0e3e2a98f0f071e16ac78985531e1e0bac1a985430a360f6c215831f0646161c2d98f168a37154c78787ed13a6146a2d9cc6d085618821c7c54507e60ff41c78f128337008c2a885531e323c3c0cd840b1d69066e0118f1b058a154478c855f0aa616cc7898acd04f210ac22c855d0c6219ac32c8f0f05d604142a281f11d6a07a44438b7f10ae208c0cd85d70d4a21fc5c186bd0cea1a6478e41ed83da2e022d9cf0f1e320d4c78c8f0f07fa214c4e992a8887b0ff421e827e8abf0b142af82668acb2f54965455f8046154478c855f0aca144408680231e260ca42a283fd0ef61c0c3dc88211e363b2c3a38215026215b432b8da90ca115960118f1104ce1444011855106523c6405f8f128abf008c788451184ce008c2a282eb0a222204788832905f21ee495e92a725a210ac1f884b90cca3c72288c3f315ca15141f6842b004622047888f1d0b123642086c10d058a154c2a88f011dfe3c241768eb30de20442086c2c5021a144496e85511e6604dc3b592c905b63ae2288c10d058a320c96e43778b1219ea086c10d058b008c440410d80463bf401182670aa207dc09b8f191e220ca416287610f7204343bd82f91e2617e45898c2c858b4a5408f818d10424a9c2a2832925a22e342b6856b08560e1432b862d0ba216cc32885cb1e99099e2a98f0f0047152440085530abe0b140118377263a1e543cd88590f563c7c28882ef1e4216ac13c82671e51144616280230abe0ddc37e931c86ef157c162802303c6152440085530aa207dc2888eff026e0ddc0ff810d1d9a3ca43b38b550f563c7a288c1f7058a008c2af85530aca3c7c36381e30a211b1e3d587668acb157c162802303c6154c28a86ff05de3c842d58acd1e52080476642c585d64c1496485491002157c16285650aa21eb478481f70a8a1e1409681310d8e04323d6c1f70a8a04dc0ff81fd1ea23b445aa8f330652079c4b6883508561eb22b2c2c50aa21524400856505d625a44278f3292d33b8c56682791da210ac4b38eaa909f0ca42a281e71639159616285511e7a3b8c12b8c5a858b157c2a4880103c61594162931d0f2a1e4c42c851b110e0fcc1fe8ebb0a8a0fb42158bbd1d7216ac76042c58a9220042af884f026e04c40f181f7025a0b144438eb2858b15942a488010abe213c09b813103ee04b478085450f261fb44b482011e1616ac781835310a60b124b4c5650a9220042af884f026e04c40968f0105d63b245668f030de22a5a427c55f03c625a408645658abe078c175854910020ca4378853102220be41f98a790aca07dc52481371d6515960f18545263a15943ca8137254e213c7814a798abe1524400832905d61bc417c83f3022214c42a28a79165210ac1f68eba9653222c98e4a798abe1524400832905d61bc417c83f30a62078c0fb92af149304343b092a7104215b432b86590f7e151432883ed1e7d213e1f687bf88564b422afc549100215143c28551109e3bdc2af832905d61514000896d0f8214c417c94231de1157e2a28785109e3bbc2af85450f0a09e47788551174e3bda2afc5450f0a1524400884f1dde154477b842b0abe3ba452487bf06a63bc42d58ef9177a218453c8eb0949307dc0ff81fd1df22d5476347bf90a61e6c77b8eb10d8e102c67685ff255207dc0fe86571df22924763455f8a8a1e142a48801109e3bbc2a88ef70aa61efc429885f17d23bc41fe8bff0fda4af42988323063a3ac40f8833d0d8e31d42ff81f70abe04bc58a8b7c8f7f15143c28eef0aa23bdc3df92f106a62ca47788be90b56218477c879d04021b1c0e84be9959a09e42d58ec708562fa477c4b299dde3bdc7638a97159a3bc211fc0dd0ce208fc5944c8f85ba21325aacb5501ba2922011c5510aa63c9a00ec023003a06fc3964c8d88722ed49788ce6972f2bb45cb8320991710e4200827e991316240ff82590a79321e78a8c8316d932160698c0699071eac3b9497f84862952400c97f0aa63c8c17588010f5116ae22f827885bf035c3668d35089e16ac2ee82de92ff15142a487851de5221619585309103152478a440388060c9c17c46e18dc21b8c2fe47a9910225fc3d482eb110a220a4b9c181108d221644281e112e528662a28a1898ff0aa455082609013501416682d504c10426404810897fb13c4187847717f92c5e1e6805a8c47154431185a507e62c5a56fc54915bd31f619a8b64930306444c04b0b8aaa15248bd4b09a12243a44d68f96824f19640934b0785d6190a57ec54515fa01848b64afda30a457c2f39189025a04bc57e8587230e1884361842b0646006c8748b8503da095c04387952836424257ed15f05d604bc0c692a504ae43a2110c6cd02864cf4110864e95f70974573472988021ca257ccaf313d91ca617787288bf70e9413545f795f217dc58385fb161517de2fc85f716112be657e8afb0bea2be263dc2db190a4eda4d4c34113512f1611e8bc498c7145c11f8b4e98bf200c22147d3826e1f4a4f0c4010286145c215865705764eda4c8c25d0cb91f4e95987d28c970bbc32547c38aaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc7bf8ed913f2439408982370262260487b415ba18e03bc83f414f87460dfc1b440f78c4203dc00e41078c8e2e4a077c4a701dd028600e83a3014218841b480f7893610ac3db40ef8b120974673885b0fe21af495185cf031a0c42050c3a304f5007612483a30532092407b82f100660e8c1b2831d0c4213f424484bb0a5e135c00e83490aaa0d7c2d2823702fa028408a81d701de0bac08391371f0643ec885913503220932083c10704ae15e2083d20b1f6a469c2c4898281df00742aa80a1022a075c019824901ee188427e84bb09ae0d942d2817d0a5e0bc41d1831d09120d241af823709360bac60b80ef0b12041c12e82c91f6a26b485841079f06442c54a90fa81430074019824901ee188427e84bb09ae0d942aa85a502fa167429782f107460c74244834906be08dc3c284d3020e056c5d4861f0be2305c32285cf031a0bac050858901df482c89b90d514464752050c0a1234e31a487d40a193063e0c7b98a231f69007612480f70066188427e84bb09ae13641d1836509360bac186801d01de0d1c050859d0b4a177c0c540a183e6008c0508d570b1e172a050c5a307a60282077c24901ee0d9431084fd006612ec26c83430a5e0bc41d1831d09120d241af801d061a305c16085f10bbe0f4c2a3818b004607040ec814f025603bc0ce41c183823e5c8af90e923162aac8a741c183e6028200ec033049203dc31084fd097614bc17883a3063a12241a4835f0686135c26c801d03e607c414a40a1838206044c6825d119900761a1824901ee00cc31083a3063a0c8c24d82f105d605f400e85470b1e172c2e382c117a62bb460b839f02590076019824901ee18840be82d506860e8c18e84890646126c17882eb0be2305c32286490142173c00e8bd3073f04c41a3810b0d8a1b2c37c85890de10d1e8af918d04b22c221a1c03301ee188427e84bb09ae134c1d1831d09120d942a8859d0b4a177c0c585730c350bf65148c430c590b0601983a30b96171c1a18a9085330da413dc36b04f5092607b824884c3116422681f484a712cc507424980660e8c12983690936188427e8b5909a608cc91a8f212232162412e904504924bd2129c25307460e045c4832108aa107a129c62101ee094c1bf8fc307463c84019923506f60d24038842b04c207d46378c670a1211940c6858d0b2a162418e867706be08dc8b6818111be27e2130c3a31579094e07b803307460da424d862109fa2d64269823322323f0c91a80d30b12097405a82498e9e1d443c382c081ef00cc1d1831d0c42122422f845903ea0da425680f704d507d61c0898e81ef0f3c59140d58f4e097412c9106819709643fd406387fe27ba019c60b0692018c2a980630a8a1e1401940a590b2208432c887f0ace1af42e885c68067018c2a283a3063a1884244842b064615dc01184b9096e0d941d884b1149a032413580f707560f3c1a38033073e172c2e38be308de05f46ab8b8503761af406a826d05aa0a2c41c80a502d207dc06581f504a625d412489d5143600a44c442499b2e1d843898b650a3107d607b81f513aa07b408787610eca2164961863703a2104490d41f583ea00a41248975147507d64d289b512f607d44db4249805200144e540cb819609244ba81ed13aa27cc00289b084932de45478b7b16e207d614c824883db313c4b040cb95ba2b2c4c389d512c2011c28c406387460c74310848908560c8c99e85470c0e2f8c30a836906d60f2417e838106fe032420f826b06be0e9c63785070ba2177c2c885950d3a0aa45358261046e0b5414180cb0436213409881ed0ad6018c8b990ef22ca01e484a406380c6060478c8ebf03ea3c9a031c06327c6412a2b5c2371e7a1bf42fc818127c507b62fb856b0d861bf40c08f211e7e07b479c46fd95fa462a361c9d503023c842058eba8ad715ac654840107fa060475b456b87b61fbc3f68821257a0bd42b5904718f645ba30ac3a3063a188424484b716e506760ce861504d119de85e8fc3246644648da93c5190919d609a8c4c8c5b04fc2b5443787fa09fa20fc31d0642119c53842fd863a0bf418e9433086e241426d84590a0e01ec20f4349874615245708a3d0bb60d0c3168a910a8e1a3c2ce837b07020c741a4826a8c5b0e8c51e85490c4219142a343438746319c19041c18302494c0e091d50c5a49b41a1923517ea3a1409a8c290cea49ca1a1c62d24da19dc1d183428cef0bac0e091d503022674939462d838247540c080c31fc50d0e0e091d5030204146708e85026a4e4c61487670a9249cc38e85db15c23f8c4ee836b199507060e092350c5a1bf486a41c19fc606041a186c3063a49cc5fc8781259219dc098812b025a0abc68881a714ca07047428d39193249b233bcfe303020d0c361927317f22d743c0434386460d141a18e8524da011c64c81410ced18b60c0920b0c5a07641d18c170c42119c89b86d704ae173c0c681730f021e1c96492c31486042a37ec1810dfa04c43788d968c5b18b493946fd830204ac0c6812d03ee1bf40bb87831fc604b40fb812b031a1cbc89b46fd8a822a943108fe30856259c89b46f19fc61d8c95187610e761d9c5fc92730c4210ac89b80d30dfe01fc2a08c6a8d8f0784441467d86fe2b7a33ac3a3272919960c88a28828f051c0a482688c5b161c1758f410c8618760c087690e0a) (ReplayFast.packedGroup 6 0x7d4588803308be2b4403e855d049a0bac1c2839b06320d9c13584bd0eba19ac1468347058249048608fc7066e48fa1a3c2eb2492491c8638fcd066f196406988f085830bac2a082c10d7e3f2c862819701a62642160c2eb128a23d449f895712ba0ed407a84a50dc6120414a428d85d64484891911d051a447a128c24d05d60bbc91a801f006648bc12886bf0c4e2b4488c825d054f07cc49b425185de0934175801f006648bc03f854105c648cc0fa8469217a3f0c0cb911904ba034c065865d0383126c55a40cb84ba0c449998aa280fb01f40658d5f066d032e06582ef049a0bac00f8fc3006648bc0cb854123da48d412c879903ee189c35f8c8915a224dc49091b5054e50e2065d37100fb007c019824d00fe0bac065862700fa2b44160845903ea09441b4838503824ce41a392368383024400f807f08b207d41b48319073650f42308b11049a0bac17683e301aa07cc0e08927125a24dc49488a309f61b7c0038408868f48f47e28afb2235094600f82c1019600cc12682eb09360f9c99c9237247a3f1488d825d04a10b060658627049a0bac17782c08197007c019824d05d60bbc19b846908be48bc91a922d246242f47e191ed05d60bbc2a080cb032e09648da8a550f321e1c0fb92c316a64b1c8b64337803e093417582ef246648ec7e58461218a2c4499c912107c6034c0e042e3849a007c17582ef08ca1164919407d849a0bac177862700fa0b0691685490be2151a03ec07d003e00cc3138ad1049a0bac2308cd9217e431c86190c10d7e0cdc58893390cb60b0203ec01f0066189c568824d05d610ac0388b1106860b8c03e8201066e47dc35f91f0866f2314537895c85c701c419b86e30cb60b8a1a1c2eb223e48fc92389e31f910cde00f80330c4e2b44126807f05d60bbc9179235245a11bc35f83a10a12072447a8ce1129a2c5c7e1803711650b8e038801f0066189c568824d05d62c441609339246e48f47e289e322350b0603f801f08b207d412682eb05da0f8c1f383690632070406a81f301ea249c496893712520ed427d8336853307cc487429593160dc2146c6bf04f7157432c866b12b9093607b801e804f0934013802912050936469802b119103de119837f167a14fc1b483190b01007e17782ed003e449400f82eb05da0bbc91092ff003e0bb4177807f05d648841bf81c901ee11aa0e4c4fd0a0a0da207bc2ed05de007c175922106fe154c18585811e5a15042f585e524a647e40f9924f13f609740d583cf07a606748bc853f09be0b8c1b4401f85d60bb407b801f1f81067649488a30052233a00fc2eb01ee0bb488b824d2176072407b82eb05da118c914819d222e149c297827b003e0e141ce922515f648ac57286030bad09ee17680f705d6067488b849b07ce12e4915827b070a0e7457d922484f70bac17685411e3e09ec3c388750d1a1af435f860f244909ee17582ed086206043c2916a849b0bac07b82ed033a445c1bd807101a62c4412688e304f631540f9427b85d60bb42a08385073a19740cb9224849b0bac17681c984ae47aa0cec0f700fe0bac1768253033a07d4283850908ba42ec88b8fc101a623bc47a81c107c6072412186850d4248aa0e4c2ed05d6445c0698f1f11c650ec46380b9208506be12b81ae83830bac57281f301aa238a0cec0f705da0bac03f82531e3e15041b491170a0a3f041d4826b0eba489c0ce8ae507de2f3491591eb0a8a48a42388c89035646cc8b581d91822052421481470b4a0a3408b419d85da03dc175911707e60f8c821854710d61f0a07bc07f06fe03dc12983690a0a056e540826a81ef0dfc2a9852f0a4e0c2c1f0801f05b21602077c383069e11b2052c1f3010302e4467407d80fa1cfc31a407f8912121c040807f01de0bbc17580a5089a11542299233090e122c292852d09762c4417782eb0c1648c447588f10cb217d491688f30a921a4c2a3407f81de0bbc17580a5089a115407b922f217a114c919848b0a4a14b4215801f070a3f0c0ad88f12232065c1c2863311c21c8c5cd868711ea18ac03f415b85de0bac7e180f7217a15d4042812f236a2eac1018bc881df0bbc17580a5089a115485e8fc301a64462052c2ed05d60bbc91085250a5a029400f84b92456445c227922908a242ec2cd8fc101a603bc9128ad113b103be292852d014a007c17582ed05de4884228859b222e42ec7e080d3091623c41f3844f245230dc911865914b6489a052c52505da0bac88b82ef2442114485d844f2452122c29a8fc1075203ac0698c3711e2488c32c9371244d007e17582ed06d207d41bd837f03921224246801f0192029455e8f1f222e3f0482180470df5029617582ed1b36113473140a184e64c6451c4033874603dc190845508ce0c7460b82c1079e09ac2158323003a00cc1a4838106d230cc24d84d7046602840ad83df0fde1fc43a692a3033a0704126827b014a03bc923427b81de48f2126c0ef2491070688d911f014a44820cec5510b4a03540be819d13ca448a0ced2f501de3caa0add04f01de400a0a7cc57189a19d40a091b681ef007417780330746028407b8369063a1884558832309120f24215814f02b60d240fa835f0a0e11946378c67031a17442c68595033a492479591231f9a48f40698c07237e08dc8bb81810002259c54288350c56159a0cec2ef0b12)) (q (ReplayFast.packedGroup 6 0x132c2f185530466169416b8b41082a1aea06fc0df011d07360c6805504ca0bbc175824924ce0f140b281cb039a04ac171428781a608044174265803e4cfa060c01f063d015600f8320800f001c1b1801f07122d041bf82eb00aa03540f980c0807700ec01c889881830bac17688e3121e24ac01d83211f8101560038363003e0e245a0837f05d601540f980d517820bac1768937121e24ac2db93630b9e489202ac01f06c60e240038b4106fe0bac07580e9265a015429382cf01aa243c495803900ba228a02ac2eb05da03940f980d5121e24dc495892f054616dc27883990faa2244992862f0c4e18a44928935056208d410d403784ba228a003c37f003e0e2417582ed04ca445c02a8fc1050e001c1e48be506ae0fac24b8c05006e22640698089217500de00f836300aa0a1c1bf82eb04ca0bb47e08389000e2f941f58c0506fa445c5a0922b23d6096c1e48357092e00dc15482eb05da07dc03b808d2175001e02a828706fe0bb417582651cc60d8c00f8389168248ac88b8d691aca0bbc060852509660dc40f9892b126224bc49388a307661284004800717fa23ec45e80711535030602a828706fe0bac13282ed1f82398c00f8363286e0df478f80c1008e11dc4524037916e00dc45f4287879a15c2060c01f06c60dfc175826505da3f041be80551cc60e245a0922b222e35a46b2818d05de3c7c02388a5115222641d784f101a611145fe8807094203043f388ad112e19bc6bf85a71541099600f8363064101561b1801f064201541e4801f07120994296848f068e0faa132c01f07120dfc1298349051101561328003003e0d8c1c482eb05da0c6c1bd8287051211cc02a894712760ebc19c87cf0fc613e4a1b88ec80ab007c1b1838906f6000c18d82eb04ca0bb41bf9225050e0a245a0922b222e01542e091eb04b60aa40fb8c212176080468f9228855306342a087988513094c13584db07d50156001801f06c60c6c1bd8055050f14941d34055803e0d8c001826506fe0bac176831b222e2f6417582ed0552288414484f107221f943f587d1271a0a1c49e8055286e0ada154c2eb114a22a41d782a90cdd0ade17582ed14420a24278803707222394154c7e50fa21a0a144c2eb05de0bb44a38939129222a423b83390f9e1f5c401938d00aa50dc47480db01a61112132c00306c6007c15b831b06f60992143c3af0d0509961bf8363003e0e245a082eb05da48ac88b8d691aca169c1c083a70a4a11cc29b82c507d647ac24d825b04ca07cc495426584ca07cc493426585d60bb41d783390f9e1894401831912a6253c49786c10552099440b828705120eea18cc2ef05da1504278844508861afc3a042c588e60bac1768f1f222e0bbc2489043019202e446a88d711a20b1427883af06320ce21d3c37f06c6007c1c48b4105d60bb491591171ad235940fa825309ce0dc40f98927125624c44978477075e0ce425093c8856f169c0c68363003e0e245a0837f05d60bb42a0832107020d1c1f5837123d6123c3cc82b7034a07dc5d6434786fe007c1c48b41079212cc1298905092a0bac17691eb179a0d1a1d1c0d5073f07cc499438985d60dfc1778363003e0bb419092208707104c129437d9156251c01b88ec86f33f747f186bf1fc10dc61b8825704ba480a1b8d10906ab0964897434987e20fac2f48604868f0bac1769043245248ac78f9117019202e412d82c51722233a19bc5ed146a193218ccc5f0f9d0b8e1778e7f239e3cec7ee8047027e226a162c8d711ba18a446d42b787920d52024c2b708b21134024839b063230c418242b7a72e11642268049056d0b0659e82b784a60da2146c19314a109ee19f8379018909467ee80471cfd093617582ed04b247aa0d7c72123d906ae48389090ac223da03fc34f04d501f610182c480930df435c401f80fa007c3058048803f01f400f803300fe141c0fa81ab08be31542f784b915ca17641cd86a50d3d06ae00f8bc100fa00cc62e824d05d60bbc91791191f86065c0d584690d9e42f4a1c80d311c106ae00f8507049a0bac1778033245e3f0c0cb91190db6176415b890f010b095c8f6404980fe007c12682eb05de10ac02481f508b2119c17191191f8642f406981af23d9012603e801f049a0bac17781c904a2012457280eb010a50dc88c8fc308d204bc91991b5155647b2024c1c9003e01fc03e8033049a0bac177825115ca06ac9178f211f860eac1c48049032e09ac02084b10d6a1c7c34e878312fd09460e4807d003e094462a85ef09720e6c352869884a3093419e41ab803e01fc03e824d05d60bbc2a08ae522323c8491882510a9645b40d591ec84a30bac1778ae5006648bc7e1819724623c842a0923304a248b48f6935f04ae06ac8da879922da07dc5a942518ce600cc17582ef0aba196413d866b128623c44a884fb123a131c61a837112b21f642d7880d129612a427f895480fb01fc00f8033049a01f4128846108b2117c0fa8ad116220b041b4849b07c2094c1d583490aa20a342ae866b066e0d1a1a4c07f003e094422c81f505820d0e1b483e70a8d0cde2ae82eb0cd60cdc1a190c101a63f1a1a1c2eb06863f2c862819701950d0e17586bf04f60d0c861433785d60bb447388f511e223a447586df09ee11f426383710fb21f6c3f187b107221afc6c042c180fe007c128845908c2) (ReplayFast.packedGroup 6 0xbbc7e19119014a036c0388d71005a001c1768541010a24b4497892902f611d43c184450e3e20141158040810b0bac17780852231029617582ef1f8600b42a080850cb901de17582ef22323f0c6b88d6d005a001c2a080eb217a034c31988e711da23ac39284c708ea20f42dc85bd076e13cc14a403b803e0af4003801f0ce60bbc175824906d20e6c1d08539097a14b426e84df00ee0694550831f007606ec0c585550a56068a01dc5a50076168a03bc02d05de247c48b8919119613a425482810d5900fe0c7807705de0bac01f8249014a13740838aa10f461aea083c007007e0a2407a40a5800e00fc14480a501eb00b417580d50531029601f801f0642007c03b82ef05d600fc124800707360694550831f04f232040d185a50b3a1784295818a80ef00fc02a8007007e2b9414482eb01aa01da049c2eb05de131c2064077800e2b9404984b305de0bac01f8249095a0e6c129844d066e1b54144844d08e600b400382ef03e624b44878929125e24dc263943709e61b7c471856f154e0c7c07a8b15126a125c03b8629117a0edc03a8dd28127007c1f5408186d20e742fd403f85da0bac01f818f2456445c049818f007e029417582ed2456445c12e841703e60202064c6a30b39020617582ed2086445c78f80c90101029617582ed245600b488b83110f0e097400f854123d602942f4855107d2126c34540a585d60bb49158093805a0c443c392c323d6489c4099042807f001c00f818f05da0afc0f98371007e2bac0f881a9124500fe0c78007003e00fc176837103e60afc20a841300be01941c1826b06d224c428680c91a22238c0ce88cf01523b6a032c3cf0b0100fe01682ed03e60dc4487403b8a922c5201bc25b03a500b6016818f007600dc00393cd007e017e2a989fa807f00b401b80070616151402f4035818a2bac5f9852b091e0d72016c02d05de0bb401a81971f9d00b601a818d05de00b4095803f054600da016c0370aa600dc00f933f000e4f6c0c6806518e2070c01d85a0804f009c4538897005a2272032c0370076095201fc5a7051900ee01b800708da00ec01b8007087e123c01f8037006a169c00382ef02b60a3201fc03500760bb40cb84848077063409580350b4e00dc0348580806f00dc01a85a705d62eac01d80350b4e0634095801f00d20c7a01dc035007e16c4032803b003e09e4303807785d60e8a032c035007e16c417582ef05da48840c7922b049a0e7a01fc03f006e00d42d3818d05d601545d5803b074204bc2f7810701aa0a9a01fc037003e1e9401dc03505d60bbc0cb8fc2806f00d417582ed032e3f0201ac2eb007600d47e3803b006a0bac0c68ab723e200dc12b911c806f0bac17692250256007c8f8831f064604bc0fb813103aa1e543c98713259200dc8b88b031cd200440238f24806f0bac6cb8f24806b0bac177824905da06348f580351f8200dc17582ed160604ac0978c4b026207dc29d9042806f06448d94035807e007c17782eb04920bb47319221222e063c7e0818d23d6035404991b300ee04ac5ef8131025e07dc0ea87950f361c4c3a880370936019405a8089006a0244006403785de0bac12482ed1cc6001c9109117031e48ac7e0836903e63c7c1e38047006d01de17582ed05de09248f580072442445c0c78fc12176034c03b836903e60e9407588e280ef0bac1768fc1222e42ec06982ef2442126c1f2859b050e20bc476922903ee01dc3288241116d024e17582ef04920bb40c88fc0807f063400f82eb05da0bbc12492211cc6445c0c7922b1f820fac78f81f306ce011c5c780368077001c01f8093014a00ec0ca855706150656003803f0126029401d818d032a2a04182830b0a8a0fbc1f684b309120b6413583cf0b950656003803b15d60bbc1769179249e39c47e7905104a23cb40f4804703e2228201dc553000e00ec0ca818f082628344fd85dd06ba11b20cac03b031a0bbc1768fcf0322470417682ef1e5a0654128cc730b01065617782ed20a239c47e7804704a2137c0ca889684a3001c17782ed26ae108c062849122f215ec0c0875b0256070c44e41cd8a461494211403b8aa6063417782ed0832106c20e8fcf1ce23cb402387a3084229cc1d28b3906b600ec454419581724492052c03f032a073417782ed249a106420a82ff0826063c00389fb079e02920e6c007087d063e00f8b40812700fc003818f08da0bb400382ef249a024c1a7825306d20bb400382ef249a094c54082d907d60296176905523fa001c177924d018244a479880c90bde095c052418f807e001c0c78093032a0d3c1298369150217ea0cac00708d9063e003846d0aa60d3c00382ef05da3f3c0c6830b07e606448e08bf322f2063c1b48f2d074a449425a905110d6493a0c7c50105a2173a060c41504a609ac0e483f08127104c395405f803e0fb201fc03f0682030201fc2a3003e063413281cd063e0cfc191800727b60aa417582ef049236cc73f8fdd056e0c840958385074204c45a2805f04d6417479d818f032a12f412888a7115622bc0088895076e1c54389871701264ca43b08833219e00fc6cb856d17be13d48c3827504da051a15bc2ef05d60924151888d1fb90aa617582ef0492499a151c0070513056c20983410c620c0a0adcb3d05820e840ad41cd84ca001c17582ef039a092402482bf167a))) (q (q (ReplayFast.packedGroup 6 0x1443942a3800a34ca14cc0050de50a5600293048523001495f428f800a4c32146c00510590a2e00292cc850f00144114281800a209a13dc0050a8509d6002882480030014000426f800a30fa136c0050ded099600282e684c70014962425587fa182c87742518bd60b7a126c1e12009092621c87b684834be497340ed90b203b20f8c1f1284908be0be8a3707b22b7a115c1371dbd084e00286fe818b118406240ed992603b2106c1e3138d0816230826f253d07c60988a36838f021c5c2808a838b1d1c10a808b026213120dfc00504b20b1a050c439014106be3518688835b10e465941ab946e2edc039419d800a08120c7c55b1692063a0cac439065a2d1c965418f8ab6197c4cc93fe82b7153c5ca8b9d02ba0a2c0ad81ef085608bc4f4415b82b62cd20c2c00503fe345c37f81d70ee61e2c9ce417b82ba4fdc1e9834a82b72c3415d41258a62314ca0941078aaa08da07dc5030e7903d60028a7a81e7001415c40eda54e4a5418a8d2b024103ae0028aac819f00142b140c58bd209bc61d40c38bda3002051c0051339026e2bd8a3d0cae21c2049c9632679022621583f3177101fe257875c80ef0e1417e407586a201fa02cc46107d501560c080c2809b00145f6403f8bb60ea201dc1810db100b64078088804f00140cb9300803f161c00cc0050e01001e396809b0635001601f82eb05da0bbc0029221007629cc032801f0032009c0dd817d005a001c2a081770f064a547e780550316031401a91c1034a01344df85c1056a2a64047865321924ddc9284055804e0a3c142803f05de0bb400282eb244200ec53980650aa60064796800707a62a840ce85c306d24d3c574912504d6097425b92528077001401f82ed05de00ec35886b5004e00641759221000e356c5758ae9084500ee0138593007e0bac17682ef000a48842a98019000e356c57580298f4627ea013c03f000a0bb41778f2d0052009c149803f000a0bb417782eb2442001c0f54027800e009a014c019007e0bac17682ef000a48840df8ba101de016200cc03b007e0bac17682ef000a48842a98007003216845398291005a244c79684e3038a00a201dc03f05d60bb417780052442154c00380190b4229cc148802d12263cb40628aeb030e137439680cf0053227c01488ca803300fc17582ed05de00149108007005a244c7968019018a2bac07f872d113e00a401588cb12020a3c5b74019807e001417682ef1e5a45e40c08005007e0bbc1768007005a244c7968901038e0f4c44f802910f6232a002c07500aa007c01d801900ee0bbc1758249267e0014049812f1766028c057c169059a50e2051c077003e024c00c812f267e0bbc1758249186a0952049c077003e4cfc01d8005000e0bbc175824902c60314042c06904a9001600c82ef05d6092409681a5003204b40498077003e4cfc01d8007167a0bbc01f802d113e23e40518005001222e448882330aa6124c0d1403b80ee007c9ed401980ee029401d82ef007e00647428fe3167a00b47a0805b008e227c0578125010902be03b80a500760bbc01f80191d0a3f8c7a08047167a016c44d801f267e49b409f814123aa28fc8c640a5953e0d149ed839b0b9a31da00cc01900ee00ec17782eb049200fc0528b3d00b603ac00f8125147e2e5c177831f06424cfc1a08b15287e02bc07688ab116222bc459889b0ac218a493540af85de02bc73e88ff12b615844ae40ed85de03cc0238fdb06f203b47cb40f385de3cfc79d8f391de21afc076c14111fd03ae03b80a5167a016c00c803b172e0bbc1758249007e00b43cf801f1242227c18f933f122e0de4057804717ce3cfc314891c815f39fc35f8e8280330064052c2ef05d609240d28075005a227c04288f9012601dc53282ef007e001c9e780a30012001448888b9068202ba051ce471cfa04dc71c409380ee299417782eb049200fc016800715d62aec13d8bc7279e069426580f31b1223e444f891b123a22e42b080051cf9021603b803b05de0bac124802d000e007c0c2823127b6244c44f83b9279e059c0b181ad038604145758ce91202316401587df123d01d603b801f063e4f6c639401985de0bac124821300ea00645c3812a8033007c00c831e80eb01dc4d4820d042a084c313803b05de0bac124803f005a001c0428093003e061418f93db0642358c4898917113e028c1d08b4d01f60ee445c80ed04d6248423c88e1097a13cc03a86df1ba5024e00382ef025623f444d8aa1034e098c0dd88fb11ee00ac12c8f12810b01dc4d4820d042a084c0fb82ef05d6092401f81310256299455081a7265e18440dd8d39010a024c056867081270294098800705de06ac4618943012622c2052c131000e0bbc32b8561035622bc4a088c1012700ac53f4085805a0bbc2a08721240901de00f82eb007e0bbc01d92351f8609249178321070a0e8403b808524662b9c12c91ec810b0c7c17582ef246a0214097812d0b8a195432985e5154e2042042c02d05d60bbc2a081f7035d01de17582ef007609240d280f48077007c190803b04660e841c2803b003e0bbc1758249007e48bc03b82eb05de44647e18d711ada48bc339802d000e150405280db010a090c0bd87830f121c7c41b8751008216e41df8c7f122a245c23a891305d60bbc2638093102e1ebc3ee880d06e612a497a408585d6) (ReplayFast.packedGroup 6 0xf72229c7f70f9a106e52b931927fd092613e824908a6153499e841b1d3e3ab455982ad1d51106e13e824908a6153499e81810836119c45d8519057d106e13e824908a6153499e82ad0835114e7d8831905723f2c9d88fc8849309242a6933d032201f44fe847d08a637ac5558df688fb01f40c889fd04920604109833f0f12161c0b9825708a60ab472d424984fa01f4186824908fa3c847878aab1e52144499e447d80fa09f412481810322084c3c4817304ae257c8f64249861a09247878aab1e5211ee2af933c849306444fe818104260cfc1b982910f12161c098871b02e6363412b8e530a92092422dd33d23e90ab61bf846e8493079c3e6824510be19cc21c824904fe4ffc57884a3093e0c8c23d83af17ee195c156442196822b9421583f3090510361fe8a5684fb01f413e840d090a119421082b904261d9c3b9845b08f91216206827d00fa1194233842103222aac4e0813724d511f67ed886f1d491036063827d00fa103423284679f6a0c647f0440d80fa119413e82f104261e6c9da840d0f6a40dc555906088cb2d04572842b07e62bc44f7838506d63152221c38518a909f603e824503ce1d9c3c4879b0f8209f422184670bd611f409b886f0ef61194755447d9f6e3a9c12b8d97030211ce0ea811b02e5119e0f387cd048a1d9c222886f181a3ab2222cfb706323fa2221c27d00fa079c3fb82450f121dcc2218beb268a04dc0fb8445028610ac5ff845b88fa4cf2222c191088a06047a189cf1e29110e13e807d03ce1fdc12287890ee62fac0c88137088610e45558bff0c16483a221d2111e8e095c0c0817284fb09f406393b5083611bc1b589ef07fa3fcc18c8fba883709143c483d30632192c7dc43d39f7a273c7f7427d80fa079c3fb82450ee64ce42f58beb0c9604c41e9846f04fa28da1e9c47305720ff452b9216855b00841e98582812b115404e802c80fb025420d803300fa119c03e841b048a025401993b50c960ab47f682b91f710ab623982b91e2e0d2c72d40958836110c0198c23012a2cf45fa834527b6151418e8c7707420d9c55f80dd014a0f0434c869f055a20244e485d8888701f420d82450ee600cc08c845b090a2eac2948442890b01f420d82450f121dcc00087c10fee00cc54b848509123fb42778fe6891306442948f4503021112242c07d0bce151c23281370f5111f60c885290f51116e03e841b048a00043e087f7006604649da845b175611f415c8481856e47c223ecf27247e11e62c3833e88b74ed43c48033152e11cc7f6845b1d5511ce9da855d0f524cf415b928115564852234c7c1152d119e12287670ee61e24233813710de13bc1b98ea888cf119c1b989bd1fc9119e09a8c4108b637c2221cf231f8a110c91b4465848a00041ab87670f82075c085817d0d62188a222cbf902e6095c906441b8836111430582b924ae107c7ea441b818e11949da807d083611bc1b5837f08ce3f049148aab23d5119e233846907fa27ba237c5db0a92277433f4469a4c22aac7ea44679e2206040d482be8583060416044658c9601f222dc18105c1114e1bf85d2889f04d41b9444d84ae0b8a222d1fb083e3eca221c58703020b7a210d2051e2601547da441f826e0dca130c2611681106e8fe925d15563f4a03ec01f00f91036789920908220b6e4359036848304d41c18a74821b161c0c08241021d01f603e810d05b600cc7ee8549267a49c4555920685b73f3c16d933d24a22aac8fc42db8aba293a086c95f00fb1034086803300fa3f7409b81910a521dac964860b24de0b6c82e407d806604dc25c83cf16822cdc215807d1fde3dd4754820303024b4a03ec0551e9a01f4767410d881a04347e780551e5904360868fd300aa3cc2086c60715ca106c3038119021a107c02a8fd6883f12e45728b41090e16d422d86b503ea020220dc3f30232043402a860b1faa1c2c7af43018602106620a8080881b1034925860715ca0fcc79787a910d6414a20bc1f50b1a319a206c1190066499c7f284b9079e435c5a080d3166e10ac93c8c61180d0d460ff835088132f140b443e98b5a2d3a1f3c2590772033a1f1c201019d0f8632c81410ad90f7e3d582b687b3159464c43cf8bde08121e6c1e3078f084c28a43c58c3a0bf21dfc7ab0f410eee0cb833887732bcc19c43b783c60afa104c1cf19fa33e410443b3870a0c8c04d43b184b20ce21d5c5e927490e9e1b58ade8747080419d439f864614c21ccc1e9057d048694a92a70d9a048408f81f7031a050c43c85ce8723084c40f4389a5d60a3a1c1c2130ee50e0600087c0800b0014363437d800a211a1bdc0050ddd0de600287d286e700144c04357800a4ad2093c005024d0d46002876c869f0014393406d800a01b21a5c00512e50d260028c6884bf001412f4347800a20c21a0c00514ed054e0028152867f00144fc433b800a345a19cc00525490cde00289d6858f0014163431b800a34da18cc00516950c4600289fe860b00144d64303800a294a17fc005144d0a76002829c85fb001432142ef800a2172176c00514390bae0028a2285cf0014530416b800a05aa171c00525210b7e002898285b3001450042d1800a29a2166c00515290b1600289668537001414d42c1800a268215fc00525610af600288828573001419d42b7800a2c3a154c0051609038600280e0854f)) (q (ReplayFast.packedGroup 6 0x4cf472f41bd82620dca03dcd530bb201ea0a7c88f0549012615f83570f82012209fc32b000225b43e0842b2842133a060c42b13890126098822e808b07dc6014041946e12642bd401da67a4072004c01d001217bc25c804107e20fbc2438f79008a43941bf8c5501820f0c2c040458012010402290e7097217bc1f783f307e210ac5dc80410012257c8754045808200240c885ef09724a7c83c830321c5007602480090bde12e4022813f00920c6400485ef097201041f8801d1f2645d40c8846306064232024c13f008200242f784b9029e0fc41f78049082610541bf82571f2a0204013917c829f04fc12b8041001212e42f7800104260a640a787c10f121c7c4e784a5095a06440b983ef07e60bec1b5802b08d231520a7c13f0082113209fc009027e11f42f784b9008b0fc4215837f008904fe23e804122b600762328009801201047788f97032200740a781bd1c72011c0e79185065a04fc9b441cf808200242a4933d23160c6487441bd80820024874814f003a01040048f9704ae26cc55581f7231617ac0139187028610ac99c9185132a06f48b6414f808200248af401d808200248bc804100120074099c01f230d0436023832d027e01f65f082948083002403e8041029e12e42f781331efe3a741f883ef117610541bf84871eae3e2404081e9021904ce2f784b9032204cc76c83f107de0dfc2158049090e3b6c62a80c1070a0d3411588b483370dfc1444045938a3152020c04100fa00240228465029f3b740998f82808b01140a78f811d3a00740c0823e829f073c76d8ec5003a07f40758ee0808b01147be8ed700aa060416f858712be449c00e9138808b449476e801d0302028c8984041829e01f4004804108ca08247c1404180fa00240a7910b097217bc1f883ef0842051421583f3070a2ee418b84bf0f8e1f3419193290eea01044af8f84808306445f58041026201140108e28829f01f4004814f1f060f3c7c0414f801201f40a7819b079e08260e78edc833701f4126814f80fa002488583cf221105165a08c5508a211740fa4093a21200cc8874009829e066c7bc800905e208243d5877321c62db404990f08013066c0a78f7921ca00240cd814f041200041b987f70f8204c412a8a5721e205146af90eb0ef643ba004c14f03360824339838d21c61eac57880eb0ee60022104c19b029e439c019864b21d9066e0a782091d3a084c3b9934503364cf477281ff1dad0826104814f0302073c109876710de3e149da83b71f1108260a78f7d0267084c3c48773030219cc0c88373268a05cc09982090579073e0c0821303221dcc3c4812302e6073c15f445383020a6a126c24d08a504360868f8688a70af476d43bd8b0e47c211fc0a31f0d053e1ea814e837b17ac995933d0d9a02b4631823e829f114c0a7807d048a1dcc3c4879b06321284229814f17d606f40be83bc88af16041cf843e877b0dfc0f58581087e27ac1cfc6b526ad08fe36685eb0a2e2d3c06e8c8e836b079480e400983f200220a7c45304ae01f422b8b3303ce091418c87cd0f121e6c4e781d503ee053c0da8f931f363e741de8f98836b09143c481e70f821f34186811903220dcc0b9817d036a0e7c8469171189a050c6af933d047e145a1dec7bf02850e7e0f387c10fee06dc8c781431abe10ac5ff9190836f0ca424a41b5a2ea122c8c9414f848a1e244e781e70f820c640a780c71f39053e2ae8373026205148ba8753267905160639199276a28dc1cf919c80130a4499481e7107e046453a838d033204c43c8804106460ef40228009036a05142ae83290042053a0a2c1450eee1de44448845053e06dc2dd445788a6115c03e82450f12273c256807d1556154c2484469870a010222bc45300fa115c226d16b00fa00cc226917088af114c03c807d089a12b40008257155606443fb86f503ee0dcc24884850aba04fc22b803308d2286222bd08f230238dc8be81430a2e357c11fc457047d12462518033092112b67ca80331f35129677780331de9128e99e918089234cf48cc44858fee2c2c23487a888a701f423e84850922114c7cb807d230a01f48b6858106460dfc1b98791027e0e1471c8369096212dc03a4453892211f403e915b00fa079c2a9933d08a6459a250cf9d093f154c99e4491890a11f4248807d230a0ca417889f50f82125617c860b13a91246242847d00fa458419489f512da1f0421c877b22ce357c8b2448b8f7630343bd836b13d64672242c07d22be121423e807d22b6153499e91670913079c229448588fa01f48af89f50fee152499e916708722ffc305916488fb01f423e803322b911f603e847b84260adc8b14479a67a3a0a239d0d12762434a222cbab26be3f2a20fd33d20990236068808c84fb4cf4922426783fe0cea124c19308f106f612b847280fb09f4124807d037a099c7538e9f06f23a6a133c2130ece21bc7db8445057202b47f341bd9f8a0b04750407d849209f403e81bd04ce107c79c8f1511760ae47a2426780aa0af430589aa837b12147878f211556095c25c8f29136606f40fe84631d9901f6124827d00fa099c244841f061a11ec23e4489832201540c0821303ce1e243e687f702e6095c2a9841b267a4842133c4851e1e2aac7948267267912160c880550302084c8f787891399120e25b808088fb321c7a344678382) (q (ReplayFast.packedGroup 6 0x54c0738199019600cc509921881d746ac12391b081cf03a423080cb033207cc01980c5034a013c1ea830d04ae03ac0a8819113662cc40fb931101ce2cec279844b0fd22244166829e82a3095c8f08a5502971c1458340eb84ae2aac26b8033004e478a074c1990066031402780e9213642e40c88acf094903a612b80e921520b8c86e40e984ae2aac23e40cb818a013c0cc80331756035406585ed040a2b3c19c40cb819603a48f8823f23ed03a60749249059a46f2074caab237e091c8dc40cba13a431455590ac818b013c0cc803b018a032c01980e1a10e41f425f9082818b066402780330076038406590b5018a42e2070c199009e00cc01d80cb04ae2b3c1dd83e721bd032e2308acd0163358c9b186a9046e14ac1af83a10909013e061804e80e32f0407482b10ca901a62f6845f006600ec2958d43063e16ac1598d63046e11341af404f833200cc027806900e2440c8a09147135e444a038c199009e01a40198071242e46bc065921e80e300cc109877300e20bb44dd928480e3007c8f04069861a0664027806900e243d4075809280e30a741f1910480d3013c0cc803304261dcc10193772356097c8d8404f833200cc027806900e2451c124911280e300ec038814b03320544058831f17860c84247838507d6126c15140b1807601c40a8814b009e00cc0cc8069085602c2034c01f2481013e01d8071029600cc0cc815101c209e418f8bc30f4a01a424785e907d613542d0859d0312013a151c0d3060a0cdc4be834701722842070c42b07260b140388033033200ec0a58151061a151c6a68c1102620a8c8889115221a038404942a3876201c41008001052a0d04151883510c21c444be8c7d0d0238b2162c42b007601c40a58151097a0e1418e8c3d07920d0a058c0d3097a00041628291070a1f040fb93290e9a0c7461e812f06460f240c682f706d200f424d83050b6602c21d8c0d50682136c8f843938aaa00ea1a5c5890761092612c858919ee090619c879b15f1038632c80e0833317bc3c2803b833600ea067c25d14a903165678240807700cc01d40558402033c7f8403b861a098401d80c500aa3ee490c91ab012606440a9c58909490156062803b00aa3e447d082491d3d032e12e82e280ab031401d826100aa45a48a480cb2116030c871824722cd032e87181990196054c8b340cb966e126c0654055818a00ec130805485b306642c284a480ab097c02a4241832e129202ad1b1048242e42308f1d00aa0d2c90983931cc1090688a819904da090416c83851cc2338490940c58076098418680c508a612b48cd9153018632248cc445388a63e3c0618f7915663e72229c4bf08a5091e1238afa88a7456406183c5a1e62aac8d040c58076098400f80c51f523fc406184a11fdd031606282cd07890bb612d82ec878b43fc783858903020b240f0902a818b478c8a180c315564a1201dc261007603148b48f9115a6458c5cf83ba818b031490c8f17076f16241db439b8cda15f2062c0c51f7e116474f423fa15a035426291f4818b03142c28197094a0f1476b40c588a63c7201dc261047e137c11f803b04c20e6c7ba8ff1018a3fb47c389791d510e6e11f826107361364757423f807608fc273917121261aa49b180c506460d9c8cb90ed00b20fcc17c87c1203213be3ce881289cf08fc130825f21e6095c013423f8076098400f823f09c716241f3423fa1be450c7a780c504ae060411f9282898b13149b144d98b0e0f1201dc26109b200ec26fcf9b07363e7a01dc4d904c2137c7f880c31fde3aa4100803a89bf136413080c307363abc7fb8f8d0302080412b858717ad136613084d909be12fc06183e32331137e13084d909be030c14a828f25924b0c28981e109c629748a044e384b6506c83744df84c212fc26c44db81aa009a26cc0c3003e4a148a1820384ae0d020a9c20302a5135e2c4801889a74d8c12c84c5870a2b9a25fc259004d11662c283c4873716141f34261897217bc2a385ab16822b9422c82890d4a09841cd8368897b0b14579826c815f2ecc057812c896f07948aa44afa01e078c81643d3851a1c1414592c304ae506c1e98fac894b097419c4247870a4d8a0a5c14b048e2c0ca16812c8947096417144a183fe033a24ac7730f121aca17fcf6903ca3fd2154c2a9092a0bfa24cc115179e045a24bc267284a12560eb8c1e85bf0b7c248d2c106e503ae10180ea8917060464c4485892e00b211ac79b0f1209640bc81d3043705f4306415196a6053409582af02a2086c11a8073034d11f601390a487a315441e8422d875a08b2209c6cd18390b4e17882d28603104c18040958a4a025202fc37f00bd08862f5822088d32d842c0444d8a4a2a9a0f5c37f03d51086082800883470f0c0d140fd8aa603f206bc5ed01ad0bbe12f8fb880d301a463c42a38842113417790db1d1a0a8c835444da1b241a41518e8a8843435c74382a320c910460f0899e84bf084c12f43cf82a22eb49f48b3e876f187414643838c16465a1bec46315de022c1f9875e84a30944605434d83c20e4218bc24315510b4e61c841107fe4822152c81b240d093612680188093000402442898d32176434f4255857248fa126c37d02da27f211fc1e3185d08be05e8a5708720c8c3f782d310b20e1404d422ba67a382a104d33d1cf107f61c18b6c839f) (ReplayFast.packedGroup 6 0xa4921404584b6129c673804503a90e4e19a80b5828204ca022c045016900a62a9837f046600a45394061872601848ae8399806611ea1c9c06107263c440c0860b23fe0e6481a43938c1601841c9803b1f6a00cc1cdd20705fb0bf43828bf903023c4a1c9c03300c20d7c1c18213056e2e9c90a4383877a00621afcb3d042e154c1bf823308da32041af41aba5920c7207ac15503562eb2030c06101ea182c8bf82130f36439c40990128603181c25c830115c903d630580f482ef03bc358831a8267011c03e412983021d9c3c4879b1b2e05cc0ea8131025103d603080f5079a44aa07ac25704260ae43b3879b1e66290c6cb40e38a3203d2030c06101c605dc019803b026505de071860b006600ec00f83cd24dd038e071860b0066007c8b88ba7232d038e0a9860b04260f34019904b148e41b2036c1e5080233b49db874300da07dc21580910116425a057c047014205dc01e817f01c5018601d80610066085c05781f718460e0c00f821315ea43b21c1c3cd042600043cd81d504ae0bf489f40af815e04ba1afc1a318650186019806086934b0c30c42a78b0e0a9a1a1c5870b124a0a19fc41103a50cde4e881d2864313bc3fb431d821607b4087431b83d6132c5394311a41a485c78b8e5b087206041ec42f78c160b4a177c04d003e45f2176c01f23350bae21c843b1da50b8e12c82e18b120ac20a5c25902950b6692d8b671cf50b162c490b88567060421842b183020362153c58924310a8e2c4927a853f0e6c2bf429d8b12490a052c55508521682030cb3d068a018418f831d0a8a141455f80a5078204bc5319438852f0dbc255410386fe040a0e5cc7903963122145c009229d0a260c68385014109e680783ff229509d6195837a84c30ea40d3c5250a0a143406f40fd84021fd206ec6b101b9014610a80510e8e2ecc20481c6809b007c02680fd034e45c45728b4107e610ac5dc895f231d01ee13a92a7062a508c33040698bde4f041f7807b00d1097e21583f3084d03f61ef804d22e2461c07e909300021fdc43291970cf6182c10240fd87be03f48a98009034f079c102828c81fb0f7c8c39163009a45c407e8019040a097c1309199042a01443be85eb0b5a2ecc6af8b4f0d9e069a130c43909860f6c8c787f7175a1e740fb92b921d9097e1fe83828253063409441c5871a2bc207ec04d003e45c471d918701fa424c414866681fb007c71d9187009a45c419581c501f909061028018838b0a644b68713085610e40e291988143011c3768298809b028400f916304821d54102919b173e0132120c2f1003e1d248c380bb23324cf400f80a122c608148cd82590f560902095cb15025502ee21c837f0175092625392f48143028407ed15322c600241028009233609641468705262e3e6a050c2490b0e03f412f900f276222ec8ab80a1229d097e07e914904920dfc12f810322b103f600480fd0946087a12fc4bf1f1d092610f83df22a6406414b8009040a466c544828c848f0e34a17423f871a361207ec0fd1f3d087e10f91488177160421f832307e602ec18a42378b124562044cb4101122b9210fc0190012086e2c49168840f0ffc2d442058b12161c8cd4077865a01da050c27b25e236d48aa8557014101de03b8b8c83370e343c84199a0da182c8384175840203320abc197067d054e0f083c680e3064c2ad81ff00e105460c88174829706040bc41278aaa280a08ec36d089103ce18d8031067503ae66881d281d3078483140e784261d9c64c40e18032036e2c385890066490a06cc8510519032e12c8257210d03165708a911479030e25781e1096d02c68d68efd204221b48a44071a80e04c408e876f0ee24a8c96182e104360742034c6790d6a0a2202cc257228501560ab8112809f2774270859e809b0ee4131403b8066013402784611682030c02a803b00b23e147c58f8d153a3dec7be8f870d7e07fc0938f891876126c12c82a680b300cc026804f018601542308b4100b23fbc7d48fb909423fc202cc04d009e00ec2308b4100d2097c7df403b959a118401d817b099a358c354863b04a600b402c8d89168a0452034c04d009e030c02a846116822b34034858504b6098c14581f70e9e4c4406880b509364d8c02c83631902068c35440699f5e2acc7fb405583362b3423080b10075013e0618055009a00cc7c38055009a3df402a804f009a3dec52c80f280ab013402780551f7a3e849e5804d006603cc7dc4055809a013c01980551f520bac7ba4055809a013c02a8f7715663db202ac04f009a00cc2c383d2809f01340198261033601a40278f7d1f163e341f18f6a809f00cc0268261009e0bbc7df404f809a00cc130819b00d20c447f780551ee901360cd80330332013c038804d0bda0814070404d80e20314027819900760c340658acd01b2445487a80930322162402692c10145036601980d901b6450425f914681b72db4644877505fa450a06cd103220a134c87f40cba10a421c83e8c8920f501c601980c5034a013c0cc83d5061a07cc06580e70c4e117c2f6820500e203a484d90b52172064456784d104ba2cc4543853d0f06036c06c9295089629d4405821f0e1e081a074c5ed040a00cc56780e903220d22074d0ab214a052c06740e7818a066401980e701d246bc90b82d9243d03a60cc80c501d2039c01980eb0322))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0426783ff200102d62ab936f0aae00043fb87cd221633fc20d9112808700a400087c1042644440219107110a133c88583f315ca054c88a4043808602ce26b9114808700a47be8213056e443c1568ed7016a4432013c04326e2009a021c02700a600a402180b30282357c01481e70f9a135c8fb920b035a487a0a0c60b004d02ce0f387f70f9a00642c480ad1846482c0cb921e808700642c4860b1cc1009e02980290086009c6ff80b31f623eec000829104261f0441a92a3099e0fcc5728fbf056e053c21840b385224a8c3aa8fbf01370acc74f40278086014c014802701361eac3c4876703ce20d43e680b3028209540a5814f82fa06047878f17029e0e9c320414182820afc085895f03d905060c08f1912be053a059c58702ae02cc78740278052010c029809b0f561d9c3c481410a9a181c12a802702970afc2189361133d009e0be818112fa009c33e8f1682831eac3c4814b0336039c5fc84310281066e0f388350302053e78a802303ba302c78d414ba41e02d478c4141a41a0c04909409b828206046f5404380a600a40a780431f763ed4a0081bf1f61010e029814f0052010c8f6814b1cad010e12281e710be1f343e0819b0086083404d81e70f8209143c4823f267217ac12a88851e1e035417091f684ab3c64159921c847f0c3450a823f037e3c3c05a91ee847f483c8f983931e31026e186823f087250bc9ff83850646026c50a423fa3ea221490d420da42a47c40d9c32b037d066e0f387c10fee39747298a8317fe1dec2c484391cb239840638e5e829f014c0a78dff1f6a09143b38789056e3ee474f8181193210c47db82ad1f7d053e029814f1cae00a43d5878905fa481c7898181016a10c490282ad2415053e014820d0086079c3fb87cd061a065c0a7819b0aa60dfc2c0843f15d24cf44fd8a0d00ca0d720cdc0190aa64cf4153414f829e3c6c97f80b50be20ab490841978aa6106a0a7c311242e153420d404385321c7c0f387cd048a20f43c4838d0b0e065c0cd80cf17f208fc12383130b7a010c0a781b2841b00a40f387f70f9a09143c485531bd6060420d84311cbe4cf473041dd865a0f820e0cae504be2d020dfc3810a61052e43382d3099d02d619680b48283258415f405380a605040a58f890c163e342c4825905623a720a5c1e3057a3a720a0c14126e2050402980290c160004147821302961f343fb874f258606fc0a98fe2837f154467f81bf035a0eec7fb41bf981e0114706414b851e0a4410992c3254606fc7f1814b1d4906fe12b81d303c206fc1dd8fcc837f02ec0568f668283014c01481bf03820ae400082131c121f0426783f315ca05020e0c257058e0a447e492a30eaa3aac0a58ff4837f06fc15c80011c121f0413b84ce837f095c1638213012e05061dd8ff4812f0ae47e48fdf0aa602ec99e8ff280a7014c9b8809700a600a40a08001051e084c3e092c3037e078c96382bf02de2a0a0dfce2d099e0fcc572914502a716245da4141852a4b240a08153223e06fc309912312be446a0a9c153060207040f182c7057a25f20e0c291254645140a58ee282a7054c0f182c7057e05bc00c4153a27e12fc3aa9144828338b40f182bd1bd1025e0298029012e05049b880010f82133c1f98ae507aa190400087c1099e131c19582b90f561e6c3e683bb0c321b9418a8ddb1bb207841c583870ff905069b887ab04ae0ae400f879b0ece05041dd8153248e257c30392390916008a0a9c301067d050612b82b904aa3d2c3aa83430561025e9b8839880a7014c04b83b70c16135c89b40b3871a1b9204bc029066e014c0a9829525920a3c96180010f821f3404b832b0c8206b4267836b07fe144c10680b302820144805414b8b12052a0a0cd5f210902ce21d85330382276a04bc2952592000441a87cd079a447c059911b140e0cb40a093ff012d02ce27193b52245014e01482990e261eac3cd80010f821f3419b83b90166007c15c825703ba0a6c19584cf0c821b944b684c707160e1c23a861903c2103c3fc87ff101a1f741ba804705c6003c254830500a50a6e305827b0b1248d20eec0010f821f34937829b246209c426781dd098e0784372896d07160e1c23a881c83bb0d3c024926881670a3c3a787ab0f3600043e087cd0572095c13d81d30b1207740f081291d7e0f0419584cf0dca25b41fa83f907ae0e2c1c3884901650f063058f2a8777162413d43b980521eac3cd825703a607840948de687331eac3cd8398876f0f348994097865a15b41bd896f012d0cde0148337076e0f1c0f08c2309ae40321dbc337041a0f1a19bc3370f561e6c1db825704f6074c2c481e11846418a1dbc7ab0f36095c0e981e1025202b405d8ec0866f1eac3cd83b70572095c19b43b78f561e6c12b827b03a616240f081290822154c05d933d1d810ec612b81288733258430c415382a6383a14dce81065648c2028d3b100a10186746832b247900a6014829b22ba01842719182853700a41cc829b00520184019820507cd0ea600f84ac853700a4030803305d900a6014829b00c20e8626b92028537018401484e31e6e001482d425b958a2cac50540298052096c0308fbf076e3a7a12dc4d70052018478e818100660a6c90c402980c2007c014825b09c600cc10b9242805300a412dc4e3007600cc939851f20e100a627180330396) (ReplayFast.packedGroup 6 0x15248ca4015804e007405f80e3002a026c01380bf00521eac12b879b03aa07dc097812d175a04c400d81c7012209d42718e408037095c27190990682468200ac027017e026c0148027003a02fc07181f30f56000412b87890f361f040ea81f7176604bc096818d008a071c5e28169002a006c27191951df60ca49ea81730056268a022c25709c6465484c91a1065204fa021c029004e04a405f812b0166054c02193b1009a00043d5828f0fee1f043cd874f008a2a0c2988589065603d47204045a1de4254022919e808701343d5800110be1f3427180432341054e03c809a827f1104445941a825700a40138129017e04fc0a980010f8204ac3bd80190b12357c8cf4153827e04ac194801912da1624580413f89ae4632095c4e3232904a601380bf003a038e2719176819f1f043e68c2a817f00a405f8465017e00a4013804d16822b94243842b0c0e4dc420b80cf283e315205fc029004e007407180be81df1f34430804281c7038c07790e9009a1eac3cd825703aa07dc5d68e390c820dac23740efa76a01342a480f5267a00040778e3f03664672077c7f70f9a06b421c8bff1c79038e8b6804d0f56000442f87cd0a924cf40219174819f1f2496180ce817f007401480270c161eac3cd80cf017e43ac4859190817f000405f40cf803a009c87291731026404205fc7c1036d02d60148027009a154c99e80ef17b60c342c08ae906fe2ebc03a85230962137438c80b5005a0da4539801b025501d62418074816b0dfc2a9933d17b612c426e836903d629cc2ef8b1503160b2c304401d803a01b60148027009a0dfc97f8ae9087e10541f28080803b0074013806d0167138c8c6409b89c643ca036c02900970dfc2c0843f0646091a00ec0270052308c3d5879b003a462480a881321d10076014802700960bc443180bb0039012e3d5879b1846046404d828f25d61cd402690ef1b6a1004676883b03ca4edc3a181f703a610ac216824f028601b4025409b85e2204c3ab933d0176467204bc1e50e51020e0778196804f02cc01381291f7e162414092a301363df2013c19b0166009c04b80291f6217bc57283f31d3e060499c8a5b1f6e0ca428c89de804f009c04b80cf01061b3430385ef09722b945a080b50c7e2eb41f44083812e033c0cd80270052181c2f7830d09722b945a084872672105c62a808103920e7453384dd08e231dc34c8083173604ba04bc0970166009c01481531f6a3df407180bf1f7e129c74f8589030214cc64686f91ede08547de40bf9f6a182c7dd80f507fa3edc37483291ede02fc2878fbc81c7284c7dc40cf8166182c07185871f0e3fb44218ea8812f02cc0cd80291f623dfc04b8fcd1efe16240b540978c16025a059c20d004e04fc0678129016600a20aac589208102ce9b880f502aa097412980b284bb053c00c425382aa0a3c3a780010f820ca49ea879112da0be41b5838508560fcc1b483ed093612cc2f68a8304ba0b140ec802d0dae02742e385dd04a509762208aa304ba487a106c029027e033c094819b02aa071626b91f682ab17bc25c860707e20fbc215848715e2105c22140cf819e04fc094802908ca0552067c129033647c401481290336441c0e2842b0f561e2409f80cf168247da0f6c5eb14b6143c106413f8252009c09f802904ee07b2106c20d053509de12a80010f8209dc902832900320be42c482f7241509de12a80010f821fdc3e6801904ee357c106829b0a1e053c19482d305f10a6e85b877b2165095612a80f484ef00043e087f70f9a006413b860b029e30342c4921e84ef09dc908840d241d09de3bd8c0d243508363578865241d07b601481290f561e240cd91071e1e060421891f70c160af44cd91f2827f04a4014819b004e07b409f8155854e2a0a09fc0010f821eac09f8d5f267a15241cd82b7241a1dec90a413f80021f34106813f02aa2eb459f8549276a0f3c5228aa10c220a7a106c0010f9a0ca465a896d240e10e490b41ed8f5612020eec66900e504a60ee8027025200a40a9937101ea00043d587cd0f8214544d5832927aa09ec5c6836b0b120e1462a841081eb03d499c415383ba009c09480290f561d9c3cd851d0a2607840f687a90a8e0834305825502a641aa12ac1550bb628dc039832317e20f42106c9ab01eb05545d680f50c7a01ca0f6c7670f36144c0f0851d00021f04194827b12da0be42c481ed1abe182c83b843920c507b60f0884110960ec44e341dd8052066c3d580190ece1e6c289851d03c2412c3058589209d04a601483bf0f560f7c803825702523af20cbc1ed032d066e0ee802717b600a4186820d03350776014802701de07745ed830d0b022ba41bf8323175e0fcc12a8c23047e097e1bb920a84ab009c5ed8029061a2ba4077837f0b022ebc1f9832303ba091c885920905b63c4a123c3f3047f00043c887f708cd066e186819a83bb00a419b802717b60c340ee820d81de07b62c08ae906fe2ebc129841883bb00a4186802717b60cdc0cdc0ef032f1d5445d858115d20dfc18d8baf09ba1aec02f82d708d105de077858115d20dfc18d8177073e2eba0abc5891e39053e2c49212829716248fb41418b12398209fd20d2422091c90240b58c0e185c2da40538b123a4a021c439285e0ecc9ff402780a6009c0148e29008602d48838141221617a409f41418002)) (q (ReplayFast.packedGroup 6 0x1f60ce858906560f540f3821313ce25b432087c10ee61e6c21584f106da0dbc17c93bd07e611d41f684470bda200c6ef8de30f5d0186030807d01e6395c00082130f361dcc146933d1d0604360ff92cf02e2048a079c07d00c219ec2c380f3040e0c8c1948327064a04346f58df31be24cf451b93b51bee04c46fa81ff03ca4b52086c3ff03ce084c14780630fee1e6c39a836f17a2295c1ed81cf085610cc08681971c5d043607c825701724b640ea806b03b607dc048809901161d14604881481e7385499e8213038e387a03ec06100fa19ec10a80f31e264cf479f83191db903ce2c3832b0532079c4f3896d04e24a543e083ad06de1c3417c840505ee13c4109879b033a4ef42238807100a1f9c1ca810d01e625ac0068472842b40dc99e821320c2071e3b9879b277901f603e8060823710e44b6407d8656081c0f3896d0f8210e4298933d17750186030825f00c219ec2c4819d1d0a0cac0e38fe2802709641c882130f360a64389825913da0ce406c811b002601f4033802b05e90186030867b0b120852030c67b0b12088c12581e50b120bc41038329065601847188e9706324ec474c424ba01a388418c832b20ee06fc67f907484471624111821582aa085473042238b12088c10a82479c62090612b8390844740341a48ac884373a6c1668ec2842b0cac103420f8e6a4b62106c03b181649920f6c5ed1749071e0c887ab059a25b43b98f4121aa003409141b799fe49220d9c28f052209643cb4105820a161c2c481b703663a347498869006639ea0d9c3fd0fe6161c0d980330d920a8a0dbc3fd0fe6161c2c4854f13ee06cc7068e7b1d2607f499c807b1d3106ce2c481b703663f620dbc3fd0b1200040fe89ef0fee1f0442a8bff07ba14c4370847709d21304197832b1b4a1122082c589020a0d0c7fa8e97163600cc9318f53065603cc006896c836b2a2c1b941af946e19b403941a3806648ba0cdc58700663f720cbce2b0a9e4cf20c6c2130ee6125486e8b6d1ee905e60fe8fd482d748cc5b68fc282d33f944e78f8482b707fc07941598a9e10a40ac81a082a71b4c34784290b3d04fe99e920082570a6494a8496825336846ce8fd71cf23cd42488138824f2b84285824a809f2f4c6ab804e81eb0b7c7d940e385be3ed206bce8f04de3d2a068d26506a2480a060c223002902fe2f9815a8177123c0d1408d93ea033a01bc015006e3e3c00480371f3e1624046867b1f29023601b830d075100de01b8015011a453400f803322a50236004808d006e45740198240816b00cc11980f700be4cfc234801b05ae27c2046c037011a00cc16682ec811b0b348c14037806e005404680b5229e00248a7915f231a17cc4498cff1912462a05ac08d017602d400a93b522a202fc8a580c122ae09e426140c18be6049c67f40bf802a155c056848922ad02ee05a801509ae456205ac009002a02d410f81fd059a468205acd5f011b00dc00a808d051602d400a808d0176452c8aa83fd017e2c648ab40bfa2aa17ac8a5933910d2454205dc08d017600dc00a828a8177005405a80bf0176455a05fc49f011902d6004808d806e005405f808d016a0054060914b15b64562060c0bf016a01341669177233e00040fe87c123421dec8ca854900f64ce205ac0bf006e0054025808da29e0b348c6400d885607dc14a871105224ca4023800d061e0044007811b0122023401e400d83ee0a54388804701420d1c08d80d116be003203dc7ab0ee601ec1c28a3d15c218e40c6940d00e501ee14c85db0f220c8c563857b031a18e41254037806e1d5403d4037806e00ec8c18015229a01ec05a91810bda4bfa05ac03b016900de03d8755017e01ec00a88bb0aa6302c3d5879b006e07f48aa900f1026438201bc03721e1020e01d8082817f005410f40b386fe283421f4037a34246740da803680f700ec1778015007601ec8a680e303220d2c8ae407b816601ec06b80c104a101ee05985ed2672151c03d8191043e0d2c879825713721bd484c81f708c62bbc1078b1e80f700ec8ac914b188e162403d40b3807602cc8a69181017e038e0049182817f00ec8a680b599124572059c0b3001211948a540b381664dc405a858922b246848b4919f03fe2db43b892c319da407a05ac281254602fc05a9317173e45a205fc28126364a8c2ed854922b2452412c834b02f206340be824b0b3e1af40d740b3843e02cc2c483c522b102ce01d821f050e09ec40c87cb016a45648ab8c4722a202cc1a58b8d0bd206341c285cb22aa17449be40b583220d441a591a0816700ec8a58c4700f5026e26b925e80db135c93b405189ae494a022c01f24b9010e00c80298b0e0a72013c35d00ca27ea00ec5870b12450a00dca7300ca0c6a00ac0150cf600a200ac015004e00a400d801d043612e49e08ae508560fcc5dc895f22c10076013801522b601b400dc027002a00a400d837722d1006e00d8015004e456c8af8029003a013400087cd0fee1f04021916704aa07b40264043887230345ff9161276a459200ec029004e005400d915b1c660cac8af80010f9a1f040d6853122ce459402893b121161abc8b0401b802a009c00d84d722d1006e0148027002a457c00d80b51c65006e02680010f9a154c156933d22c2459c21c92ca802b00a40138043017e007400a85ed0a8e000407180cf09c6) (q (ReplayFast.packedGroup 6 0x4c41b9933d1fad01be0068b9d03ae0b44133806d267a4972036c60b0089004e036801301b20a3c109806f25861dcc39892cf00f901be761819d051e0cec1338ed50e6a07dc1be8f5480db004c03680d9051e084c9618773277a302c924406d833a0f5403681e705a20364147829104261f0441a92c30e361dcc9de806f00ee0ca43dd89950f220be41b6836f08ea13c422388070fce2e641ca8373026204ec08985d502fa159c6c686e31ba501de605927e80df003406c82d103da4a146a6804480db135c0ad820c8027004c0368f2b0b1209640a88ea080db004c00680d101b2079c1098f411d861fdc3e0849507fe295c7a78f5500862d0c7a44013802601b40f38295042603643fb88550e661dcc3cd9235209e4ef49248cff248e079420089a7276e1804409839100de10cc08492fa8087010c022406d89ae48aa009c2d100da004c03b809b03ce084c06c87f70f821e6c05783290ef62e8c17c40af8f1e49f46e58dcd20d616a41ee83db05f6100c409832508660a5a04dc4d724c6416c0f28371072101de006819d172a2e74022817d03ae01dc06c90df017e4a0a03bcad900ed004e00980af0136079c06c87c124f61c2483840af830a03649d89284802702bc00981e7030a1f0406c80df06520be41ff8cff20ed037e67f927e81b316240d9401389ae004a057c00d173a010c0eb8185140a0e42009c01303fa3f6203bc2c906aa4f7a036c00d00da02bc0228076815f135c929906324da49d404bc1e70f82044203bcaa50cf64932036c18519fe01b2022c15d173a2d5c0f7823b00e5010e0ae81dc801b010c00680451ca6156c03b80331cb6161c16f8dfe80ef010c00680451ca6395403b80970eaa395a04bc55b0912073a03bc043008a39541bb8e60808b15540224071820600fa022c04500860034038875500ed01c60228043001a01dc04b8033267a03cc2c382df00e2382a04bc09701b2063c05782570722075c5e381bd045502be99e8e2e812f0a6494a849708f101de14c8213252a1e6c9de933d1cd90116021800d008a084c3b9849700ee388474c809719fe3a5a04bc1e5048d01de2c48234808b39bc1668e0080871554022804300ee00cc1098773092a3c5c7dc8191014219941c29395241901de0218033008a00341c14045808601140068077016a4cf401982130ee61e6c24a8497250241bc409914080ef00cc01d81191756084c14c83030ee61e2438f811f024604f40ff81fb01c24cf403b8fcb02d64904794904d1b02360c04b81390b0e060c05740779f9207f49224043808a010c06f80770086011400691eb206647cc99e91f51916181c8f64077808a010c006807701bf1d5401fc37f15d216041858423039a14bc9a786b506ba0da401f8a7280ef01dc06f81e51eba07f420f40df8722099c12b933d224101de88f831904f9010e0068045008607141098495004e018615382df1f7101665708ae302b20b740d040438086011403080770b12161c1a18a8d03ca01641c8407784260b7c24a82351fe101860218045004f0dfc57480b30b02009c1854043808a003402182130ee6000441a87cd00c200642c4922b00ee48f2030d33900c20b34082807b245501867e68f5d1f9209640f28390808b21f4006804500c20384019837f0b022ba407b8b3d04664f3c25a80bb144a0da428180df05520632082c2cd03fa4922056c67b23d5011630581051176041402280010fee1f3405680f50252106c905858901c504a626b921e81eb480c2c480f4820b182c022800d03890116305800d008a084c26b80190ee61e6c08681b711760dfc2c08ae906160d7420e852707862d62022c3ab001a135c00c82130ee61e6c0868013276249240259276802733fc932400d8aaa003400980451caa00cc5098e5a808b0114009800d01b24cf401980190b0e03ce74881fd1c0d036610481fd1c0501160068013008a00cc26b801f1d25011626b8e7a8027004c006804501b200cc01d821300020adc3fb87c1240e0a9435540d99e2240d41098001056e1fdc8fe860723f228c40318d4523f60dac24d83690cfe0a247d940458026011499e803301b2084c00080190ee61e6c15b810d145e41ba06cc0330076084c00c87730f360adc0869270808b004c00680d901e603e499e804481f3084c3b9831903fe048c0c9912881e7084c3cd8773267a03cc00c810d20b228c492c40f3a67a00043e082130ee64ed40798531064607c409440f382f2498206cc2130c0e4cf43cd877320a249440ff8b8b19da181c92593b5249d004e006801301b2055c00c40d981a2086c019803b01b23d0455c8f4e81b316241cb82cd00763a92068cf37059a3a8a009c00d00260e84030c03300a30a9c00c4013802600ec0198051000200645178aa480a300cc54680188027004c14c8213252a1e6c60580190b120434932401380a2018406c80130b12499418c81fd1f01004e00980d11fb103663f9801915ae33fc082401380021fdc6a283ff07b613a414a873301f21f0410988770f3609644f68013093a074c06c8b2703f607e4197833303be05fc3d9406189ae416a006c00d0c0e0182006c00d00c219ec2c48e611816084c74c87730f360432006c061001a2a0c2c481571dce0c6403ecc0b1ea9003619580610cf6162403e8c0b19ee487c4b6877308820b147df800d2689) (ReplayFast.packedGroup 6 0x472c8e08ae507e63c0430380330aaa154401b91c710d64092037c37f0ba6020a034c587015a01a403791b880d3161c034858923c605941bf85d302ed01be2c3858923c601a48e780451a7a34fc815806300020a3c1b087f70f821cd426083db05f243fc274832308ee0ed478380b900de0344290806b270e089404c40d1885610ec18f91c4808b0ff402240698b0e16248f1803b0eaa12e42f791c523724f041f7842b07e62ee48eb80c700d102b62c38e4a81474cf4727401b8066085c05a82330f46006a04dc137026a3a3204bc589240502562118bcb269e0da203ac00722f6108492d406180c240b48139029084a40ba030c06106520be43e087bd0e724bac415807523ca295c8e84075812a2b1403a8f0a812b030c0f4821e80eb2b14505910280c343f48e691d91e0a45448ed8db503d22c94505405d83ca03aa02ad1a521f246cc8e191c9238e409478081e504b5007e02a8033003e429202ad09f0eaa012c850405197f24712022c60b23bd004e78c8f13110a37aa006c5db186e319c23540078026001c3058051000e182c0068d4d000d010e05c8965052100ae6af8f54804b0dcc7ec400d800e15640214007808a00cc01d855502320034009802502f60cf402e933d00c20b4c03a8097034a02542c381930146306c139817d005610ac02a80071325025690b9215241a3ee432c8191087a2d4485a80950cd5025e01d8033240e161c07140758066284c78b40618026011401d800d004a00cc2aa80d880bb004c0228051806615541688060808b1554006801300a2010c02280ad206a40dc2aa85a7267a026c81f8439132a12248194045802601442aa8043008a036c99e83df242a481c6459216808b004c00680510aaa010c022933d00ba0b4c03a91ff23f604fc32c8fb300020dcc42a8131280617fa03ac1e70f820be41949211241e322c902405d8aaa4cf42d380751e2247fc8fd91eb027e16041bf8ae90cb2287c185805d01a21e34049934f09ba064405c83690b3a170c51940758aaa01d48f691f31916116a028c0130aaa014481a8097015b0b4481d4097801a037400990330aaa169c04d832903823d6c0aa82de80a3025c00680dd00a212e405681ed00d102b600980510bde02b404b8555042612548fe808d2419014604b801300a1036e16891fc815b025c00980db01590376080808281b715543aa80d985a247c2056c097001a004c15380ad02020712056c0830159025e2aa800d0026011404180d917f615540068013008a03d400c8589029e025c90e40d997f60712068c0331f6502fe99e8e8a815f0b74a0e8498813740e4022903a80bb0c1c9ab830a804b156c59e834527360c246098493004a0172037c20f051d010e0098043074219ec2c4804b2415010e00980f5002600340f387f704be19ec2c482a702aa47dc10383ff0652295c0a78043243d004e2aa800d002605940378013001a1d5404d8075820205dc574837f0b020c8c03a8791269e2ad204dc00d002601bc3aa819d020205dc574837f0b024cf403a8523269e1c6435a836914e607ac2df81890d3a4cd45ee808f210202bc7b8407da67a44b2037c06f0b1201f42c48013001a04ac04d80d1010602fa068c589015e09047fb8cff05fd02fe02591368137004c080800c80fb44bc0578fd880df19ec26b82e7225d004e009807d00de00cc04d8587223a02bc7e3409ba67a00cc16f8f7f0232111203ec01300de036c16f80d51d42036c01d8f7f05ca1d447e68f5d04923f0a037c00d002601bc99e803b02f600cc03e8587013602bc0cd8f631fde3f94525860b1fd902be03b837281373e1c0fe914080fb0b7c1738f831eae3e2c7c283ff03fe292c69d8263062e3e22037c00d002600cc0f98119034a00ec0ce806f0b12161c5528a8d09da2b3c7a7914307fe02e40c8809504ae2cbc5498a2a80df0b7c17384d71f19004e03e801300de0a3c10992c30ee6043499e904d2242204c305924480fb19ec009806f267a48a40fe8fc080df004c037807d017e026c05785ef1816079c147821325861dcc08680cf1e8d02be147821325861dcc086933d1e8e3b040578f3e813702fc03e8013001a2e740eb85870482026c77040bf8cf601ba04dc06d001901f60378013001a01f4303829125461c6c0f387c105a219cc04d80bf04ae0e440eb8115022e04c40be83731b1a03447b180af02d10346933905d1b661eec1988997045a058205fd13122720ca443482070331026e14792c304261dcc9de82990136095c1c881d7022a04c41b981211ece3f847f480af8652081a04dc67b051e4b0c1098773277a026c0e981d1048605c40fb89c1026202bc89a913b0652081c80540af822617ac366869b0c9e037466f409b83ae06d414792c304261dcc9de82910e36079c41a87c103ae045408b813102fa363404d83290f7626543c882f90ada0db41b7847509e21b8c375822681370a640908fe880fb0a3c961800d04261dcc9de82d1173a075c0e98257001a004c036933d228101be009806f267a3cd40fe8ea280df004c303806e80ef04c412b9403072101be009806f033a0b44147800125d61f0403b925520aa49346c98d9501f20cc41ff8d4500c60f6c27484c1023901de1098773051e4b0c03b8257003204340b88123023e07dc0988115044244b203bc28f25860e4496781d7022a)))) (q (q (ReplayFast.packedGroup 6 0x2b0c0d791d88083001417c84cf0646471402091c280d7082c035407583b2051c09640738b0e28b2012c005026a1624126802480df16248d8405d8006058c7ac8eb32046285c8148047066a2612029c55502a61722027c499015e07bc0b38b56809708e411e8114809316248df40398b12475200dc5870b12478a00bc32d026500260038008800b005c00380090b12001400d8039009239bc45d8e96809316240379371248d00e600b80050072006c2c484070f52012460583ab243a3fd40fe928680931ea42c48feb24fa037c0fe92128073001c01b401b800a005c003801b006e00e42c4858722860ae415340398be600ec2c48007023200e42a48c0b009603141c285db0a920a6402481e31f7e480c0c88ac68097176c2a4804f024d00e62c4840700720af47a4403983c6484a00dc5f3000a162400b80070036014c7208e6f1c4202cc04d81e906ad006e2c4806f000e45dc89182b923ed001600b8007007200dc00285890b0e017455292430036012c56c405d8b120014019805d06fe154c2e9830706160c8c1f980731fd60b04757407384261dcc2c481910a5249b411f807480bb16240199235245616247958001058248f42a4933901de01ec92440058b12161c003805d040a0a9c7a78005151901760038589006e0174039920b01d20122039d339006601cc1ff809d03c2012204ec5490b12480c117807b243d01ce2a480330b12416c0aa8049133e357c83b81ff087203b414c405d80ba053c160815680bb162402e8f4906f23b0a02ec2c1000a41aa01cc589002e39840038e411c4200146fc402182de043a00bc021002e005201ac5870545005e0108555002e151c019803906fe0c2c57480350a5e149c032839d0102171c1f28695097500e600b80330042155410e80730072162473d40398042155400b821d00e6162473780391d2e4dc467f8e851d3210e4000899501de3a3201cc0730042155400b821d0b1239bc2f9803918163a1400087c10ef629b201cc0730042155400b821d0b1238346fc80c1006600e4746814d00b900e62c48e6f0282157419483591c6207cc12b87ab13461eec3c8878900722dda039c017006600842aa821d0c0e01a443e80731ca6395c0e78e5d1caa109472c40738042152c00b80690aaa087443e80330c0e19cc0398c15183239e46f68e771ce2398c739865907fa027435382bb01d62da41b7836d085e10d412b84aa813b079470c40738042152c00b8555043a21f430380731cca39ac7368c8b1c2d01ce43e80690aaa181c10e80731cfa02fc7448439086d01ce2aa821d10fa152c3038329014601cc04e8e810d6e236471180b783b2051c66a8ad50259028e74188691d29027643e855500e63a0432c8329000209c441a836b16c6159a039c3290235005e010810700a6182c010810700a6152c2aa801706fe1d54185835f0b020fcc19185871d2239fc05e8e74802f008400b814d0262041c029854b0aaa161c7488e8f1cd201cc3038e7e80e73a1c32c843d07fa10940928e251cea0c8c0e58353063e2fbc42984550bfa07d406440178aaa005c010406d8b0e49c2013c0330aaa009a029c58700a501a65d285eb00d101ae108842880d32e940a685e700bb01cc5df81ae80431624034802100ba4414713806b21ee01bc87d406b806643e487d85ef2672022487e405d80d200cc01090f900d2008402e804b21ed01762c4805d2209018e2a88cff23d1017601990f90c16440400087c10fee1eac429858907fa1b845ff84030a620d844f78433064a130467884aa8043008402e806900c61624728860b1c9a0ff40198e4503ce06fc3fb832914ae39242a480a280c71624031903100d60f543058ac1205a079c0df87f70652295c81480c7205d01ae019902480c700cc03183d50b12472c30591c707fe0bc4035809d1e02471c8d2805503ca15240368d41229902763058033267a152c20981a913c101ae0198f01017216248e5860b238e3e941c2839d074a01ac84f80d304da05c4132406b80d631dc0168caf018e299a035cf010172024403587370f36204c8d2406387fe162404e8f0d01720a3c0318a4106c21cd41b58323093601ac1b48091073a31da04ec3ff0dd2020c17883d50c160cf41ff806314820a541b0836b06461ccc24d8369073a0e9463b8091013a01ac13580b70d6a1392041c60b07fe429c5208c8b065242a406390a280bb01a401080330b1201742a8860b19fe46fc8e5848923d10176034802100ba46ec041855522960ae48d14083806646cc2c491bf267a46f48d19023064236d202ec0690066020c02e91c68107012c010405d8aa60dfc01985891c8a472c2e9933d087e470c8e491a507e6196412b80eb03ca4092010c06900661624010805d26e2033c0418e4500de46ca067d1e70eaa46ea041c5f3019e39448df80b30105033e3aa90231dfe1eac3b3886d17f600da02ec589236a475472392ff18460dfc2f591d1087e174c8d391d307e6473412b865900ba409a010c0690b12026401091d5015b182c8e890270f561e6c40991a6804301a40108589015a47741d591e7236209040f29030815b0ca45208589206227d420580cf0bd2479a010c2f115ca17bc5a084b907e610ac24386072672105c62a8081073a299c35a86990d3e16fc2d1877f050a1d2c0e180211772392204cc0330b12) (ReplayFast.packedGroup 6 0x7dc004832b0dca01e4320896d070a0dac2158c55028629f2004c007229646f415c8d5f2375001e0078007084200242c4905b001a001a007c005000e04d4210803306e613b2004c00f000f008c0038589033a00248b44023800e002c2c480092131003e00580050842003c5678033049a2b5a007c00f000a10841538033049a025a007c7c500090036126800480170014001800b001a154c1bf843f15d211b4011802d06ba003c059854704c20da41f28094801f002c006837f087e11b40168005000612d40d381c9001d00b61bf852f0a4e01941e1805f11762d62011c00d06fe11b421f8553001600140018b3d042e03dc05a80bb096a003e07d8368801b002c002800d006613b40078015006e113c00d400f800a002c006803300021f0401480070aaa006c2a3852b182200d40e5813102920cd45b3837b06d6024459680a4801b16242c38005005a008c00a852b00160a6400087130f8200341b5802f003a13b45468f4f24f6011c19a86c9001e0a9c0338240805f155405b878503122dd2006c0050c820032016c023002a15540058029016e062408b81d701aa0e440a54025800a011c19582990002190409987910e261f041b6836f0716003c17c847f045203c2011c00b000a008c00385550092162400390311e1a3ebc88291cb008e02e4195829102661c6c09889c2804700140058037004616248188f0d1f5e44140c080470085008e01b800b0049003600280030b120b62005c00d0016182c011855306fe07ac2d086b7002a019407f80b70a56178a011c00b001a008c0ec8031002a335403485550a961e145b58117022609a40eb81310d6e0a0c6838aff06d60d942e8869d0b8204bc0fb802d13de0cec17b402d80020cec41a91ef23e615a48fa402380160054006855516d6045c295941d03de1adc2d283cb15fd002e006800900160104150851b00460e141b189eb009600b4017805100762b941f98058805f014c002804707fa0a44050834706c21c6c054816d005d00b64f581eb0eaa115a011c009001600340a280510046014c2a9837f15d210fc4f5809480470024305804b07fa0d8437389ee80170174006800b004600b41b3806b0b322abc2a3402d806200240028003007e00cc56f860b06d20e141d2805b267a169435a808100e600b404f8af700aa013c3c8832d00c246da039c42b15e2015202dc5450b15008e2d085c70b9215141b38a6b0d41002e002800900ba000c0068031007e0a549648adf0c16002c2d185a10d6a1a4414985550046020401b853500b60cf457b838f0639002e36886cd00ba2f0436980050066000c0068031007e0a549648adf06b2182c1ad85dd0b7e17041b484b10d2a09ac3c28077006e058c10c809f00150176006836306ca01cc2a380750b2201fc02e869c80ff0014001803306fe00341b1836500e6151c03a85db06b24cf414a92c9162e182c36985c117821b440fa8077043206c4118809f006e002e005816d063901de5d8808680eb167c34785c680e715142cb858d0d3e29ac2e5406b8d2e017653585ce806312e42f7814527820fbc17483a5073a1a940dc85a2801b00243398005000600341ea803b0eaa12e42f78ae5168211740a283f308a207d41c2803100b2020499c839d00fe0d646b98bfb0c0e00dc02e802300d643dc43580ce80d7001436e809921f1016600280530dba161c8e24031801a17bc3c28014801b003400a818900d601d402c817d0b0e00c41de922f223a095c122878918ca05ca018c00d002a14ac0c4806b00ea01642c3807b0aaa05f4002807700e6481c9338fdd04ae0cd4018813280ef161c00a80050006022c1fe80770c163fb417980d681170e2400a852b000a00041ed87c108560be4055832306560c7c92a40778b0e155400283fd0c163fb490a913f00ee04ca018c031072101ee0028f2500f63d0c19a81bf0c163d2a02cc0150aaa14ac2a5800500060dfc1af858115d20c2c1ae83230a4e243401680911b122f1c098805880f7161c79d40738b0e44c202cc37b000901167c28f811f1206547c5400d82fa0024006855306fe1604185832307e600fc1508051008a0d8410b849b01760da2028c587239d0116122823f0f120142020c58721fd00fe2a98005000600cc611803e801b002400690fb0b0e473c0568098801b00240be8041001a0a84029829125460a64953887d0a96012c0228ba700a1014e2c391b88097161c8ef4045800a01141c691b9035a4782022c0050dca50bc8de400d801201040c38555000a000c019933d10fa0a6414792a725864bac02284290da6003424c81d70096014c0fb82af03a2173c8d18c252349014e019808f010e12342358c670b2a0722025c4290da61e1415a82ab00a6173c2c983670d39003601985db00b200342e483a5137e2d6a022c1b100962bdc9fc808a80830014001800902fa00dc02080450bb6182c14a92c9021632643ac8c45057243f2022c2bf0c1601ca020c037000a000c004817d0082062c16a8bd302be161c02290ff2356095c692860b1459011600280031586182c14a81af0355010616782d705ba06ec0e18587001205f403d8041008a00cc783407b800a46e456180e70c1606bc8db40458b0e0024002804100663ea41c9860b23ae1524063829e8083161c0be80050c16091400087670f823264020804507fa)) (q (ReplayFast.packedGroup 5 0x9040eb81150262006c3aa80708037005c2c3801b1e863c94044807a80370a6438985870016001400d90c121ae31f47ba401b84ae084c3cd8587283600347f740178b0e002c78b90b5001a3ee2009c0050a5615540058003006e181c3c2860b182204c400087c10022285400981331ede25bc7da401380263c3a008c2130f36095c00d400f800a14ac2a5800b05324a9c0079083228244e41968056801f001414c87130a56152c2aa800b006e181c3c2860b182204c4007896d0022005c02380451f05005e1758edc801f0cac196911a8013001c00280150b1200240078ee70f0a3e34608852b0262005c89e400f8016084c3cd800f058a2b3c065801b848207540eb81f70aaa045408b812f0292067c214400f84261e6c2c48587001e3fc42c48555000a000c7df825728363fdc67f8c0b004e3fd47f187071f99003e00285890b0e155400182990e7600340ab8f4f01fa00ac7aa80271ea6302c79587071e81003614c871f01a600140238347007a0e140b6817104de1b9c1824009801600542aa81f3000a0dc456c8ad71e6e44bc0608fd90532011c069871f12ee0d1c01e80e50585001e00680090aaa001c005800500061624007801b00de00848e590ab04ae1eac3cd941b23d233fc60591e7004e00e43838048801f00340048555000e002c012802f001e427c00f909d267a00c2007c587000e003c8e2802300a247843aa85ef03da014c04691d6801f1554003933d006e00d410990f9001e472201bc755007d00d600387ab0f3600c487b93ed237900c614c92a7000e002c002832b0c821b944b6836b070a3154331402f800e181c8d34025801a00242aa8007000a009401791a5267a25bc8d7832b0912468a012c00b000e333c666909f003e42747648083004a1322017c0090aaa4cf400583d50b0e00340038663005e440c8f08079007e46f2017c589000e182c01790f919e233d488087b704fe25bc59083fb07ee13ac1d784aa805f095c016cc512835008e2c38007238a01043d5800f84ae029a006c009000e002c019801b0a9601042c390a52356080c8f04009800e00240198041000e0024019858722a646ac12b834d20550026003800b0012427c8d2914d04261e6c87c82570572506c8e38d5f23910026004800d001e008600385892209003e00390e10f561d9c305910103c60084163400d800e43d2004c007001201bc10987670c16001c0584009800e002c00490890b12095c85582c70c16429a004c0070012095c11b800704261e6c163941b0b12018c8f3400984ae001c004804d058e182c0254009800e002461180c307210026002821305321e6c953941b03aa) (q (ReplayFast.packedGroup 3 0x2c2c39217216a481c21e92148003001c00180150012182c2a580050b0e00cc01d800d00662e9c0008a2f20d900362c3800b00da49bc86787e1074500162c38007000600ec00a800906be00cc2a5800b000a43040d1924102ea4122004c0070006005401982a7001200a451f80850b010026019803b00162b3c55280790039000e0038009002a000c2c3800b001a42bc8408011219500362c3855500160014006809300fa44a45fd8201006e44940668a08801b003c7d9800d1e21003e2c3854b04ae003c03c802d24ba00dc914400f8a961554109879b2836181c92840038b0e003c00980050a56152c2aa8003002e) (ReplayFast.packedGroup 0 0x6400380030012182c01d80150a9600cc1af8001077a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34836 : (runProg 6 (evenMask 217) (s34836,get4 s34836 0) p34836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 10] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6671 := (m.poolC false [51, 60] [63] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 60] [63] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h69 h74 h85 h89 h101 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u101 (R u69 (R u65 Z227 65) 69) 101)
  have u71 := (R u101 (R u69 (R u65 Z233 65) 69) 101)
  have u77 := (R u101 (R u69 (R u65 Z238 65) 69) 101)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u118 (R u113 (R u101 Z2713 101) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s34836 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),Z3715,(R (R (R Z7191 u74 74) u77 77) u89 89),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17)⟩,⟨Z1376,Z5062,(R Z7703 u89 89),Z1376⟩,⟨Z2146,(R Z5958 u71 71),Z2146,Z2146⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6738 u71 71),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z544,Z3876,(R Z7298 u77 77),Z544⟩,⟨(R u32 Z1535 32),Z5213,Z7849,(R u32 Z1535 32)⟩,⟨(R u48 Z2259 48),(R Z6148 u71 71),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3119,Z6866,Z3119,Z3119⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4315,(R Z7420 u77 77),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1755,Z5459,Z1755,Z1755⟩,⟨(R u112 Z2430 112),(R Z6310 u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3326,(R Z6962 u70 70),Z3326,Z3326⟩⟩,⟨⟨(R u21 Z1101 21),Z4785,Z7537,(R u21 Z1101 21)⟩,⟨(R u118 (R u101 Z1958 101) 118),Z5636,(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨(R Z2678 u115 115),Z6561,(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3517,(R (R Z7073 u71 71) u77 77),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3764,(R (R Z7216 u74 74) u89 89),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1419 32),Z5089,Z7734,(R u32 Z1419 32)⟩,⟨(R Z2184 u74 74),Z6014,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z2996,(R Z6763 u74 74),Z2996,Z2996⟩⟩,⟨⟨(R Z614 u74 74),Z3999,Z7325,(R Z614 u74 74)⟩,⟨(R u32 Z1580 32),Z5262,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2305,(R (R Z6192 u74 74) u89 89),Z2305,Z2305⟩,⟨(R Z3157 u117 117),(R (R Z6891 u70 70) u71 71),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4419,(R Z7451 u77 77),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5526,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2471 48),Z6374,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3385,(R Z6994 u70 70),Z3385,Z3385⟩⟩,⟨⟨(R (R Z1195 u71 71) u85 85),Z4848,Z7566,(R (R Z1195 u71 71) u85 85)⟩,⟨(R u101 Z2014 101),Z5716,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6595,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,⟨Z3575,(R (R Z7096 u71 71) u89 89),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3826,(R (R Z7247 u74 74) u89 89),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1458 96),Z5125,Z7764,(R u96 Z1458 96)⟩,⟨Z2209,(R Z6050 u70 70),Z2209,Z2209⟩,⟨Z3032,Z6805,Z3032,Z3032⟩⟩,⟨⟨Z680,Z4107,Z7358,Z680⟩,⟨(R u32 Z1633 32),Z5312,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2350 48),(R Z6228 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3225,(R (R Z6915 u70 70) u74 74),Z3225,Z3225⟩⟩,⟨⟨Z1005,Z4607,(R Z7484 u77 77),Z1005⟩,⟨Z1846,Z5548,Z1846,Z1846⟩,⟨(R u49 Z2500 49),Z6436,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3432,(R Z7021 u70 70),Z3432,Z3432⟩⟩,⟨⟨(R u96 Z1236 96),Z4904,Z7598,(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),Z5768,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2822,Z6648,Z2822,Z2822⟩,⟨Z3641,(R Z7128 u71 71),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z405 u70 70),Z3857,(R Z7276 u74 74),(R Z405 u70 70)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5160,Z7794,(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2230,(R Z6100 u70 70),Z2230,Z2230⟩,⟨Z3074,(R Z6838 u89 89),Z3074,Z3074⟩⟩,⟨⟨Z742,Z4199,(R Z7398 u77 77),Z742⟩,⟨(R u96 Z1654 96),Z5394,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2388 112),Z6272,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6942 u70 70) u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1037,Z4737,(R Z7516 u89 89),Z1037⟩,⟨(R u101 Z1899 101),Z5579,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2646,(R Z6530 u89 89),Z2646,Z2646⟩,⟨Z3489,(R (R Z7046 u71 71) u74 74),Z3489,Z3489⟩⟩,⟨⟨Z1315,Z4969,Z7628,Z1315⟩,⟨Z2110,Z5847,Z2110,Z2110⟩,⟨(R u118 Z2879 118),Z6710,(R u118 Z2879 118),(R u118 Z2879 118)⟩,⟨Z3679,(R Z7156 u71 71),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3722,(R (R Z7199 u74 74) u77 77),Z160⟩,⟨Z1385,Z5066,(R Z7715 u89 89),Z1385⟩,⟨Z2155,Z5967,Z2155,Z2155⟩,⟨Z2982,(R Z6745 u71 71),Z2982,Z2982⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3880,Z7307,(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1549 96),Z5230,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2273 112),(R Z6160 u71 71),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3127 u57 57),Z6871,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4359,(R (R Z7435 u77 77) u89 89),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5492,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2434 112),(R Z6326 u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3333,(R Z6968 u70 70),Z3333,Z3333⟩⟩,⟨⟨(R u118 Z1139 118),Z4792,Z7549,(R u118 Z1139 118)⟩,⟨Z1987,Z5662,Z1987,Z1987⟩,⟨(R u49 (R u21 Z2699 21) 49),Z6568,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3524,(R (R Z7079 u71 71) u77 77),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z262,Z3771,(R Z7221 u74 74),Z262⟩,⟨(R u32 Z1430 32),Z5100,Z7739,(R u32 Z1430 32)⟩,⟨(R Z2188 u74 74),Z6022,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3005,(R (R Z6782 u77 77) u89 89),Z3005,Z3005⟩⟩,⟨⟨Z622,Z4019,Z7330,Z622⟩,⟨(R u96 Z1600 96),Z5266,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2316 u37 37),(R Z6200 u74 74),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R Z3180 u54 54),(R (R Z6897 u70 70) u71 71),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4519,(R Z7457 u77 77),(R (R Z984 u81 81) u115 115)⟩,⟨Z1821,Z5531,Z1821,Z1821⟩,⟨(R u112 Z2475 112),Z6390,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3393,(R Z6999 u70 70),Z3393,Z3393⟩⟩,⟨⟨(R Z1199 u71 71),Z4854,(R Z7582 u89 89),(R Z1199 u71 71)⟩,⟨(R Z2028 u71 71),Z5733,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨Z2789,Z6600,Z2789,Z2789⟩,⟨Z3614,(R Z7103 u71 71),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z357,Z3830,(R Z7253 u74 74),Z357⟩,⟨(R u21 Z1474 21),Z5137,Z7768,(R u21 Z1474 21)⟩,⟨Z2214,(R Z6064 u70 70),Z2214,Z2214⟩,⟨Z3041,Z6812,Z3041,Z3041⟩⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u77 77),Z4131,Z7363,(R (R (R Z719 u70 70) u74 74) u77 77)⟩,⟨(R u32 Z1642 32),Z5339,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2360 48),Z6238,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3235,(R Z6919 u70 70),Z3235,Z3235⟩⟩,⟨⟨Z1017,Z4635,(R Z7490 u89 89),Z1017⟩,⟨Z1852,Z5563,Z1852,Z1852⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6448,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3437,(R Z7026 u70 70),Z3437,Z3437⟩⟩,⟨⟨(R u96 Z1244 96),Z4913,Z7603,(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),Z5775,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2835 u115 115) u117 117),Z6668,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3647,(R Z7134 u71 71),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z478,Z3862,(R Z7281 u74 74),Z478⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5178,Z7820,(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2235,(R (R Z6110 u71 71) u77 77),Z2235,Z2235⟩,⟨Z3080,Z6844,Z3080,Z3080⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z4223,(R Z7404 u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u96 Z1658 96),Z5405,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2402 48),Z6288,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6946 u70 70),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1041,Z4751,(R Z7521 u89 89),Z1041⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z5584,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6535,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3496,(R (R Z7052 u71 71) u74 74),Z3496,Z3496⟩⟩,⟨⟨Z1327,Z5001,Z7632,Z1327⟩,⟨(R Z2130 u97 97),Z5862,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2927 113),(R (R Z6716 u70 70) u77 77),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3686,(R Z7161 u71 71),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3739,(R Z7205 u74 74),(R (R Z164 u2 2) u3 3)⟩,⟨Z1403,Z5070,(R Z7721 u89 89),Z1403⟩,⟨Z2162,Z5990,Z2162,Z2162⟩,⟨Z2986,(R Z6750 u74 74),Z2986,Z2986⟩⟩,⟨⟨Z565,Z3885,Z7313,Z565⟩,⟨(R u96 Z1560 96),Z5240,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2280 112),(R Z6170 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3134,Z6879,Z3134,Z3134⟩⟩,⟨⟨Z920,Z4383,(R (R Z7441 u77 77) u89 89),Z920⟩,⟨(R Z1787 u3 3),Z5514,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2456 48),(R Z6340 u77 77),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3351,(R (R Z6983 u70 70) u89 89),Z3351,Z3351⟩⟩,⟨⟨(R u21 Z1160 21),Z4816,Z7554,(R u21 Z1160 21)⟩,⟨(R Z1998 u37 37),Z5689,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨(R u118 Z2774 118),Z6580,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3540,(R (R Z7084 u71 71) u89 89),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3794,(R Z7226 u74 74),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1444 96),Z5111,Z7751,(R u96 Z1444 96)⟩,⟨Z2193,(R (R Z6034 u70 70) u74 74),Z2193,Z2193⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6792 u77 77),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4039,(R Z7346 u89 89),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1604 96),Z5287,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u101 Z2329 101),(R Z6210 u74 74),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨(R u118 Z3189 118),(R (R Z6903 u70 70) u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z989,Z4535,(R Z7470 u77 77),Z989⟩,⟨Z1832,Z5536,Z1832,Z1832⟩,⟨(R u112 Z2479 112),Z6400,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3399,(R Z7005 u70 70),Z3399,Z3399⟩⟩,⟨⟨(R u32 Z1215 32),Z4869,(R Z7587 u89 89),(R u32 Z1215 32)⟩,⟨(R u48 Z2038 48),Z5746,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2796,Z6632,Z2796,Z2796⟩,⟨Z3618,(R (R Z7118 u71 71) u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z372,Z3847,(R Z7258 u74 74),Z372⟩,⟨(R u21 Z1480 21),Z5141,Z7780,(R u21 Z1480 21)⟩,⟨Z2219,(R Z6076 u70 70),Z2219,Z2219⟩,⟨(R Z3049 u115 115),Z6817,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z724,Z4151,Z7380,Z724⟩,⟨(R u96 Z1646 96),Z5368,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2364 48),Z6244,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3251,(R Z6929 u70 70),Z3251,Z3251⟩⟩,⟨⟨Z1022,Z4663,Z7495,Z1022⟩,⟨Z1859,Z5569,Z1859,Z1859⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6506 u89 89),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3447,(R Z7034 u70 70),Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4930,Z7615,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),Z5787,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2840,Z6692,Z2840,Z2840⟩,⟨Z3654,(R Z7139 u71 71),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z512,Z3868,(R Z7289 u74 74),Z512⟩,⟨(R u32 Z1521 32),Z5185,Z7828,(R u32 Z1521 32)⟩,⟨Z2240,(R Z6120 u71 71),Z2240,Z2240⟩,⟨Z3104,Z6849,Z3104,Z3104⟩⟩,⟨⟨(R Z775 u71 71),Z4243,(R Z7409 u77 77),(R Z775 u71 71)⟩,⟨Z1712,Z5417,Z1712,Z1712⟩,⟨(R u48 Z2406 48),(R Z6297 u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3318,(R Z6952 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u21 Z1057 21),Z4761,Z7527,(R u21 Z1057 21)⟩,⟨(R (R Z1945 u37 37) u54 54),Z5599,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨Z2670,Z6543,Z2670,Z2670⟩,⟨Z3503,(R Z7059 u71 71),Z3503,Z3503⟩⟩,⟨⟨(R (R Z1357 u74 74) u89 89),Z5011,(R Z7693 u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5875,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R Z2942 u89 89),(R Z6725 u70 70),(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3701,(R Z7169 u71 71),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3760,(R Z7211 u74 74),Z186⟩,⟨(R Z1408 u89 89),Z5077,(R Z7729 u89 89),(R Z1408 u89 89)⟩,⟨Z2170,Z5995,Z2170,Z2170⟩,⟨Z2991,(R Z6755 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z590,Z3983,Z7319,Z590⟩,⟨(R u32 Z1575 32),Z5258,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2287 112),(R Z6180 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3152 u117 117),Z6883,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z936,Z4403,(R Z7446 u77 77),Z936⟩,⟨Z1796,Z5521,Z1796,Z1796⟩,⟨(R u48 Z2462 48),(R Z6358 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3373,(R (R Z6989 u70 70) u89 89),Z3373,Z3373⟩⟩,⟨⟨Z1167,Z4831,Z7562,Z1167⟩,⟨(R Z2003 u37 37),Z5706,(R Z2003 u37 37),(R Z2003 u37 37)⟩,⟨(R u118 Z2778 118),Z6590,(R u118 Z2778 118),(R u118 Z2778 118)⟩,⟨Z3559,(R Z7089 u71 71),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z310,Z3821,(R (R Z7242 u74 74) u89 89),Z310⟩,⟨(R u96 Z1451 96),Z5117,Z7756,(R u96 Z1451 96)⟩,⟨Z2203,(R (R Z6042 u70 70) u77 77),Z2203,Z2203⟩,⟨Z3026,Z6799,Z3026,Z3026⟩⟩,⟨⟨Z676,Z4067,(R Z7352 u89 89),Z676⟩,⟨(R u96 Z1608 96),Z5304,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u101 Z2338 101),(R Z6222 u74 74),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R u118 Z3202 118),(R (R Z6908 u70 70) u74 74),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z995,Z4559,(R Z7475 u77 77),Z995⟩,⟨Z1840,Z5540,Z1840,Z1840⟩,⟨(R u112 Z2483 112),Z6424,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3420,(R Z7016 u70 70),Z3420,Z3420⟩⟩,⟨⟨(R u32 Z1221 32),Z4896,Z7593,(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),Z5752,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2810 u51 51),Z6642,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3633,(R (R Z7124 u71 71) u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z3852,(R Z7263 u74 74),(R (R Z400 u70 70) u71 71)⟩,⟨(R u21 Z1484 21),Z5146,Z7785,(R u21 Z1484 21)⟩,⟨Z2226,(R Z6092 u70 70),Z2226,Z2226⟩,⟨Z3054,(R Z6833 u89 89),Z3054,Z3054⟩⟩,⟨⟨Z738,Z4171,Z7386,Z738⟩,⟨(R u96 Z1650 96),Z5376,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2378 112),Z6255,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3261,(R (R Z6936 u70 70) u77 77),Z3261,Z3261⟩⟩,⟨⟨Z1028,Z4711,Z7500,Z1028⟩,⟨Z1867,Z5575,Z1867,Z1867⟩,⟨(R u113 Z2557 113),(R Z6522 u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3456,(R (R Z7040 u71 71) u74 74),Z3456,Z3456⟩⟩,⟨⟨Z1309,Z4939,Z7620,Z1309⟩,⟨(R Z2105 u9 9),Z5834,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z2866 u54 54),Z6705,(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3671,(R Z7144 u71 71),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z531,Z3872,(R Z7293 u77 77),Z531⟩,⟨(R u32 Z1531 32),Z5192,Z7838,(R u32 Z1531 32)⟩,⟨(R u48 Z2249 48),(R Z6132 u71 71),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3109,Z6854,Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4259,(R Z7414 u77 77),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5436,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2410 48),(R (R Z6305 u77 77) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3322,(R Z6957 u70 70),Z3322,Z3322⟩⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4775,Z7532,(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u101 Z1951 101),Z5621,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2674,Z6556,Z2674,Z2674⟩,⟨Z3510,(R (R Z7068 u71 71) u77 77),Z3510,Z3510⟩⟩,⟨⟨Z1362,Z5058,(R Z7698 u89 89),Z1362⟩,⟨Z2141,Z5943,Z2141,Z2141⟩,⟨Z2962,(R Z6730 u70 70),Z2962,Z2962⟩,⟨Z3707,(R Z7178 u74 74),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3716,(R (R Z7192 u74 74) u77 77),Z141⟩,⟨Z1380,Z5063,(R Z7704 u89 89),Z1380⟩,⟨Z2150,(R Z5962 u74 74),Z2150,Z2150⟩,⟨Z2973,(R Z6739 u71 71),Z2973,Z2973⟩⟩,⟨⟨Z548,Z3877,(R Z7303 u77 77),Z548⟩,⟨(R u96 Z1546 96),Z5217,Z7850,(R u96 Z1546 96)⟩,⟨(R u48 Z2260 48),(R Z6154 u71 71),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3120,Z6867,Z3120,Z3120⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4335,(R Z7421 u77 77),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1759 u97 97),Z5484,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2431 112),(R Z6314 u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3327,(R Z6964 u70 70),Z3327,Z3327⟩⟩,⟨⟨(R u21 Z1103 21),Z4786,Z7538,(R u21 Z1103 21)⟩,⟨(R u118 Z1962 118),Z5650,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R Z2679 u115 115),Z6563,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3519,(R (R Z7075 u71 71) u77 77),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3765,(R Z7217 u74 74),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1420 32),Z5091,Z7735,(R u32 Z1420 32)⟩,⟨(R Z2185 u74 74),Z6016,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2997,Z6772,Z2997,Z2997⟩⟩,⟨⟨Z616,Z4007,Z7326,Z616⟩,⟨(R u32 Z1581 32),Z5263,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2308,(R Z6193 u74 74),Z2308,Z2308⟩,⟨Z3158,(R (R Z6892 u70 70) u71 71),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4427,(R Z7452 u77 77),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1818,Z5528,Z1818,Z1818⟩,⟨(R u112 Z2472 112),Z6376,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3386,(R Z6995 u70 70),Z3386,Z3386⟩⟩,⟨⟨(R Z1196 u85 85),Z4849,(R Z7578 u89 89),(R Z1196 u85 85)⟩,⟨(R u101 Z2015 101),Z5720,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6596,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,⟨Z3579,(R Z7097 u71 71),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3827,(R Z7248 u74 74),(R (R Z326 u3 3) u5 5)⟩,⟨Z1466,Z5127,Z7765,Z1466⟩,⟨Z2210,(R Z6052 u70 70),Z2210,Z2210⟩,⟨Z3035,Z6808,Z3035,Z3035⟩⟩,⟨⟨Z690,Z4111,Z7359,Z690⟩,⟨(R u32 Z1636 32),Z5330,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2351 48),(R Z6230 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3228,(R (R Z6916 u70 70) u74 74),Z3228,Z3228⟩⟩,⟨⟨Z1014,Z4611,(R Z7485 u77 77),Z1014⟩,⟨Z1847,Z5549,Z1847,Z1847⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z6440,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3433,(R Z7023 u70 70),Z3433,Z3433⟩⟩,⟨⟨(R u96 Z1238 96),Z4906,Z7599,(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),Z5770,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2823,Z6652,Z2823,Z2823⟩,⟨Z3642,(R Z7130 u71 71),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z471,Z3859,(R Z7277 u74 74),Z471⟩,⟨(R (R Z1514 u85 85) u89 89),Z5167,Z7795,(R (R Z1514 u85 85) u89 89)⟩,⟨Z2231,(R (R Z6102 u71 71) u74 74),Z2231,Z2231⟩,⟨Z3075,Z6839,Z3075,Z3075⟩⟩,⟨⟨Z747,Z4211,(R (R Z7400 u77 77) u89 89),Z747⟩,⟨(R u96 Z1655 96),Z5399,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2390 112),Z6280,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6943 u70 70) u77 77),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1038,Z4740,(R Z7518 u89 89),Z1038⟩,⟨(R u101 (R u69 Z1901 69) 101),Z5580,(R u101 (R u69 Z1901 69) 101),(R u101 (R u69 Z1901 69) 101)⟩,⟨Z2647,(R Z6532 u89 89),Z2647,Z2647⟩,⟨Z3491,(R (R Z7049 u71 71) u74 74),Z3491,Z3491⟩⟩,⟨⟨Z1316,Z4980,Z7629,Z1316⟩,⟨Z2112,Z5851,Z2112,Z2112⟩,⟨Z2891,Z6711,Z2891,Z2891⟩,⟨Z3680,(R Z7157 u71 71),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3724,(R (R Z7200 u74 74) u77 77),Z161⟩,⟨Z1394,Z5067,(R Z7717 u89 89),Z1394⟩,⟨Z2156,(R Z5970 u77 77),Z2156,Z2156⟩,⟨Z2983,(R Z6746 u71 71),Z2983,Z2983⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3881,(R Z7309 u89 89),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1556 96),Z5231,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2274 112),(R Z6162 u71 71),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3130 u57 57),Z6872,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4371,(R (R Z7437 u77 77) u89 89),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5506,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2435 112),(R Z6328 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3335,(R Z6969 u70 70),Z3335,Z3335⟩⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z4798,Z7550,(R (R Z1142 u70 70) u85 85)⟩,⟨Z1995,Z5665,Z1995,Z1995⟩,⟨(R u118 Z2771 118),Z6574,(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3525,(R (R Z7080 u71 71) u77 77),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z263,Z3773,(R Z7223 u74 74),Z263⟩,⟨(R u32 Z1431 32),Z5104,Z7740,(R u32 Z1431 32)⟩,⟨Z2189,Z6026,Z2189,Z2189⟩,⟨Z3006,(R Z6787 u77 77),Z3006,Z3006⟩⟩,⟨⟨Z628,Z4027,Z7331,Z628⟩,⟨(R u96 Z1601 96),Z5267,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2319 u37 37),(R Z6205 u74 74),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3181,(R (R Z6898 u70 70) u71 71),Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4523,(R Z7458 u77 77),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1822,Z5532,Z1822,Z1822⟩,⟨(R u112 Z2476 112),Z6392,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3394,(R Z7000 u70 70),Z3394,Z3394⟩⟩,⟨⟨(R (R Z1200 u71 71) u85 85),Z4857,(R Z7584 u89 89),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2030,Z5743,Z2030,Z2030⟩,⟨Z2790,Z6629,Z2790,Z2790⟩,⟨Z3615,(R Z7104 u71 71),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z359,Z3831,(R Z7254 u74 74),Z359⟩,⟨(R u21 Z1475 21),Z5138,Z7776,(R u21 Z1475 21)⟩,⟨Z2215,(R Z6066 u70 70),Z2215,Z2215⟩,⟨Z3044,Z6814,Z3044,Z3044⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4135,Z7366,(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1643 96),Z5343,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2361 48),Z6240,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3236,(R (R Z6921 u70 70) u89 89),Z3236,Z3236⟩⟩,⟨⟨Z1018,Z4639,Z7491,Z1018⟩,⟨Z1854,Z5564,Z1854,Z1854⟩,⟨(R u113 Z2550 113),(R Z6494 u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3439,(R Z7031 u70 70),Z3439,Z3439⟩⟩,⟨⟨(R u96 Z1245 96),Z4914,Z7604,(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),Z5776,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2836 u115 115) u117 117),Z6669,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3649,(R Z7135 u71 71),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z3863,(R Z7282 u74 74),(R (R Z481 u2 2) u9 9)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5181,Z7821,(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2236,(R (R Z6112 u71 71) u77 77),Z2236,Z2236⟩,⟨Z3099,Z6845,Z3099,Z3099⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z4227,(R Z7405 u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5411,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2403 48),Z6290,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6948 u70 70) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u21 Z1044 21),Z4754,Z7522,(R u21 Z1044 21)⟩,⟨Z1924,Z5585,Z1924,Z1924⟩,⟨(R (R Z2651 u50 50) u51 51),Z6536,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3498,(R (R Z7053 u71 71) u77 77),Z3498,Z3498⟩⟩,⟨⟨(R (R Z1354 u74 74) u89 89),Z5005,(R Z7688 u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5865,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u113 Z2930 113),(R (R Z6720 u70 70) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3688,(R Z7162 u71 71),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3756,(R Z7206 u74 74),(R (R Z165 u2 2) u3 3)⟩,⟨Z1404,Z5071,(R Z7722 u89 89),Z1404⟩,⟨Z2164,Z5992,Z2164,Z2164⟩,⟨Z2987,(R Z6751 u74 74),Z2987,Z2987⟩⟩,⟨⟨Z567,Z3886,Z7316,Z567⟩,⟨(R u96 Z1561 96),Z5242,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2281 112),(R Z6172 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3137,Z6880,Z3137,Z3137⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4387,(R (R Z7442 u77 77) u89 89),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5517,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2457 48),(R Z6342 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3352,(R (R Z6985 u70 70) u89 89),Z3352,Z3352⟩⟩,⟨⟨(R u21 Z1161 21),Z4819,Z7555,(R u21 Z1161 21)⟩,⟨(R Z1999 u37 37),Z5690,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u118 Z2775 118),Z6585,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3553,(R Z7085 u71 71),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3799,(R (R Z7238 u74 74) u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1445 96),Z5112,Z7752,(R u96 Z1445 96)⟩,⟨Z2200,(R (R Z6035 u70 70) u74 74),Z2200,Z2200⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6795 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4047,(R Z7347 u89 89),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1605 96),Z5293,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u101 Z2332 101),(R Z6212 u74 74),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3190,(R (R Z6904 u70 70) u74 74),Z3190,Z3190⟩⟩,⟨⟨Z990,Z4539,(R Z7471 u77 77),Z990⟩,⟨Z1833,Z5537,Z1833,Z1833⟩,⟨(R u112 Z2480 112),(R Z6408 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3412,(R Z7006 u70 70),Z3412,Z3412⟩⟩,⟨⟨(R u32 Z1216 32),Z4884,Z7588,(R u32 Z1216 32)⟩,⟨(R u48 Z2039 48),Z5748,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2797,Z6639,Z2797,Z2797⟩,⟨Z3619,(R (R Z7119 u71 71) u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z377,Z3848,(R Z7259 u74 74),Z377⟩,⟨(R u21 Z1481 21),Z5143,Z7781,(R u21 Z1481 21)⟩,⟨Z2223,(R Z6080 u70 70),Z2223,Z2223⟩,⟨(R Z3050 u115 115),(R Z6829 u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z735,Z4155,Z7381,Z735⟩,⟨(R u96 Z1647 96),Z5372,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2375 112),(R Z6250 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3252,(R Z6930 u70 70),Z3252,Z3252⟩⟩,⟨⟨Z1023,Z4691,Z7497,Z1023⟩,⟨Z1860,Z5570,Z1860,Z1860⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6508 u89 89),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3452,(R Z7035 u70 70),Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4931,Z7616,(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z5788,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2861 u54 54),Z6696,(R Z2861 u54 54),(R Z2861 u54 54)⟩,⟨Z3656,(R Z7141 u71 71),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z518,Z3869,(R Z7290 u74 74),Z518⟩,⟨(R u32 Z1522 32),Z5186,Z7829,(R u32 Z1522 32)⟩,⟨Z2242,(R (R Z6126 u71 71) u89 89),Z2242,Z2242⟩,⟨Z3105,Z6850,Z3105,Z3105⟩⟩,⟨⟨Z777,Z4247,(R Z7410 u77 77),Z777⟩,⟨Z1723,Z5423,Z1723,Z1723⟩,⟨(R u48 Z2407 48),(R Z6298 u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3319,(R Z6953 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4763,Z7528,(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R Z1946 u37 37),Z5601,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2671,Z6544,Z2671,Z2671⟩,⟨Z3505,(R Z7061 u71 71),Z3505,Z3505⟩⟩,⟨⟨(R (R Z1358 u74 74) u89 89),Z5022,(R Z7694 u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2136,(R Z5879 u70 70),Z2136,Z2136⟩,⟨Z2946,(R Z6727 u70 70),Z2946,Z2946⟩,⟨Z3703,(R Z7170 u71 71),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3761,(R Z7212 u74 74),Z187⟩,⟨(R Z1409 u89 89),Z5081,(R Z7730 u89 89),(R Z1409 u89 89)⟩,⟨Z2176,Z5996,Z2176,Z2176⟩,⟨Z2993,(R Z6758 u74 74),Z2993,Z2993⟩⟩,⟨⟨Z591,Z3987,(R Z7321 u89 89),Z591⟩,⟨(R u32 Z1576 32),Z5259,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2295,(R Z6182 u74 74),Z2295,Z2295⟩,⟨(R Z3153 u117 117),(R (R (R Z6884 u70 70) u71 71) u74 74),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z941,Z4407,(R Z7447 u77 77),Z941⟩,⟨(R (R Z1812 u97 97) u115 115),Z5522,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2465 48),Z6362,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3375,(R (R Z6990 u70 70) u89 89),Z3375,Z3375⟩⟩,⟨⟨Z1173,Z4833,Z7563,Z1173⟩,⟨(R u101 Z2004 101),Z5707,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R u118 Z2780 118),Z6592,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3560,(R Z7091 u71 71),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z320,Z3823,(R (R Z7244 u74 74) u89 89),Z320⟩,⟨(R u96 Z1452 96),Z5120,Z7757,(R u96 Z1452 96)⟩,⟨Z2204,(R (R Z6044 u70 70) u77 77),Z2204,Z2204⟩,⟨Z3028,Z6802,Z3028,Z3028⟩⟩,⟨⟨Z677,Z4071,Z7353,Z677⟩,⟨(R u32 Z1628 32),Z5305,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2344 u77 77),(R Z6223 u74 74),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3207,(R (R Z6910 u70 70) u74 74),Z3207,Z3207⟩⟩,⟨⟨Z996,Z4567,(R Z7477 u77 77),Z996⟩,⟨Z1843,Z5541,Z1843,Z1843⟩,⟨(R u112 Z2484 112),Z6428,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3424,(R Z7018 u70 70),Z3424,Z3424⟩⟩,⟨⟨(R u96 Z1229 96),Z4897,Z7594,(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),Z5764,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2812 u51 51),Z6643,(R Z2812 u51 51),(R Z2812 u51 51)⟩,⟨Z3635,(R (R Z7125 u71 71) u89 89),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z3854,(R Z7264 u74 74),(R (R Z401 u70 70) u71 71)⟩,⟨Z1485,Z5147,Z7786,Z1485⟩,⟨Z2227,(R Z6094 u70 70),Z2227,Z2227⟩,⟨Z3055,(R Z6835 u89 89),Z3055,Z3055⟩⟩,⟨⟨Z739,Z4179,Z7387,Z739⟩,⟨(R u96 Z1651 96),Z5381,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2385 112),Z6260,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3262,(R (R Z6937 u70 70) u77 77),Z3262,Z3262⟩⟩,⟨⟨Z1029,Z4719,(R Z7512 u89 89),Z1029⟩,⟨Z1868,Z5576,Z1868,Z1868⟩,⟨(R u113 Z2558 113),(R Z6524 u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3460,(R (R (R Z7042 u71 71) u74 74) u89 89),Z3460,Z3460⟩⟩,⟨⟨Z1310,Z4953,Z7621,Z1310⟩,⟨(R (R Z2107 u9 9) u57 57),Z5836,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u118 Z2867 118),Z6707,(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z3672,(R Z7152 u71 71),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z533 u3 3) u9 9),Z3873,(R Z7294 u77 77),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),Z5197,Z7839,(R u32 Z1532 32)⟩,⟨(R u48 Z2253 48),(R Z6134 u71 71),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3113,Z6855,Z3113,Z3113⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4271,(R Z7416 u77 77),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5440,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2411 48),(R (R Z6306 u77 77) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3323,(R Z6958 u70 70),Z3323,Z3323⟩⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z4777,Z7533,(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u118 (R u101 Z1953 101) 118),Z5622,(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨(R Z2675 u115 115),Z6557,(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3512,(R (R Z7069 u71 71) u77 77),Z3512,Z3512⟩⟩,⟨⟨Z1371,Z5059,(R Z7699 u89 89),Z1371⟩,⟨Z2142,Z5951,Z2142,Z2142⟩,⟨Z2965,(R Z6732 u71 71),Z2965,Z2965⟩,⟨Z3708,(R Z7179 u74 74),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3719,(R (R Z7193 u74 74) u77 77),Z158⟩,⟨Z1381,Z5064,(R Z7712 u89 89),Z1381⟩,⟨Z2151,(R Z5964 u74 74),Z2151,Z2151⟩,⟨Z2978,(R Z6741 u71 71),Z2978,Z2978⟩⟩,⟨⟨Z557,Z3878,(R Z7305 u77 77),Z557⟩,⟨(R u96 Z1547 96),Z5221,Z7851,(R u96 Z1547 96)⟩,⟨(R u48 Z2261 48),(R Z6156 u71 71),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3121,Z6868,Z3121,Z3121⟩⟩,⟨⟨Z883,Z4339,(R Z7422 u77 77),Z883⟩,⟨(R (R Z1760 u66 66) u97 97),Z5487,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2432 112),(R Z6322 u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3328,(R Z6965 u70 70),Z3328,Z3328⟩⟩,⟨⟨(R Z1121 u54 54),Z4789,Z7546,(R Z1121 u54 54)⟩,⟨Z1977,Z5652,Z1977,Z1977⟩,⟨(R u49 Z2692 49),Z6564,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3521,(R (R Z7076 u71 71) u77 77),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3767,(R Z7218 u74 74),(R Z192 u67 67)⟩,⟨(R u32 Z1425 32),Z5095,Z7737,(R u32 Z1425 32)⟩,⟨(R Z2186 u74 74),Z6018,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z2998,Z6775,Z2998,Z2998⟩⟩,⟨⟨(R Z617 u74 74),Z4011,Z7328,(R Z617 u74 74)⟩,⟨(R u32 Z1582 32),Z5264,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2311,(R Z6194 u74 74),Z2311,Z2311⟩,⟨Z3165,(R (R Z6894 u70 70) u71 71),Z3165,Z3165⟩⟩,⟨⟨Z967,Z4471,(R Z7454 u77 77),Z967⟩,⟨Z1819,Z5529,Z1819,Z1819⟩,⟨(R u112 Z2473 112),Z6380,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3388,(R Z6997 u70 70),Z3388,Z3388⟩⟩,⟨⟨(R (R Z1197 u71 71) u85 85),Z4852,(R Z7579 u89 89),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u101 Z2017 101),Z5726,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6597,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,⟨Z3591,(R Z7098 u71 71),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z353,Z3828,(R Z7250 u74 74),Z353⟩,⟨(R u21 Z1471 21),Z5132,Z7766,(R u21 Z1471 21)⟩,⟨Z2211,(R (R Z6058 u70 70) u89 89),Z2211,Z2211⟩,⟨Z3037,Z6809,Z3037,Z3037⟩⟩,⟨⟨Z695,Z4119,Z7360,Z695⟩,⟨(R u32 Z1638 32),Z5336,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2352 48),(R Z6232 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3232,(R (R Z6917 u70 70) u77 77),Z3232,Z3232⟩⟩,⟨⟨Z1015,Z4619,(R Z7487 u77 77),Z1015⟩,⟨Z1848,Z5550,Z1848,Z1848⟩,⟨(R u113 Z2508 113),Z6444,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3434,(R Z7024 u70 70),Z3434,Z3434⟩⟩,⟨⟨(R u96 Z1241 96),Z4908,Z7601,(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),Z5771,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2833,Z6660,Z2833,Z2833⟩,⟨Z3644,(R Z7131 u71 71),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z472,Z3860,(R Z7279 u74 74),Z472⟩,⟨(R (R Z1515 u77 77) u89 89),Z5171,Z7796,(R (R Z1515 u77 77) u89 89)⟩,⟨Z2232,(R (R Z6104 u71 71) u74 74),Z2232,Z2232⟩,⟨Z3077,Z6841,Z3077,Z3077⟩⟩,⟨⟨Z748,Z4215,(R Z7401 u77 77),Z748⟩,⟨(R u96 Z1656 96),Z5400,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2399,Z6282,Z2399,Z2399⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6944 u70 70) u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1039,Z4744,(R Z7519 u89 89),Z1039⟩,⟨(R u101 (R u69 Z1906 69) 101),Z5581,(R u101 (R u69 Z1906 69) 101),(R u101 (R u69 Z1906 69) 101)⟩,⟨Z2648,Z6533,Z2648,Z2648⟩,⟨Z3493,(R (R Z7050 u71 71) u74 74),Z3493,Z3493⟩⟩,⟨⟨Z1317,Z4988,Z7630,Z1317⟩,⟨Z2115,Z5852,Z2115,Z2115⟩,⟨(R u113 Z2921 113),Z6712,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3683,(R Z7159 u71 71),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3733,(R (R Z7201 u74 74) u77 77),(R (R Z162 u2 2) u3 3)⟩,⟨Z1395,Z5068,(R Z7719 u89 89),Z1395⟩,⟨Z2158,Z5978,Z2158,Z2158⟩,⟨Z2984,(R Z6747 u71 71),Z2984,Z2984⟩⟩,⟨⟨(R Z563 u67 67),Z3883,Z7310,(R Z563 u67 67)⟩,⟨(R u96 Z1558 96),Z5236,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),(R Z6164 u71 71),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3131 u57 57),Z6873,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4375,(R (R Z7438 u77 77) u89 89),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1765,Z5508,Z1765,Z1765⟩,⟨(R u112 Z2436 112),(R Z6334 u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3337,(R Z6970 u70 70),Z3337,Z3337⟩⟩,⟨⟨Z1148,Z4802,Z7551,Z1148⟩,⟨Z1996,Z5671,Z1996,Z1996⟩,⟨(R u118 Z2772 118),Z6576,(R u118 Z2772 118),(R u118 Z2772 118)⟩,⟨Z3531,(R (R Z7081 u71 71) u77 77),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z267,Z3774,(R Z7224 u74 74),Z267⟩,⟨(R u32 Z1432 32),Z5108,Z7748,(R u32 Z1432 32)⟩,⟨Z2191,(R (R Z6030 u70 70) u71 71),Z2191,Z2191⟩,⟨Z3009,(R Z6790 u77 77),Z3009,Z3009⟩⟩,⟨⟨Z634,Z4031,(R Z7343 u89 89),Z634⟩,⟨(R u96 Z1602 96),Z5272,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u101 Z2326 101),(R Z6206 u74 74),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R Z3182 u54 54),(R (R Z6899 u70 70) u71 71),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4527,(R Z7459 u77 77),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1828,Z5534,Z1828,Z1828⟩,⟨(R u112 Z2477 112),Z6396,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3395,(R Z7002 u70 70),Z3395,Z3395⟩⟩,⟨⟨Z1201,Z4858,(R Z7585 u89 89),Z1201⟩,⟨(R u48 Z2032 48),Z5744,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2791,Z6630,Z2791,Z2791⟩,⟨Z3616,(R Z7105 u71 71),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z365,Z3832,(R Z7255 u74 74),Z365⟩,⟨Z1476,Z5139,Z7778,Z1476⟩,⟨Z2217,(R Z6068 u70 70),Z2217,Z2217⟩,⟨(R Z3046 u115 115),Z6815,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z4139,Z7369,(R (R Z721 u70 70) u77 77)⟩,⟨(R u96 Z1644 96),Z5345,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2362 48),Z6241,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3248,(R Z6922 u70 70),Z3248,Z3248⟩⟩,⟨⟨Z1019,Z4647,Z7492,Z1019⟩,⟨Z1856,Z5565,Z1856,Z1856⟩,⟨(R u113 Z2551 113),(R Z6496 u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3445,(R Z7032 u70 70),Z3445,Z3445⟩⟩,⟨⟨(R u96 Z1247 96),Z4916,Z7612,(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),Z5783,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2838 u115 115),Z6671,(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3651,(R Z7136 u71 71),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z3864,(R Z7287 u74 74),(R (R Z483 u2 2) u9 9)⟩,⟨Z1519,Z5183,Z7822,Z1519⟩,⟨Z2237,(R Z6116 u71 71),Z2237,Z2237⟩,⟨Z3101,Z6846,Z3101,Z3101⟩⟩,⟨⟨(R Z773 u77 77),Z4231,(R Z7407 u77 77),(R Z773 u77 77)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5414,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2404 48),Z6292,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6949 u70 70),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u21 Z1046 21),Z4755,Z7524,(R u21 Z1046 21)⟩,⟨Z1937,Z5586,Z1937,Z1937⟩,⟨(R (R Z2652 u50 50) u51 51),Z6541,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3500,(R Z7055 u71 71),Z3500,Z3500⟩⟩,⟨⟨(R Z1355 u89 89),Z5007,(R Z7690 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5868,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u113 Z2933 113),(R Z6722 u70 70),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3697,(R Z7167 u71 71),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3758,(R Z7208 u74 74),Z184⟩,⟨Z1406,Z5072,(R Z7727 u89 89),Z1406⟩,⟨Z2167,Z5993,Z2167,Z2167⟩,⟨Z2988,(R (R Z6753 u74 74) u89 89),Z2988,Z2988⟩⟩,⟨⟨Z586,Z3975,Z7317,Z586⟩,⟨Z1570,Z5247,Z1570,Z1570⟩,⟨(R u112 Z2285 112),(R (R Z6174 u74 74) u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3143,Z6881,Z3143,Z3143⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4395,(R (R Z7443 u77 77) u89 89),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5518,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2458 48),(R Z6346 u77 77),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3353,(R (R Z6986 u70 70) u89 89),Z3353,Z3353⟩⟩,⟨⟨(R u21 Z1162 21),Z4822,Z7556,(R u21 Z1162 21)⟩,⟨(R Z2001 u37 37),Z5692,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R u118 Z2776 118),Z6587,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3555,(R Z7086 u71 71),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z308,Z3800,(R (R Z7239 u74 74) u89 89),Z308⟩,⟨(R u96 Z1446 96),Z5114,Z7753,(R u96 Z1446 96)⟩,⟨Z2201,(R (R Z6036 u70 70) u74 74),Z2201,Z2201⟩,⟨(R (R Z3023 u51 51) u57 57),Z6796,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4051,(R Z7349 u89 89),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1606 96),Z5298,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2333,(R Z6220 u74 74),Z2333,Z2333⟩,⟨(R u118 Z3192 118),(R (R (R Z6906 u70 70) u74 74) u89 89),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z992,Z4543,(R Z7472 u77 77),Z992⟩,⟨Z1834,Z5538,Z1834,Z1834⟩,⟨(R u112 Z2481 112),Z6412,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3417,(R Z7007 u70 70),Z3417,Z3417⟩⟩,⟨⟨(R u32 Z1218 32),Z4885,Z7590,(R u32 Z1218 32)⟩,⟨(R u48 Z2041 48),Z5750,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2801,Z6640,Z2801,Z2801⟩,⟨Z3620,(R (R Z7121 u71 71) u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z378,Z3849,(R Z7261 u74 74),Z378⟩,⟨Z1482,Z5144,Z7783,Z1482⟩,⟨Z2224,(R Z6088 u70 70),Z2224,Z2224⟩,⟨(R Z3051 u115 115),(R Z6830 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z736,Z4159,Z7382,Z736⟩,⟨(R u96 Z1648 96),Z5374,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2376 112),(R Z6252 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3258,(R Z6931 u70 70),Z3258,Z3258⟩⟩,⟨⟨Z1025,Z4699,Z7498,Z1025⟩,⟨Z1865,Z5571,Z1865,Z1865⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6512 u89 89),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3454,(R Z7036 u70 70),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4932,Z7617,(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2083,Z5816,Z2083,Z2083⟩,⟨(R Z2864 u54 54),Z6700,(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3658,(R Z7142 u71 71),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z519,Z3870,(R Z7291 u74 74),Z519⟩,⟨(R u32 Z1523 32),Z5189,Z7831,(R u32 Z1523 32)⟩,⟨(R u48 Z2243 48),(R (R Z6128 u71 71) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3107,Z6852,Z3107,Z3107⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4251,(R (R Z7412 u77 77) u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1734 u2 2),Z5427,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2408 48),(R Z6299 u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3320,(R Z6955 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z4769,Z7529,(R u21 (R Z1064 u17 17) 21)⟩,⟨(R (R Z1948 u37 37) u54 54),Z5603,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2672,Z6546,Z2672,Z2672⟩,⟨Z3506,(R Z7064 u71 71),Z3506,Z3506⟩⟩,⟨⟨(R Z1359 u74 74),Z5056,(R Z7695 u89 89),(R Z1359 u74 74)⟩,⟨Z2138,(R Z5895 u77 77),Z2138,Z2138⟩,⟨Z2958,(R Z6728 u70 70),Z2958,Z2958⟩,⟨Z3704,(R Z7171 u71 71),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3762,(R Z7213 u74 74),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1414 32),Z5083,(R Z7731 u89 89),(R u32 Z1414 32)⟩,⟨Z2179,Z6006,Z2179,Z2179⟩,⟨Z2994,(R Z6761 u74 74),Z2994,Z2994⟩⟩,⟨⟨Z600,Z3991,Z7322,Z600⟩,⟨(R u32 Z1578 32),Z5260,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2301,(R Z6184 u74 74),Z2301,Z2301⟩,⟨(R Z3155 u117 117),(R (R (R Z6886 u70 70) u71 71) u77 77),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4411,(R Z7449 u77 77),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5524,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2466 48),Z6364,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3378,(R (R Z6991 u70 70) u89 89),Z3378,Z3378⟩⟩,⟨⟨Z1181,Z4838,Z7564,Z1181⟩,⟨(R u101 Z2006 101),Z5712,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6593,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,⟨Z3561,(R Z7093 u71 71),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3824,(R (R Z7245 u74 74) u89 89),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1456 96),Z5122,Z7758,(R u96 Z1456 96)⟩,⟨Z2205,(R Z6046 u70 70),Z2205,Z2205⟩,⟨Z3029,Z6803,Z3029,Z3029⟩⟩,⟨⟨Z678,Z4079,Z7355,Z678⟩,⟨(R u32 Z1629 32),Z5306,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2348,(R Z6224 u74 74),Z2348,Z2348⟩,⟨Z3211,(R (R Z6913 u70 70) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z997,Z4575,(R Z7478 u77 77),Z997⟩,⟨Z1844,Z5543,Z1844,Z1844⟩,⟨(R u112 Z2485 112),Z6433,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3427,(R Z7019 u70 70),Z3427,Z3427⟩⟩,⟨⟨(R u96 Z1232 96),Z4900,Z7595,(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),Z5765,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2813 u51 51),Z6644,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3637,(R (R Z7126 u71 71) u89 89),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z3855,(R Z7274 u74 74),(R (R Z403 u70 70) u71 71)⟩,⟨(R u21 Z1486 21),Z5152,Z7792,(R u21 Z1486 21)⟩,⟨Z2228,(R Z6096 u70 70),Z2228,Z2228⟩,⟨Z3067,(R Z6836 u89 89),Z3067,Z3067⟩⟩,⟨⟨Z740,Z4187,Z7393,Z740⟩,⟨(R u96 Z1652 96),Z5383,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2386 112),Z6266,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3264,(R (R Z6939 u70 70) u77 77),Z3264,Z3264⟩⟩,⟨⟨Z1031,Z4727,(R Z7513 u89 89),Z1031⟩,⟨Z1869,Z5577,Z1869,Z1869⟩,⟨Z2628,(R Z6526 u89 89),Z2628,Z2628⟩,⟨Z3465,(R (R Z7043 u71 71) u74 74),Z3465,Z3465⟩⟩,⟨⟨Z1312,Z4959,Z7622,Z1312⟩,⟨(R (R Z2108 u9 9) u57 57),Z5837,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u118 Z2869 118),Z6708,(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨Z3675,(R Z7154 u71 71),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),Z3874,(R (R Z7296 u77 77) u89 89),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),Z5203,Z7841,(R u32 Z1533 32)⟩,⟨(R u48 Z2254 48),(R Z6142 u71 71),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3114,Z6863,Z3114,Z3114⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4279,(R Z7417 u77 77),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,Z5441,Z1749,Z1749⟩,⟨(R u112 Z2428 112),(R (R Z6307 u77 77) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3324,(R (R Z6960 u70 70) u89 89),Z3324,Z3324⟩⟩,⟨⟨Z1095,Z4778,Z7535,Z1095⟩,⟨(R u101 Z1955 101),Z5634,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨(R Z2676 u115 115),Z6558,(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3514,(R (R (R Z7071 u71 71) u77 77) u89 89),Z3514,Z3514⟩⟩,⟨⟨Z1374,Z5060,(R Z7701 u89 89),Z1374⟩,⟨Z2144,(R Z5954 u70 70),Z2144,Z2144⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6733 u71 71) u77 77),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3710,(R Z7181 u74 74),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3721,(R (R Z7198 u74 74) u77 77),Z159⟩,⟨Z1383,Z5065,(R Z7714 u89 89),Z1383⟩,⟨Z2153,Z5966,Z2153,Z2153⟩,⟨Z2979,(R Z6744 u71 71),Z2979,Z2979⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3879,(R Z7306 u77 77),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1548 96),Z5224,Z7852,(R u96 Z1548 96)⟩,⟨(R u112 Z2269 112),(R Z6158 u71 71),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3125,Z6870,Z3125,Z3125⟩⟩,⟨⟨Z894,Z4355,(R (R Z7434 u77 77) u89 89),Z894⟩,⟨(R (R Z1761 u66 66) u97 97),Z5491,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2433 112),(R Z6324 u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3331,(R Z6967 u70 70),Z3331,Z3331⟩⟩,⟨⟨(R u118 Z1134 118),Z4790,Z7548,(R u118 Z1134 118)⟩,⟨Z1984,Z5658,Z1984,Z1984⟩,⟨(R u49 (R u21 Z2694 21) 49),Z6566,(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3522,(R (R Z7078 u71 71) u77 77),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z261,Z3769,(R Z7220 u74 74),Z261⟩,⟨(R u32 Z1426 32),Z5097,Z7738,(R u32 Z1426 32)⟩,⟨(R Z2187 u74 74),Z6020,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2999,(R Z6780 u77 77),Z2999,Z2999⟩⟩,⟨⟨Z621,Z4015,Z7329,Z621⟩,⟨(R u96 Z1599 96),Z5265,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2314,(R Z6198 u74 74),Z2314,Z2314⟩,⟨(R Z3179 u54 54),(R (R Z6895 u70 70) u71 71),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4515,(R Z7455 u77 77),(R (R Z983 u67 67) u81 81)⟩,⟨Z1820,Z5530,Z1820,Z1820⟩,⟨(R u112 Z2474 112),Z6388,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3392,(R Z6998 u70 70),Z3392,Z3392⟩⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z4853,(R Z7581 u89 89),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2020,Z5727,Z2020,Z2020⟩,⟨Z2787,Z6598,Z2787,Z2787⟩,⟨Z3613,(R Z7100 u71 71),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z354,Z3829,(R Z7251 u74 74),Z354⟩,⟨Z1472,Z5133,Z7767,Z1472⟩,⟨Z2212,(R Z6062 u70 70),Z2212,Z2212⟩,⟨Z3038,Z6811,Z3038,Z3038⟩⟩,⟨⟨Z697,Z4123,Z7361,Z697⟩,⟨(R u32 Z1640 32),Z5337,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2359 48),(R Z6234 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3234,(R Z6918 u70 70),Z3234,Z3234⟩⟩,⟨⟨Z1016,Z4627,(R Z7488 u77 77),Z1016⟩,⟨Z1851,Z5559,Z1851,Z1851⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z6446,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,⟨Z3436,(R Z7025 u70 70),Z3436,Z3436⟩⟩,⟨⟨(R u96 Z1242 96),Z4910,Z7602,(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),Z5773,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2834 u115 115) u117 117),Z6664,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3645,(R Z7133 u71 71),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z475,Z3861,(R Z7280 u74 74),Z475⟩,⟨(R (R Z1516 u77 77) u85 85),Z5173,Z7819,(R (R Z1516 u77 77) u85 85)⟩,⟨Z2233,(R Z6106 u71 71),Z2233,Z2233⟩,⟨Z3078,Z6842,Z3078,Z3078⟩⟩,⟨⟨Z749,Z4219,(R Z7402 u77 77),Z749⟩,⟨(R u96 Z1657 96),Z5404,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2401,Z6284,Z2401,Z2401⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6945 u70 70) u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1040,Z4746,(R Z7520 u89 89),Z1040⟩,⟨(R u101 (R u69 Z1912 69) 101),Z5582,(R u101 (R u69 Z1912 69) 101),(R u101 (R u69 Z1912 69) 101)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6534,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3495,(R (R Z7051 u71 71) u74 74),Z3495,Z3495⟩⟩,⟨⟨Z1324,Z4989,Z7631,Z1324⟩,⟨Z2121,Z5857,Z2121,Z2121⟩,⟨(R u113 Z2924 113),(R (R Z6714 u70 70) u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3684,(R Z7160 u71 71),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3735,(R Z7202 u74 74),(R (R Z163 u2 2) u3 3)⟩,⟨Z1396,Z5069,(R Z7720 u89 89),Z1396⟩,⟨Z2159,(R Z5986 u89 89),Z2159,Z2159⟩,⟨Z2985,(R (R Z6749 u74 74) u77 77),Z2985,Z2985⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3884,Z7311,(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1559 96),Z5238,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2279 112),(R Z6168 u71 71),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3132,Z6878,Z3132,Z3132⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4379,(R (R Z7440 u77 77) u89 89),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1770,Z5510,Z1770,Z1770⟩,⟨(R u112 Z2437 112),(R Z6338 u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3339,(R (R Z6982 u70 70) u89 89),Z3339,Z3339⟩⟩,⟨⟨(R u21 Z1151 21),Z4814,Z7553,(R u21 Z1151 21)⟩,⟨Z1997,Z5674,Z1997,Z1997⟩,⟨(R u118 Z2773 118),Z6578,(R u118 Z2773 118),(R u118 Z2773 118)⟩,⟨Z3533,(R Z7082 u71 71),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3793,(R Z7225 u74 74),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1440 96),Z5110,Z7750,(R u96 Z1440 96)⟩,⟨Z2192,(R (R Z6032 u70 70) u71 71),Z2192,Z2192⟩,⟨Z3018,(R Z6791 u77 77),Z3018,Z3018⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4035,(R Z7344 u89 89),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),Z5280,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2327,(R Z6208 u74 74),Z2327,Z2327⟩,⟨(R Z3184 u54 54),(R (R Z6900 u70 70) u71 71),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4531,(R Z7460 u77 77),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1831,Z5535,Z1831,Z1831⟩,⟨(R u112 Z2478 112),Z6398,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3397,(R Z7003 u70 70),Z3397,Z3397⟩⟩,⟨⟨(R u32 Z1209 32),Z4863,(R Z7586 u89 89),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),Z5745,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2795,Z6631,Z2795,Z2795⟩,⟨Z3617,(R Z7106 u71 71),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z366,Z3842,(R Z7256 u74 74),Z366⟩,⟨(R u21 Z1477 21),Z5140,Z7779,(R u21 Z1477 21)⟩,⟨Z2218,(R Z6074 u70 70),Z2218,Z2218⟩,⟨(R Z3047 u115 115),Z6816,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4147,Z7379,(R (R Z723 u70 70) u74 74)⟩,⟨(R u96 Z1645 96),Z5362,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2363 48),Z6243,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3250,(R Z6928 u70 70),Z3250,Z3250⟩⟩,⟨⟨Z1021,Z4651,Z7494,Z1021⟩,⟨Z1857,Z5568,Z1857,Z1857⟩,⟨(R u113 Z2552 113),(R Z6498 u89 89),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3446,(R Z7033 u70 70),Z3446,Z3446⟩⟩,⟨⟨Z1255,Z4926,Z7614,Z1255⟩,⟨(R u112 Z2073 112),Z5785,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2839 u115 115) u117 117),Z6672,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3652,(R Z7138 u71 71),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z3866,(R Z7288 u74 74),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1520 32),Z5184,Z7827,(R u32 Z1520 32)⟩,⟨Z2238,(R Z6118 u71 71),Z2238,Z2238⟩,⟨Z3103,Z6847,Z3103,Z3103⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z4235,(R Z7408 u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5416,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2405 48),(R Z6294 u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3317,(R Z6950 u70 70),Z3317,Z3317⟩⟩,⟨⟨(R u21 Z1051 21),Z4757,Z7525,(R u21 Z1051 21)⟩,⟨Z1942,Z5597,Z1942,Z1942⟩,⟨Z2669,Z6542,Z2669,Z2669⟩,⟨Z3501,(R (R Z7057 u71 71) u89 89),Z3501,Z3501⟩⟩,⟨⟨(R (R Z1356 u74 74) u89 89),Z5010,(R Z7691 u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5872,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 Z2936 113),(R Z6724 u70 70),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3699,(R Z7168 u71 71),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3759,(R Z7209 u74 74),Z185⟩,⟨(R Z1407 u89 89),Z5075,(R Z7728 u89 89),(R Z1407 u89 89)⟩,⟨Z2168,Z5994,Z2168,Z2168⟩,⟨Z2989,(R Z6754 u74 74),Z2989,Z2989⟩⟩,⟨⟨Z588,Z3979,Z7318,Z588⟩,⟨(R u32 Z1573 32),Z5253,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2286 112),(R Z6178 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3147,Z6882,Z3147,Z3147⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4399,(R Z7444 u77 77),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5520,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2461 48),(R Z6348 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3357,(R (R Z6988 u70 70) u89 89),Z3357,Z3357⟩⟩,⟨⟨(R u21 Z1164 21),Z4827,Z7561,(R u21 Z1164 21)⟩,⟨Z2002,Z5704,Z2002,Z2002⟩,⟨(R u118 Z2777 118),Z6588,(R u118 Z2777 118),(R u118 Z2777 118)⟩,⟨Z3557,(R Z7088 u71 71),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z309,Z3820,(R (R Z7241 u74 74) u89 89),Z309⟩,⟨(R u96 Z1450 96),Z5116,Z7755,(R u96 Z1450 96)⟩,⟨Z2202,(R Z6038 u70 70),Z2202,Z2202⟩,⟨(R (R Z3025 u51 51) u57 57),Z6797,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z671,Z4055,(R Z7350 u89 89),Z671⟩,⟨(R u96 Z1607 96),Z5303,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u101 Z2335 101),(R Z6221 u74 74),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨(R u118 Z3193 118),(R (R Z6907 u70 70) u74 74),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z993,Z4551,(R Z7473 u77 77),Z993⟩,⟨Z1839,Z5539,Z1839,Z1839⟩,⟨(R u112 Z2482 112),Z6416,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3418,(R Z7008 u70 70),Z3418,Z3418⟩⟩,⟨⟨(R u32 Z1219 32),Z4886,Z7591,(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),Z5751,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2807,Z6641,Z2807,Z2807⟩,⟨Z3632,(R (R Z7122 u71 71) u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z379,Z3850,(R Z7262 u74 74),Z379⟩,⟨(R u21 Z1483 21),Z5145,Z7784,(R u21 Z1483 21)⟩,⟨Z2225,(R Z6090 u70 70),Z2225,Z2225⟩,⟨Z3052,(R Z6832 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z737,Z4167,Z7384,Z737⟩,⟨(R u96 Z1649 96),Z5375,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2377 112),Z6254,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3260,(R (R (R Z6935 u70 70) u77 77) u89 89),Z3260,Z3260⟩⟩,⟨⟨Z1027,Z4707,Z7499,Z1027⟩,⟨Z1866,Z5574,Z1866,Z1866⟩,⟨(R u113 Z2556 113),(R Z6520 u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3455,(R (R (R Z7038 u71 71) u74 74) u77 77),Z3455,Z3455⟩⟩,⟨⟨Z1307,Z4938,Z7619,Z1307⟩,⟨Z2084,Z5832,Z2084,Z2084⟩,⟨Z2865,Z6704,Z2865,Z2865⟩,⟨Z3660,(R Z7143 u71 71),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z522,Z3871,(R Z7292 u74 74),Z522⟩,⟨(R u32 Z1530 32),Z5191,Z7832,(R u32 Z1530 32)⟩,⟨(R u48 Z2247 48),(R Z6130 u71 71),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3108,Z6853,Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4255,(R Z7413 u77 77),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5430,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2409 48),(R Z6300 u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3321,(R Z6956 u70 70),Z3321,Z3321⟩⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z4773,Z7530,(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R Z1950 u54 54),Z5618,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2673,Z6548,Z2673,Z2673⟩,⟨Z3508,(R Z7066 u71 71),Z3508,Z3508⟩⟩,⟨⟨Z1360,Z5057,(R Z7696 u89 89),Z1360⟩,⟨Z2139,Z5930,Z2139,Z2139⟩,⟨Z2959,(R Z6729 u70 70),Z2959,Z2959⟩,⟨Z3706,(R Z7172 u71 71),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3763,(R Z7214 u74 74),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1418 32),Z5087,(R Z7732 u89 89),(R u32 Z1418 32)⟩,⟨Z2183,Z6008,Z2183,Z2183⟩,⟨Z2995,(R Z6762 u74 74),Z2995,Z2995⟩⟩,⟨⟨Z601,Z3995,Z7323,Z601⟩,⟨(R u32 Z1579 32),Z5261,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2302,(R (R Z6190 u74 74) u89 89),Z2302,Z2302⟩,⟨(R Z3156 u117 117),(R (R (R Z6890 u70 70) u71 71) u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4415,(R Z7450 u77 77),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5525,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2468 48),Z6368,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3384,(R Z6992 u70 70),Z3384,Z3384⟩⟩,⟨⟨Z1192,Z4843,Z7565,Z1192⟩,⟨Z2009,Z5715,Z2009,Z2009⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6594,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,⟨Z3572,(R Z7094 u71 71),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3825,(R (R Z7246 u74 74) u89 89),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1457 96),Z5124,Z7763,(R u96 Z1457 96)⟩,⟨Z2208,(R Z6048 u70 70),Z2208,Z2208⟩,⟨Z3031,Z6804,Z3031,Z3031⟩⟩,⟨⟨Z679,Z4091,Z7356,Z679⟩,⟨(R u32 Z1632 32),Z5309,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2349 48),(R Z6226 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3222,(R (R Z6914 u70 70) u74 74),Z3222,Z3222⟩⟩,⟨⟨Z999,Z4587,(R Z7483 u77 77),Z999⟩,⟨Z1845,Z5547,Z1845,Z1845⟩,⟨(R u112 Z2487 112),Z6435,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3430,(R Z7020 u70 70),Z3430,Z3430⟩⟩,⟨⟨(R u96 Z1235 96),Z4903,Z7596,(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),Z5767,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2821,Z6646,Z2821,Z2821⟩,⟨Z3639,(R (R Z7127 u71 71) u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z404 u71 71),Z3856,(R Z7275 u74 74),(R Z404 u71 71)⟩,⟨Z1489,Z5158,Z7793,Z1489⟩,⟨Z2229,(R Z6098 u70 70),Z2229,Z2229⟩,⟨Z3073,(R Z6837 u89 89),Z3073,Z3073⟩⟩,⟨⟨Z741,Z4195,Z7394,Z741⟩,⟨(R u96 Z1653 96),Z5393,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2387 112),Z6268,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6940 u70 70) u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1036,Z4733,(R Z7515 u89 89),Z1036⟩,⟨Z1870,Z5578,Z1870,Z1870⟩,⟨Z2645,(R Z6528 u89 89),Z2645,Z2645⟩,⟨Z3488,(R (R Z7044 u71 71) u74 74),Z3488,Z3488⟩⟩,⟨⟨Z1313,Z4968,Z7627,Z1313⟩,⟨(R (R Z2109 u9 9) u57 57),Z5840,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u118 Z2870 118),Z6709,(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z3677,(R Z7155 u71 71),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),Z3875,(R Z7297 u77 77),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),Z5211,Z7842,(R u32 Z1534 32)⟩,⟨(R u48 Z2255 48),(R Z6144 u71 71),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3115,Z6865,Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4311,(R Z7419 u77 77),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1752,Z5455,Z1752,Z1752⟩,⟨(R u112 Z2429 112),(R (R Z6308 u77 77) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3325,(R Z6961 u70 70),Z3325,Z3325⟩⟩,⟨⟨(R u21 Z1098 21),Z4779,Z7536,(R u21 Z1098 21)⟩,⟨(R u118 (R u101 Z1956 101) 118),Z5635,(R u118 (R u101 Z1956 101) 118),(R u118 (R u101 Z1956 101) 118)⟩,⟨(R Z2677 u115 115),Z6560,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3515,(R (R Z7072 u71 71) u77 77),Z3515,Z3515⟩⟩,⟨⟨Z1375,Z5061,(R Z7702 u89 89),Z1375⟩,⟨Z2145,(R Z5956 u70 70),Z2145,Z2145⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6737 u71 71) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3712,(R Z7185 u74 74),Z3712,Z3712⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34836 ok34836)
