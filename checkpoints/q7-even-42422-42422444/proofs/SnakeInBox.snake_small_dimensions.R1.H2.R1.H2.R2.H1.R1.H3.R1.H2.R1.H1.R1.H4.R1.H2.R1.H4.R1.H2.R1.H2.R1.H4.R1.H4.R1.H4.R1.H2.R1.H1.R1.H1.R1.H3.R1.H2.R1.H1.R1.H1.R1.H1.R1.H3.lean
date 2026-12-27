import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s18711 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 88520618721300) (lf 1204363) (lf 1204363)) (node (lf 134702322458773) (lf 135247849635878) (lf 134702322458773) (lf 134702322458773)) (lf 67626072629275) (lf 3490077)) (node (node (lf 1187857) (lf 666609713215078412) (lf 1187857) (lf 1187857)) (lf 4228341815) (lf 1826977) (lf 3195235)) (node (node (lf 33537051025429) (lf 1044916484389912596) (lf 33537051025429) (lf 33537051025429)) (lf 128107132035209) (lf 1675407239156768852) (lf 963877534855512118)) (node (node (lf 128105521160329) (lf 127550328717334) (lf 128105521160329) (lf 128105521160329)) (lf 1728595) (lf 1135045111048782010) (lf 9298140883638609985564))) (node (node (node (lf 22541666230281) (lf 107760797139012) (lf 22541666230281) (lf 22541666230281)) (node (lf 16510337207) (lf 1126030756914511910) (lf 16510337207) (lf 16510337207)) (lf 9224362949183415074970) (lf 3162419)) (node (node (lf 115459056894099) (lf 945832893064986636) (lf 115459056894099) (lf 115459056894099)) (lf 17114325167) (lf 132506789159081) (lf 3178869)) (node (node (lf 17044242358287) (lf 1125981278890672148) (lf 17044242358287) (lf 17044242358287)) (lf 981896882577490058) (lf 2023543) (lf 8043483061248158040088)) (node (node (lf 11611185293) (lf 945840589646381082) (lf 11611185293) (lf 11611185293)) (lf 119311307530389) (lf 69827243729007) (lf 7822257243650597011486))) (node (node (node (lf 1171595) (lf 882780298318888968) (lf 1171595) (lf 1171595)) (node (lf 67624059232283) (lf 9076743947946906239044) (lf 67624059232283) (lf 67624059232283)) (lf 16980353237) (lf 3178821)) (node (node (lf 5838675991) (lf 738668406630432782) (lf 5838675991) (lf 5838675991)) (lf 1548449) (lf 16107798700) (lf 3416479)) (node (node (lf 270365) (lf 1098962979258581014) (lf 270365) (lf 270365)) (lf 14832738445) (lf 1144050111280234678) (lf 9150296715071022415900)) (node (node (lf 16040583343) (lf 1125990074983694372) (lf 16040583343) (lf 16040583343)) (lf 9003002017000365523092) (lf 1056893) (lf 8043618178033072422952))) (node (node (node (lf 918828891648401546) (lf 1071931485487153160) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094074925) (lf 17114587351) (lf 3227987)) (node (node (lf 32437673631771) (lf 1125977980355788814) (lf 32437673631771) (lf 32437673631771)) (lf 116561655931074) (lf 13577380161131920359472) (lf 981891931620196380)) (node (node (lf 3691323431) (lf 127550328455190) (lf 3691323431) (lf 3691323431)) (lf 1071978771065200782) (lf 69827377979483) (lf 7379535384781250838556)) (node (node (lf 16174686377) (lf 130849266090022) (lf 16174686377) (lf 16174686377)) (lf 5973286937) (lf 3408145) (lf 9298140900131284402234)))) (node (node (node (node (lf 122889) (lf 10804838422) (lf 122889) (lf 122889)) (node (lf 1098979476296204436) (lf 1071967769371164710) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 121510733373595) (lf 3260709)) (node (node (lf 82209907429036952849072136) (lf 76968364261388) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228309023) (lf 1777873) (lf 3342691)) (node (node (lf 85837127663781805736280076) (lf 738671705299648532) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1044953874766045320) (lf 139104933028083) (lf 1117009268907638868)) (node (node (lf 8560118009301034107016) (lf 137447141326870) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 185823505596499) (lf 14020102025499227619420) (lf 6862963501421172195358))) (node (node (node (lf 110512261177481) (lf 135250735710278) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639513) (lf 111055641034802) (lf 8120639513) (lf 8120639513)) (lf 8389369947) (lf 3309875)) (node (node (lf 46732801155093) (lf 1107962482066243596) (lf 46732801155093) (lf 46732801155093)) (lf 516145) (lf 131957033337000) (lf 3211639)) (node (node (lf 52228882915343) (lf 909808493555925012) (lf 52228882915343) (lf 52228882915343)) (lf 12249052440094493458444) (lf 1684415537855774774) (lf 6198817663272125448220)) (node (node (lf 1417357) (lf 909811792090808346) (lf 1417357) (lf 1417357)) (lf 134704470319253) (lf 140204578889967) (lf 9150422816960100646942))) (node (node (node (lf 1663115) (lf 1107960283042856968) (lf 1663115) (lf 1663115)) (node (lf 12685107355) (lf 1126010965704917062) (lf 12685107355) (lf 12685107355)) (lf 6376087639) (lf 3293511)) (node (node (lf 5838921751) (lf 909805195020648462) (lf 5838921751) (lf 5838921751)) (lf 9445588753034933305504) (lf 13503584176538449985582) (lf 3539325)) (node (node (lf 1319069) (lf 882795691481792534) (lf 1319069) (lf 1319069)) (lf 61028197556239) (lf 136905775554793) (lf 8043537106642709839900)) (node (node (lf 3288719377) (lf 909817289648947236) (lf 3288719377) (lf 3288719377)) (lf 47834326425623) (lf 2105597) (lf 8043618184630142189620))) (node (node (node (lf 2080514063) (lf 74771488718856) (lf 2080514063) (lf 2080514063)) (lf 8389107757) (lf 17114587295) (lf 3391829)) (node (node (lf 1270064576834273307) (lf 909805195021041678) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 5839118407) (lf 16175145137) (lf 963877533244899358)) (node (node (lf 31338833174565) (lf 137447141064726) (lf 31338833174565) (lf 31338833174565)) (lf 5436416017) (lf 13946297033705294348346) (lf 8043618171436002656284)) (node (node (lf 168229171806259) (lf 107756837699622) (lf 168229171806259) (lf 168229171806259)) (lf 16711885015) (lf 3522833) (lf 134151224172660)))) (node (node (node (node (lf 188431) (lf 111061479538710) (lf 188431) (lf 188431)) (node (lf 34638307680295) (lf 1044950569250865190) (lf 34638307680295) (lf 34638307680295)) (lf 138003676356763) (lf 3211559)) (node (node (lf 97316511015049) (lf 738667308058443788) (lf 97316511015049) (lf 97316511015049)) (lf 8523341855) (lf 2900074) (lf 3211631)) (node (node (lf 103914386186381) (lf 882786895388786708) (lf 103914386186381) (lf 103914386186381)) (lf 58829979639883) (lf 139104933028053) (lf 6862891436130552741904)) (node (node (lf 12483657866) (lf 1108013059601661974) (lf 12483657866) (lf 12483657866)) (lf 8929206034056095482002) (lf 14020102025498824769596) (lf 6862999530218191224862))) (node (node (node (lf 109962438246537) (lf 630578719320277000) (lf 109962438246537) (lf 109962438246537)) (node (lf 16711622839) (lf 134148203790386) (lf 16711622839) (lf 16711622839)) (lf 8389369933) (lf 3350935)) (node (node (lf 810733705035423890) (lf 1098955282677383180) (lf 810733705035423890) (lf 810733705035423890)) (lf 1056825) (lf 8255266891) (lf 3449251)) (node (node (lf 122606218076303) (lf 9002956945263654748180) (lf 122606218076303) (lf 122606218076303)) (lf 121509793849541) (lf 140204444672215) (lf 6715326497336932417564)) (node (node (lf 11611185293) (lf 882795691481808932) (lf 11611185293) (lf 11611185293)) (lf 134705007206597) (lf 140204578824383) (lf 8043699237328807100446))) (node (node (node (lf 42334217707533) (lf 7453223270889304653832) (lf 42334217707533) (lf 42334217707533)) (node (lf 16845889723) (lf 1071984262045827142) (lf 16845889723) (lf 16845889723)) (lf 8523604055) (lf 3244363)) (node (node (lf 84628054252200188107194376) (lf 78068681326606) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1613893) (lf 140203773255855) (lf 878300893584719896)) (node (node (lf 29140078370853) (lf 1071946878649925654) (lf 29140078370853) (lf 29140078370853)) (lf 114912858300559) (lf 136905641238745) (lf 6862972507520915324956)) (node (node (lf 11879702701) (lf 1107975676206039076) (lf 11879702701) (lf 11879702701)) (lf 122060287959250) (lf 3252619) (lf 9298113875234985246772))) (node (node (node (lf 96217938927759) (lf 1098953083654291464) (lf 96217938927759) (lf 96217938927759)) (lf 12685107357) (lf 761945) (lf 3375457)) (node (node (lf 6862900449933387776138) (lf 1107963581578133518) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 40136939708425) (lf 16443662547) (lf 981891932693938220)) (node (node (lf 57727112224777) (lf 135247849472022) (lf 57727112224777) (lf 57727112224777)) (lf 16174948559) (lf 139105067229371) (lf 9371783744745506291740)) (node (node (lf 64324987412501) (lf 1098986069003108390) (lf 64324987412501) (lf 64324987412501)) (lf 14564368537) (lf 3424537) (lf 1071945231127920648)))) (node (node (node (node (lf 581655) (lf 88521021374490) (lf 581655) (lf 581655)) (node (lf 12752191671) (lf 1126015363751493670) (lf 12752191671) (lf 12752191671)) (lf 138003407790235) (lf 3391789)) (node (node (lf 7674638256168252833928) (lf 76969169698828) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 17114325179) (lf 66528037642313) (lf 3457393)) (node (node (lf 8117288054694580748428) (lf 1044916484390043668) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 120410416455883) (lf 1135043461982863572) (lf 8043618164838932889616)) (node (node (lf 11068316686594672459788) (lf 7453223280784909303834) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 64327135158293) (lf 16980598973) (lf 8043600158137004769310))) (node (node (node (lf 10403029131) (lf 666607514191822856) (lf 10403029131) (lf 10403029131)) (node (lf 12416524441) (lf 909834881834991684) (lf 12416524441) (lf 12416524441)) (lf 14832853197) (lf 3473729)) (node (node (lf 954862087519273109) (lf 666610811652964366) (lf 954862087519273109) (lf 954862087519273109)) (lf 1564849) (lf 16174915757) (lf 3244411)) (node (node (lf 8191210140627843104910) (lf 84667093172246) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 14027432133) (lf 140204310192311) (lf 7600770212876601507868)) (node (node (lf 11879702671) (lf 1044925280483065892) (lf 11879702671) (lf 11879702671)) (lf 9003002018649834406084) (lf 9445881521099733975230) (lf 8855419026968287068190))) (node (node (node (lf 112710479126669) (lf 74771488620552) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094124085) (lf 1108016358136594502) (lf 4094124085) (lf 4094124085)) (lf 14967070927) (lf 3391821)) (node (node (lf 119309428007049) (lf 945833992576614414) (lf 119309428007049) (lf 119309428007049)) (lf 178126521466949) (lf 139654017433774) (lf 878288799225069596)) (node (node (lf 99517413531813) (lf 107756703236118) (lf 99517413531813) (lf 99517413531813)) (lf 131406606491791) (lf 9445854497302812229816) (lf 8043591149838238384156)) (node (node (lf 11879686313) (lf 4698030118) (lf 11879686313) (lf 11879686313)) (lf 135254830145746) (lf 3547567) (lf 8043708259921224646714))) (node (node (node (lf 927828394321764490) (lf 9076743914961557405704) (lf 927828394321764490) (lf 927828394321764490)) (lf 16980091061) (lf 106390194915959185433296928) (lf 3490145)) (node (node (lf 8043618171440365453450) (lf 81366410772500) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 128107132035269) (lf 2007157) (lf 1116999922052169780)) (node (node (lf 128104984289445) (lf 1071964470836232214) (lf 128104984289445) (lf 128104984289445)) (lf 14027432081) (lf 138005018534075) (lf 8043735265026314502172)) (node (node (lf 101716973625493) (lf 115454224416806) (lf 101716973625493) (lf 101716973625493)) (lf 67626341195803) (lf 3277083) (lf 725160913262510092))))) (node (node (node (node (node (lf 1597579) (lf 909815645347594260) (lf 1597579) (lf 1597579)) (node (lf 846777897163456660) (lf 137447141326886) (lf 846777897163456660) (lf 846777897163456660)) (lf 104576584825608357357895706) (lf 3359007)) (node (node (lf 44531361882121) (lf 666609714020384780) (lf 44531361882121) (lf 44531361882121)) (lf 4228341807) (lf 1810649) (lf 3228003)) (node (node (lf 51129237069845) (lf 1071938082556788756) (lf 51129237069845) (lf 51129237069845)) (lf 128107668906121) (lf 1675407239156768820) (lf 981891933633462330)) (node (node (lf 828759099802157192) (lf 130849266253846) (lf 828759099802157192) (lf 828759099802157192)) (lf 50033618231379) (lf 1144052310303523002) (lf 9371927859933582409756))) (node (node (node (lf 40133852274697) (lf 111055641034785) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825655833) (lf 1108019656671526950) (lf 3825655833) (lf 3825655833)) (lf 9224371956382669815962) (lf 3195187)) (node (node (lf 1220629) (lf 1044912086343532556) (lf 1220629) (lf 1220629)) (lf 17114325151) (lf 136904835670185) (lf 3277173)) (node (node (lf 34636696870935) (lf 81368558485524) (lf 34636696870935) (lf 34636696870935)) (lf 981897982089117834) (lf 69827109511223) (lf 6862900447727854010392)) (node (node (lf 1417381) (lf 1044919782924927002) (lf 1417381) (lf 1417381)) (lf 121510330785989) (lf 69826975227999) (lf 7896044219945569435678))) (node (node (node (lf 13624270987) (lf 74771488489480) (lf 13624270987) (lf 13624270987)) (node (lf 67624193450011) (lf 945866977925742662) (lf 67624193450011) (lf 67624193450011)) (lf 14832803997) (lf 3260741)) (node (node (lf 47832447000599) (lf 78067875889166) (lf 47832447000599) (lf 47832447000599)) (lf 1515697) (lf 16913105068) (lf 3441021)) (node (node (lf 270361) (lf 1107970178647539734) (lf 270361) (lf 270361)) (lf 8117504253868195217548) (lf 2039929) (lf 9297870667660967264284)) (node (node (lf 16040452239) (lf 90164651507748) (lf 16040452239) (lf 16040452239)) (lf 9003002018649834291348) (lf 1056889) (lf 8043618180232095678508))) (node (node (node (lf 918828892453707914) (lf 1098953083654029320) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094074909) (lf 14967038111) (lf 3277139)) (node (node (lf 50029859676187) (lf 78070023602190) (lf 50029859676187) (lf 50029859676187)) (lf 116561924366530) (lf 16175194345) (lf 878300893987373086)) (node (node (lf 1324087980348211239) (lf 130849265991702) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 5436465169) (lf 69827377979451) (lf 7527109337371195686940)) (node (node (lf 16174686353) (lf 134148203626534) (lf 16174686353) (lf 16174686353)) (lf 8120901657) (lf 3440913) (lf 9371927876426256826426)))) (node (node (node (node (lf 188425) (lf 17247289366) (lf 188425) (lf 188425)) (node (lf 1098981675319459988) (lf 1098989367538040870) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 138003542139035) (lf 3309861)) (node (node (lf 82209907429036952849055752) (lf 76970511745036) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8523341879) (lf 1777825) (lf 3211625)) (node (node (lf 85837127663781805736230924) (lf 738671707447132180) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 8560262142083443753096) (lf 139104664576213) (lf 1135024766928781398)) (node (node (lf 12550791341) (lf 1071972167417741334) (lf 12550791341) (lf 12550791341)) (lf 120410953392339) (lf 14020102025499227619388) (lf 8043555122140730982430))) (node (node (node (lf 110512261243017) (lf 1126015366369067090) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416639157) (lf 115454224416818) (lf 12416639157) (lf 12416639157)) (lf 6241869853) (lf 3326259)) (node (node (lf 1243039680132481045) (lf 1125976880844161036) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 499769) (lf 136355079848104) (lf 3252619)) (node (node (lf 52231030431771) (lf 1071938082557181972) (lf 52231030431771) (lf 52231030431771)) (lf 12249052440094493409292) (lf 140204444672243) (lf 6346391615862070296604)) (node (node (lf 11879686309) (lf 945840589646643226) (lf 11879686309) (lf 11879686309)) (lf 134704738771141) (lf 140204578889951) (lf 9297996769550045495326))) (node (node (node (lf 1155085) (lf 1125974681820774408) (lf 1155085) (lf 1155085)) (node (lf 16845873339) (lf 1071972167417741382) (lf 16845873339) (lf 16845873339)) (lf 6376087631) (lf 3424585)) (node (node (lf 84626873552489231146975240) (lf 693632410490978318) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1614019) (lf 140203907735759) (lf 3359103)) (node (node (lf 1319065) (lf 90164651393046) (lf 1319065) (lf 1319065)) (lf 61028197523471) (lf 136905775554777) (lf 6862963500321660567580)) (node (node (lf 3288702993) (lf 1044925280483328036) (lf 3288702993) (lf 3288702993)) (lf 65426781003799) (lf 2105593) (lf 7822347327737772490804))) (node (node (node (lf 25840603766799) (lf 8560172030501967134728) (lf 25840603766799) (lf 25840603766799)) (lf 8389107741) (lf 778333) (lf 3539285)) (node (node (lf 1270064576834289691) (lf 945833992576876558) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 1468220762757857351) (lf 9445818464106941382832) (lf 981891931754414110)) (node (node (lf 22542605918217) (lf 4698030102) (lf 22542605918217) (lf 22542605918217)) (lf 7583965201) (lf 13946306040904549089338) (lf 8855274910680699322396)) (node (node (lf 1482805) (lf 945863679390810150) (lf 1482805) (lf 1482805)) (lf 14564384921) (lf 3293461) (lf 137449759055994)))) (node (node (node (node (lf 319503) (lf 134151224066070) (lf 319503) (lf 319503)) (node (lf 30239992635415) (lf 1071972167417741350) (lf 30239992635415) (lf 30239992635415)) (lf 138003407855819) (lf 3326247)) (node (node (lf 114908697043081) (lf 738667309400621068) (lf 114908697043081) (lf 114908697043081)) (lf 12819325111) (lf 1990851) (lf 3244399)) (node (node (lf 121506572230797) (lf 81368558387220) (lf 121506572230797) (lf 121506572230797)) (lf 1486246156383649867) (lf 139104933028021) (lf 8043483056850111528976)) (node (node (lf 12483674250) (lf 1099009158747635734) (lf 12483674250) (lf 12483674250)) (lf 1744981) (lf 16980599029) (lf 8043591150937750011934))) (node (node (node (lf 109962438312073) (lf 8781280757807751200776) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416622761) (lf 135247849635890) (lf 12416622761) (lf 12416622761)) (lf 6241755165) (lf 3375425)) (node (node (lf 954848893111279762) (lf 945832893065248780) (lf 954848893111279762) (lf 954848893111279762)) (lf 1056817) (lf 1630370142700265546) (lf 3539321)) (node (node (lf 855771900802187406) (lf 738675003700232214) (lf 855771900802187406) (lf 855771900802187406)) (lf 13758980293) (lf 140204444672183) (lf 6862900449926877265948)) (node (node (lf 12684992653) (lf 90164651409444) (lf 12684992653) (lf 12684992653)) (lf 121510330671253) (lf 140204578693311) (lf 8043708244528061857822))) (node (node (node (lf 1207006484530069517) (lf 8781388844198808289288) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 138001528610971) (lf 1099005860212703302) (lf 138001528610971) (lf 138001528610971)) (lf 6375989279) (lf 3260747)) (node (node (lf 101715094446217) (lf 882783596853903374) (lf 101715094446217) (lf 101715094446217)) (lf 46734412161093) (lf 139654084813006) (lf 954870333587488792)) (node (node (lf 160531650773029) (lf 1098968476816801814) (lf 160531650773029) (lf 160531650773029)) (lf 131406606491851) (lf 136905641238713) (lf 8043564128240474112028)) (node (node (lf 11879702697) (lf 7748542328248197529636) (lf 11879702697) (lf 11879702697)) (lf 1108007568621101266) (lf 3350935) (lf 8043618185729653817398))) (node (node (node (lf 113811198713999) (lf 1107960283043250184) (lf 113811198713999) (lf 113811198713999)) (lf 16980091067) (lf 761937) (lf 3408225)) (node (node (lf 8043492070650799079562) (lf 1125977980356050958) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 57729259970569) (lf 16846348531) (lf 878301994975412276)) (node (node (lf 89464347826477860678582280) (lf 137447141163030) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14027448465) (lf 139105067032763) (lf 8043681221830785957916)) (node (node (lf 33538661720085) (lf 1107993268392067110) (lf 33538661720085) (lf 33538661720085)) (lf 16711885001) (lf 3490073) (lf 1098966828892192776)))) (node (node (node (node (lf 581671) (lf 10805100582) (lf 581671) (lf 581671)) (node (lf 135252682408119) (lf 1099005860212703270) (lf 135252682408119) (lf 135252682408119)) (lf 9224371956933029675210) (lf 3457325)) (node (node (lf 10403094675) (lf 882782497342275596) (lf 10403094675) (lf 10403094675)) (lf 12819292335) (lf 1621361843598065704) (lf 3482023)) (node (node (lf 8117414157133615939732) (lf 1071938082556919828) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 113813212455051) (lf 1135043461982863540) (lf 8043681215233716191248)) (node (node (lf 11879686309) (lf 882790193923670042) (lf 11879686309) (lf 11879686309)) (lf 64327135043605) (lf 16980549821) (lf 7379535385880762466334))) (node (node (node (lf 1155211) (lf 666607516339306504) (lf 1155211) (lf 1155211)) (node (lf 16711622825) (lf 945863679390826564) (lf 16711622825) (lf 16711622825)) (lf 16980353243) (lf 3506497)) (node (node (lf 2080579607) (lf 666610812726706190) (lf 2080579607) (lf 2080579607)) (lf 1564833) (lf 16980222125) (lf 3277179)) (node (node (lf 999903581619609742) (lf 945840589646282774) (lf 999903581619609742) (lf 999903581619609742)) (lf 14027432077) (lf 1144050661371822294) (lf 7822131141761518780444)) (node (node (lf 16040468655) (lf 1071946878649942052) (lf 16040468655) (lf 16040468655)) (lf 8117540287063797563540) (lf 9445881521099197104318) (lf 9150566932148176764958))) (node (node (node (lf 112711552868493) (lf 909801896485896200) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094124077) (lf 1126034055449444422) (lf 4094124077) (lf 4094124077)) (lf 17114587355) (lf 3457357)) (node (node (lf 972878685320454292) (lf 1071934784022036494) (lf 972878685320454292) (lf 972878685320454292)) (lf 117111747322053) (lf 1974385) (lf 878304192388087836)) (node (node (lf 11544101029) (lf 4697931798) (lf 11544101029) (lf 11544101029)) (lf 1071978771065200842) (lf 9445854497302006923448) (lf 9150395794262824747036)) (node (node (lf 11879686289) (lf 111055640870950) (lf 11879686289) (lf 11879686289)) (lf 5973401673) (lf 3178765) (lf 8043735281518988918842))) (node (node (node (lf 927837190414786698) (lf 639588115450806284) (lf 927837190414786698) (lf 927837190414786698)) (lf 12684992669) (lf 1827037) (lf 3514795)) (node (node (lf 8043618172539877081226) (lf 81367216078868) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 114912455598217) (lf 68727597867093) (lf 1135014320561684532)) (node (node (lf 101716168319113) (lf 1107993268392067094) (lf 101716168319113) (lf 101716168319113)) (lf 16174948553) (lf 1144052860663513306) (lf 8043744272225569259548)) (node (node (lf 134702591025301) (lf 127550328717350) (lf 134702591025301) (lf 134702591025301)) (lf 67626072694859) (lf 3391773) (lf 1098966829160628236))))) (node (node (node (node (node (lf 1597587) (lf 1125988427461771284) (lf 1597587) (lf 1597587)) (node (lf 1098981675520925860) (lf 945866977925742630) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 121510733439179) (lf 3490079)) (node (node (lf 82208726765350394861289480) (lf 666609715362562060) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 4228341791) (lf 1810641) (lf 3260771)) (node (node (lf 33537051025421) (lf 1098959680723664916) (lf 33537051025421) (lf 33537051025421)) (lf 1044953874766045380) (lf 1675405039931916340) (lf 981894683016511560)) (node (node (lf 1044936280432255140) (lf 134148203790358) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 185823237144659) (lf 2072701) (lf 6862945487022662680606))) (node (node (node (lf 40134926082057) (lf 111059332055110) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825639449) (lf 1126034055449444390) (lf 3825639449) (lf 3825639449)) (lf 6241869909) (lf 3227955)) (node (node (lf 29139004497941) (lf 1071933684510408716) (lf 29139004497941) (lf 29139004497941)) (lf 516157) (lf 136355549880520) (lf 3309941)) (node (node (lf 52228882915351) (lf 945837291111596052) (lf 52228882915351) (lf 52228882915351)) (lf 1679437) (lf 69826975031351) (lf 8043492068447412797464)) (node (node (lf 12684992653) (lf 1107970178647638042) (lf 12684992653) (lf 12684992653)) (lf 134704470319301) (lf 115457138711704186634616894) (lf 8043618172535514284062))) (node (node (node (lf 1269899) (lf 909801896485765128) (lf 1269899) (lf 1269899)) (node (lf 67623924949019) (lf 1071967769371164742) (lf 67623924949019) (lf 67623924949019)) (lf 14832738461) (lf 3293509)) (node (node (lf 3691241495) (lf 882783596853772302) (lf 3691241495) (lf 3691241495)) (lf 1515681) (lf 1957999) (lf 3473789)) (node (node (lf 270353) (lf 90162503909398) (lf 270353) (lf 270353)) (lf 61028197556295) (lf 66528440393833) (lf 9371657643955939688476)) (node (node (lf 131404458745999) (lf 909817289648783396) (lf 131404458745999) (lf 131404458745999)) (lf 1761367) (lf 1056881) (lf 8043618181331607306286))) (node (node (node (lf 918828892453732493) (lf 1107960283042988040) (lf 918828892453732493) (lf 918828892453732493)) (lf 8389107765) (lf 17114587343) (lf 3293523)) (node (node (lf 50031738724379) (lf 1098956382189010958) (lf 50031738724379) (lf 50031738724379)) (lf 5302198343) (lf 16175194321) (lf 878304192522305566)) (node (node (lf 1384489) (lf 134148203528214) (lf 1384489) (lf 1384489)) (lf 5436448841) (lf 68727731871803) (lf 7600896313666168111132)) (node (node (lf 168228903354419) (lf 135247849472038) (lf 168228903354419) (lf 168228903354419)) (lf 14564384981) (lf 3457297) (lf 88519813898248)))) (node (node (node (node (lf 319497) (lf 10805100566) (lf 319497) (lf 319497)) (node (lf 9002857885867424645268) (lf 1107996566926999590) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 122610245066955) (lf 3326245)) (node (node (lf 79724190736521) (lf 693631310979350540) (lf 79724190736521) (lf 79724190736521)) (lf 4228243487) (lf 1712289) (lf 3260777)) (node (node (lf 86322065875085) (lf 7748371182666264117268) (lf 86322065875085) (lf 86322065875085)) (lf 1663051) (lf 139104664576181) (lf 1135026965952036954)) (node (node (lf 12483674284) (lf 1108000964973576214) (lf 12483674284) (lf 12483674284)) (lf 8929188018558074372242) (lf 114852675792889672658288700) (lf 6862972508620426952734))) (node (node (node (lf 92369178460297) (lf 1126035157578367094) (lf 92369178460297) (lf 92369178460297)) (node (lf 12416639145) (lf 127550328717362) (lf 12416639145) (lf 12416639145)) (lf 8389369941) (lf 3391797)) (node (node (lf 1243039680132513813) (lf 76970511974412) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 499761) (lf 8255299691) (lf 3277175)) (node (node (lf 86441664369572614550765582) (lf 1098959680724058132) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 114912724082885) (lf 136905775538391) (lf 6420178592157042720796)) (node (node (lf 11879686285) (lf 1125984577425817626) (lf 11879686285) (lf 11879686285)) (lf 119311307415701) (lf 140204578889919) (lf 9371783745845017919518))) (node (node (node (lf 24740957921293) (lf 738665108229881864) (lf 24740957921293) (lf 24740957921293)) (node (lf 138001394393243) (lf 1098993765584617542) (lf 138001394393243) (lf 138001394393243)) (lf 8523604059) (lf 3490121)) (node (node (lf 84628054252200188107210772) (lf 738668406764765198) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1663171) (lf 140203907735727) (lf 3383707)) (node (node (lf 1319057) (lf 909817289648668694) (lf 1319057) (lf 1319057)) (lf 61029271330831) (lf 136905775456441) (lf 8043555121041219354652)) (node (node (lf 3288670225) (lf 1071946878650204196) (lf 3288670225) (lf 3288670225)) (lf 65426780905495) (lf 2105585) (lf 7896161325630509187124))) (node (node (node (lf 43432789811215) (lf 8781532959386884407304) (lf 43432789811215) (lf 43432789811215)) (lf 12685107381) (lf 778329) (lf 3391835)) (node (node (lf 120407194837147) (lf 1044913185855422478) (lf 120407194837147) (lf 120407194837147)) (lf 1646665) (lf 16577896691) (lf 878301994170105896)) (node (node (lf 57727112241189) (lf 111055640870934) (lf 57727112241189) (lf 57727112241189)) (lf 14027448525) (lf 140204713140467) (lf 9150422815860589019164)) (node (node (lf 29140480991253) (lf 1044942872669356070) (lf 29140480991253) (lf 29140480991253)) (lf 14564368585) (lf 3326229) (lf 725156514947497992)))) (node (node (node (node (lf 581647) (lf 135250735710230) (lf 581647) (lf 581647)) (node (lf 65424633258023) (lf 1098993765584617510) (lf 65424633258023) (lf 65424633258023)) (lf 120410684874907) (lf 3506473)) (node (node (lf 7674638256168252850316) (lf 7748371178268217606156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819325103) (lf 1982658) (lf 3285391)) (node (node (lf 103914386137229) (lf 909808493555662868) (lf 103914386137229) (lf 103914386137229)) (lf 1486246157188956235) (lf 136905641074869) (lf 6862900443329807499280)) (node (node (lf 1417261) (lf 1108016358136594454) (lf 1417261) (lf 1417261)) (lf 64327135158341) (lf 139105067245789) (lf 6863008537417445982238))) (node (node (node (lf 900812294652559497) (lf 639585916427550728) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416622745) (lf 137447141326898) (lf 12416622745) (lf 12416622745)) (lf 8389369885) (lf 3408193)) (node (node (lf 954862087250813074) (lf 1071933684510670860) (lf 954862087250813074) (lf 954862087250813074)) (lf 96718788214909369626001440) (lf 16980517069) (lf 3187075)) (node (node (lf 999887088878043278) (lf 84664945688598) (lf 999887088878043278) (lf 999887088878043278)) (lf 14832738507) (lf 136905775308983) (lf 7379409283991684235292)) (node (node (lf 1433647) (lf 909817289648685092) (lf 1433647) (lf 1433647)) (lf 134705007206549) (lf 140204310388959) (lf 8043735266125826129950))) (node (node (node (lf 1207006484530167821) (lf 74770146443272) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16845856923) (lf 1108013059601662022) (lf 16845856923) (lf 16845856923)) (lf 8523603999) (lf 3293515)) (node (node (lf 119307280490633) (lf 78070023503886) (lf 119307280490633) (lf 119307280490633)) (lf 178125984563269) (lf 139654084812974) (lf 963877532842246168)) (node (node (lf 160532187643941) (lf 1107975676205760534) (lf 160532187643941) (lf 160532187643941)) (lf 122609439694991) (lf 136905641107641) (lf 6862999529118679597084)) (node (node (lf 11879702673) (lf 9076743930354720194596) (lf 11879702673) (lf 11879702673)) (lf 135254427492562) (lf 3482023) (lf 8043681238323460374586))) (node (node (node (lf 113811198828687) (lf 8781596009781667708936) (lf 113811198828687) (lf 113811198828687)) (lf 12685058221) (lf 1056857) (lf 3440993)) (node (node (lf 8043618172539944263826) (lf 693635708220522516) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 99135754527527676485877768) (lf 16577880275) (lf 954870335466537012)) (node (node (lf 89464347826477860678565896) (lf 107756837699606) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14027432137) (lf 140204578857147) (lf 8043699236229295472668)) (node (node (lf 64324987297813) (lf 1126007667169984550) (lf 64324987297813) (lf 64324987297813)) (lf 16711884953) (lf 3522841) (lf 1107974028146950152)))) (node (node (node (node (lf 1122313) (lf 17247551526) (lf 1122313) (lf 1122313)) (node (lf 135252682408119) (lf 1108013059601661990) (lf 135252682408119) (lf 135252682408119)) (lf 8191345281055680184474) (lf 3506477)) (node (node (lf 14161191059) (lf 76970511876108) (lf 14161191059) (lf 14161191059)) (lf 12819292319) (lf 136905372803273) (lf 3506545)) (node (node (lf 8117414157133615939724) (lf 1098959680723795988) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 981897982156300482) (lf 1117027414004367540) (lf 5829873772398985314328)) (node (node (lf 11879686285) (lf 84667093270554) (lf 11879686285) (lf 11879686285)) (lf 102762974726248130400632852) (lf 9445872513900345000124) (lf 7527109338470707314718))) (node (node (node (lf 13624254603) (lf 74769341005832) (lf 13624254603) (lf 13624254603)) (node (lf 16711622809) (lf 1071964470836248644) (lf 16711622809) (lf 16711622809)) (lf 14832853149) (lf 3522881)) (node (node (lf 30238650343447) (lf 666610813532012558) (lf 30238650343447) (lf 30238650343447)) (lf 1548473) (lf 16913400012) (lf 3375485)) (node (node (lf 1318945) (lf 1044919782924828694) (lf 1318945) (lf 1318945)) (lf 14832738501) (lf 1144050661371822262) (lf 8043492070646436053020)) (node (node (lf 131403519221903) (lf 1098968476816818212) (lf 131403519221903) (lf 131403519221903)) (lf 9003002018649834406036) (lf 9445881518900173848766) (lf 9298140884738121613342))) (node (node (node (lf 774704907479523466) (lf 945830694041731080) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4094124061) (lf 1126035154961088582) (lf 4094124061) (lf 4094124061)) (lf 14967070879) (lf 3490125)) (node (node (lf 972878685320454280) (lf 1098956382188912654) (lf 972878685320454280) (lf 972878685320454280)) (lf 954875284611965122) (lf 13577380161132323012656) (lf 954870333855924252)) (node (node (lf 12080971941) (lf 111055640772630) (lf 12080971941) (lf 12080971941)) (lf 999913480378728590) (lf 9445854496202495295672) (lf 6863008536317934354460)) (node (node (lf 16174686381) (lf 115454224252966) (lf 16174686381) (lf 16174686381)) (lf 5973401625) (lf 3326221) (lf 8855419042361449857082))) (node (node (node (lf 927837191354318991) (lf 639588117598289932) (lf 927837191354318991) (lf 927837191354318991)) (lf 16980091053) (lf 1827033) (lf 3539297)) (node (node (lf 1286173) (lf 81368558256148) (lf 1286173) (lf 1286173)) (lf 128107668906181) (lf 68727597867061) (lf 1144021519816441908)) (node (node (lf 128105521160357) (lf 111055641034774) (lf 128105521160357) (lf 128105521160357)) (lf 14027399313) (lf 1144052860663513274) (lf 8855419025868775440412)) (node (node (lf 103915996881045) (lf 130849266253862) (lf 103915996881045) (lf 103915996881045)) (lf 50033349713947) (lf 3440925) (lf 1125988426924900364))))) (node (node (node (node (node (lf 13020315786) (lf 88521021014038) (lf 13020315786) (lf 13020315786)) (node (lf 1098981675520925844) (lf 1044946171204288550) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 138003542139083) (lf 3178789)) (node (node (lf 82209907429036952849072140) (lf 9002677717688710758412) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8523341883) (lf 1810593) (lf 3309923)) (node (node (lf 51129237069837) (lf 1107966880112623636) (lf 51129237069837) (lf 51129237069837)) (lf 972891882211803272) (lf 1675407238955171892) (lf 963886881576763476)) (node (node (lf 1044936280432255112) (lf 135247849635862) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 185823505580115) (lf 68727732084829) (lf 8043537107742221467678))) (node (node (node (lf 92919001391241) (lf 127554154201158) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825541145) (lf 107756837699634) (lf 3825541145) (lf 3825541145)) (lf 6241869901) (lf 3277107)) (node (node (lf 46731190542357) (lf 1098955282677284876) (lf 46731190542357) (lf 46731190542357)) (lf 516153) (lf 136355549880488) (lf 3342709)) (node (node (lf 34636696870927) (lf 882786895523250196) (lf 34636696870927) (lf 34636696870927)) (lf 42336231399437) (lf 1684412239320891446) (lf 8043618169236979400728)) (node (node (lf 1548461) (lf 1125984577425555482) (lf 1548461) (lf 1548461)) (lf 117112149942421) (lf 115457138711704186097745982) (lf 8855274911780210950174))) (node (node (node (lf 13624369291) (lf 945830694041600008) (lf 13624369291) (lf 13624369291)) (node (lf 11585104751533025091610) (lf 1107996566926999622) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 16980353181) (lf 3342661)) (node (node (lf 5838725143) (lf 78070023372814) (lf 5838725143) (lf 5838725143)) (lf 1450145) (lf 13503521126143666798638) (lf 3506557)) (node (node (lf 1319071) (lf 90163309215766) (lf 1319071) (lf 1319071)) (lf 52232104534031) (lf 113643749955257345633878072) (lf 6862945485923151052828)) (node (node (lf 1071961176731410574) (lf 8560172045895129923620) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 65426781003847) (lf 2105599) (lf 7822257255745224917044))) (node (node (node (lf 1171471) (lf 1125974681820905480) (lf 1171471) (lf 1171471)) (lf 4094009373) (lf 14966972575) (lf 3342675)) (node (node (lf 50031738740763) (lf 882783596988366862) (lf 50031738740763) (lf 50031738740763)) (lf 5839069255) (lf 16175194289) (lf 954870333990141982)) (node (node (lf 26940786663461) (lf 135247849373718) (lf 26940786663461) (lf 26940786663461)) (lf 5436448785) (lf 69827243499579) (lf 7822257242551085383708)) (node (node (lf 168229171789875) (lf 137447141163046) (lf 168229171789875) (lf 168229171789875)) (lf 14564384969) (lf 3490065) (lf 88520082333708)))) (node (node (node (node (lf 581641) (lf 17247551510) (lf 581641) (lf 581641)) (node (lf 31339772796967) (lf 1126010965704917030) (lf 31339772796967) (lf 31339772796967)) (lf 138003676356811) (lf 3162407)) (node (node (lf 97316511015053) (lf 738667307253137420) (lf 97316511015053) (lf 97316511015053)) (lf 8523341871) (lf 9445732885817342951584) (lf 3359083)) (node (node (lf 121506572230805) (lf 81367216209940) (lf 121506572230805) (lf 121506572230805)) (lf 58829979623499) (lf 134706483601589) (lf 5829873768000938803216)) (node (node (lf 11678351498) (lf 1071984262045827094) (lf 11678351498) (lf 11678351498)) (lf 8929206032956583854226) (lf 14020102025499227422780) (lf 8043564129339985739806))) (node (node (node (lf 109961364504713) (lf 630578717172793352) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416639129) (lf 130849266253874) (lf 12416639129) (lf 12416639129)) (lf 6241820701) (lf 3359035)) (node (node (lf 117110136348821) (lf 1044912086343630860) (lf 117110136348821) (lf 117110136348821)) (lf 466993) (lf 7449960523) (lf 3408249)) (node (node (lf 105014032031887) (lf 8781596016378737475604) (lf 105014032031887) (lf 105014032031887)) (lf 14027432139) (lf 136905775538359) (lf 6641539521041959993372)) (node (node (lf 12684992677) (lf 90163309232164) (lf 12684992677) (lf 12684992677)) (lf 134704738771093) (lf 140204578824415) (lf 8043681222930297585694))) (node (node (node (lf 42333143965709) (lf 7231862342004387381256) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819325083) (lf 1126015363751493702) (lf 12819325083) (lf 12819325083)) (lf 6376087583) (lf 3162443)) (node (node (lf 84628054252200188107210760) (lf 738668408912248846) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1728707) (lf 132507191861423) (lf 3539327)) (node (node (lf 1351717) (lf 945846087204503574) (lf 1351717) (lf 1351717)) (lf 131405666967755) (lf 136905775325369) (lf 9297933718055750565916)) (node (node (lf 7583703057) (lf 1098968476817080356) (lf 7583703057) (lf 7583703057)) (lf 1108007568621101266) (lf 3187075) (lf 8043735278220454035508))) (node (node (node (lf 43433863553039) (lf 1071931485487415304) (lf 43433863553039) (lf 43433863553039)) (lf 12685107373) (lf 778321) (lf 3318163)) (node (node (lf 120409073901723) (lf 1098956382189174798) (lf 120409073901723) (lf 120409073901723)) (lf 57729259987013) (lf 16846332147) (lf 981891932425502760)) (node (node (lf 57727112241161) (lf 115454224252950) (lf 57727112241161) (lf 57727112241161)) (lf 14027448521) (lf 140204713140411) (lf 9297996768450533867548)) (node (node (lf 64324987412517) (lf 1071964470836232230) (lf 64324987412517) (lf 64324987412517)) (lf 16711885013) (lf 3408153) (lf 88519813021704)))) (node (node (node (node (lf 319511) (lf 137449758998550) (lf 319511) (lf 319511)) (node (lf 65424633258007) (lf 1108000964973576230) (lf 65424633258007) (lf 65424633258007)) (lf 138003407855771) (lf 3522857)) (node (node (lf 7674638256168252850312) (lf 9002749775282748817420) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819325087) (lf 1908841) (lf 3408241)) (node (node (lf 6936696433977169445004) (lf 945837291111497748) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1486246157188972619) (lf 139104664330421) (lf 8043492064049366286352)) (node (node (lf 1351112876781576204) (lf 1126030756914511894) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 46734814781461) (lf 16980599005) (lf 7896026205547059920926))) (node (node (node (lf 9597722763) (lf 639585918575034376) (lf 9597722763) (lf 9597722763)) (node (lf 16711622837) (lf 1071967769371164722) (lf 16711622837) (lf 16711622837)) (lf 14832853205) (lf 3440961)) (node (node (lf 954862087519248530) (lf 1098955282677547020) (lf 954862087519248530) (lf 954862087519248530)) (lf 1564857) (lf 16980517037) (lf 3219847)) (node (node (lf 999903581619609754) (lf 84665750994966) (lf 999903581619609754) (lf 999903581619609754)) (lf 13758980237) (lf 140204310421719) (lf 7526983236581629083676)) (node (node (lf 61026049777679) (lf 945846087204519972) (lf 61026049777679) (lf 61026049777679)) (lf 134704470204565) (lf 140204310388927) (lf 8043744273325080887326))) (node (node (node (lf 95118293082253) (lf 882780298319020040) (lf 95118293082253) (lf 95118293082253)) (node (lf 1126004373065261210) (lf 1099009158747635782) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 14967070935) (lf 3342667)) (node (node (lf 119309428007061) (lf 909805195020779534) (lf 119309428007061) (lf 119309428007061)) (lf 178126521434181) (lf 131957436039342) (lf 981891931351760920)) (node (node (lf 160532187676709) (lf 3355754518) (lf 160532187676709) (lf 160532187676709)) (lf 131405532717199) (lf 9445854497302812360920) (lf 7822230220953321111580)) (node (node (lf 16174686383) (lf 107756703334438) (lf 16174686383) (lf 16174686383)) (lf 135254830153943) (lf 3514795) (lf 8043699252721969889338))) (node (node (node (lf 783713206245908618) (lf 9002956938666584981512) (lf 783713206245908618) (lf 783713206245908618)) (lf 12685058205) (lf 1056849) (lf 3473761)) (node (node (lf 8043618172539944263818) (lf 738671705165316116) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 99135754527527676485861384) (lf 16846315731) (lf 981891933230809140)) (node (node (lf 97318121808009) (lf 945863679390810134) (lf 97318121808009) (lf 97318121808009)) (lf 16174948557) (lf 140204578660539) (lf 8043708243428550230044)) (node (node (lf 93091568025198314593337364) (lf 111055641034790) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1794139) (lf 3244315) (lf 1125988426656464904)))) (node (node (node (node (lf 1677860873) (lf 107756837699617) (lf 1677860873) (lf 1677860873)) (node (lf 16510288055) (lf 1099009158747635750) (lf 16510288055) (lf 16510288055)) (lf 9224371956933029675162) (lf 3522861)) (node (node (lf 14161240211) (lf 909804095509151756) (lf 14161240211) (lf 14161240211)) (lf 17114325175) (lf 136905372803241) (lf 3539313)) (node (node (lf 8117414157133615890572) (lf 1107966880112754708) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 927853687049044106) (lf 1135041812513849524) (lf 6862891440528599253016)) (node (node (lf 1450157) (lf 909811792090546202) (lf 1450157) (lf 1450157)) (lf 119311307530437) (lf 2089087) (lf 7600896314765679738910))) (node (node (node (lf 10403045515) (lf 74770146312200) (lf 10403045515) (lf 10403045515)) (node (lf 1531963) (lf 1098986069003124804) (lf 1531963) (lf 1531963)) (lf 14832804045) (lf 3547567)) (node (node (lf 47830836387863) (lf 9002677718788222386190) (lf 47830836387863) (lf 47830836387863)) (lf 1548465) (lf 16913399980) (lf 3391869)) (node (node (lf 270367) (lf 1071941381091704854) (lf 270367) (lf 270367)) (lf 13758931085) (lf 1117028513516011702) (lf 8855148809891132719132)) (node (node (lf 12819226767) (lf 1107975676205776932) (lf 12819226767) (lf 12819226767)) (lf 9002984002601856041108) (lf 1056895) (lf 9371927861033094037534))) (node (node (node (lf 918820095555379338) (lf 1044909887320277000) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8389107771) (lf 9076843034835289964626) (lf 8389107771) (lf 8389107771)) (lf 14967038159) (lf 3162451)) (node (node (lf 1269787) (lf 1107963581577871374) (lf 1269787) (lf 1269787)) (lf 112163609419970) (lf 111225898279995991730552880) (lf 963877533110681628)) (node (node (lf 12081004709) (lf 115454224154646) (lf 12081004709) (lf 12081004709)) (lf 8781650092566125297806) (lf 2056315) (lf 8043600157037493141532)) (node (node (lf 11879653521) (lf 127550328553510) (lf 11879653521) (lf 11879653521)) (lf 5973385241) (lf 3375377) (lf 9150566947541339553850))) (node (node (node (lf 927837191354310794) (lf 6051198665889813790732) (lf 927837191354310794) (lf 927837191354310794)) (lf 16980091037) (lf 1827025) (lf 3162467)) (node (node (lf 15944730714125) (lf 945837291111366676) (lf 15944730714125) (lf 15944730714125)) (lf 128106595131529) (lf 68727329169461) (lf 954870335600754742)) (node (node (lf 128104447385737) (lf 115454224416790) (lf 128104447385737) (lf 128104447385737)) (lf 16174948497) (lf 1144052860663316666) (lf 9150566931048665137180)) (node (node (lf 134702859460773) (lf 134148203790374) (lf 134702859460773) (lf 134702859460773)) (lf 67626072694811) (lf 3473693) (lf 1098966829294845966))))))
set_option maxRecDepth 524288 in
private def p18711 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x151e2e1854682130504084410b8282042a2d2c5bf0b4905162df85a6810b0514042458b8b82162a045c1450115021e0a2808689c3171427040d182860342066c1430199032e0a180ca819f050c067458d8b8216322c8c5c10b2116262e085888b1f17042c744dd8b8a137230fc63f0c3d18c633d864c8c0b19ec302462b8c6218aa2f6c6310bd9177631885dc8bd719bc2f5465b8d36196a30dc69b0c35192e358864a8cdb1b0433646598d821962259c6cd096519f634a86a28bf31a542fc46778d6e1a2a33ac6b50d4112ce34784b289231a1c24844798cfa11e2339c67708f119c633a84788c7719cc23c46398ce211e215ac63b056904fe31c82b481130514044412d827e04b2573c14d16592b760a68b249597051456e4ac98b8a2b9a2e6c2cf160517261658ac881ef0fb407b45c786ea2b2a04cc14d0131025e0a680968237052408d42df85960b7a04ac14d012904660a48118822f052408b411d8292047218fc2cd063d04ee0a3813a826f051c09b44eb8b9a13aa1c6c2cf07190b7616582dc871f0b3c1c74391859e0e4218ec2cd0639036e0a580da86430b34190455d8b9615722dec5c70b79156e2e5855a8ab3172c2ac45578b96155a09ac147026904e60a381388b77171c2dd45b98b8e16e22cec5c90b392c5e01d8b3c95eb05345944ac385962bd235cc14b162d1aae0248aae8c7b0ad423c8ac30c7918ce31982b48d070ad431f863c8ccb00dc04680608a4b124453a86870d0619bc35586650d7214941c44a61811a01da40ecab107111a4e2488a610d25203e1fb83169017203c40e880f10152cf60d481909677010403f4323882a0c8a356c6950d591aee34a86ba94e312bc538456b895a16842b545d18962100418b456b8ad6174435c480b8032202a342c68507112ce61098a748d231adc34846898d121242292c5250ad52cde17782d480df01b4037878e966b1004599c4b114dd2cc60a080a7044e0342597c02303960134585450b8a161252596c1db01292cae06980b496530dfc0f18096964f0dd421c848e89bf171426f4b2586fa0252591c5c9046e144c2ac411f8292047a590c26b0b1d2c5e1178b16963f0514027843302152c760a08267009a042a58dc1ef03ea248a58cc4f1059e02741d4838e8bcb08a41f184790bca033258bc3eb01b52c16053842f15fd179e33d85e695bb073c1b580868fc700e456e45d7886a175c58247838d8e180633d86008ee313b424a47458fc61e0c3b880e70e891f8e58b87ad01c61f8a554caa909c12c5e07280e10f7d2c560248006962701040034b11828610d40528b0495ff050c57f4637856a033c31b85f18d6217c2587c09b000d2c3631b82b49617050c068808b161317c435885e28be719ec2f94b078086001a56cc09b15b12c16135810a960702741c6426589fa0992580c4790bcb17c435886748bab17542f246038d9a180a171c2cb05c52bfe06885fb02152bf631186a98d6e1aa257dc3851516079257cc38505cf0b9c16b4af78bd20b5257ac2ff05bd191616c85e98c8a05522ecc5d90bd12bce32082d88cff19fc2484a77892229dc1894af185aa19140a945fb8bf61b042f746998baa1a62577c03b000d2bb61688aeb81460f0a30bc5d90c2d2ba6023800695cf073c1b584e084cb09942c846af84d610d42a385910d5e1afe36086be95cb2b8c16c45cf8922173c33f4ae38c8e2a7c0ab46458c16183633786448ba718342e982d895c313c424a45f58bb217d256fc2d50c83124432086b50cfd175e30085d70d8e164256ec09f000d2b6e01f80fa95b300fc0034ad783ea055a56ac5c708ca123a3a7c49f0ab909a6134825f04b61d3a134c74b04d21dba07bc37501ed2b06560810a95a70dbc00382cb060d2b4601c8060959f13bc24a40f785b60c1a07ac0f7000203d2566c2cb06de1164564835d091e0c641f682e295970b6c21f8342959310dc21c82e28c6b18d415a435d86de0d72563c2cb05c12b1601c805c9587176433e4ac188f217ec36086728c331b0430c46698d8219a233cc5d70cf211e255ec26915792afe23e835c957b10c40cc832b0c3a197633d865c8d971b343654abb86321072316c6c10c592ae607586610bef1aac2fb4ab78946157255ac4f3092904ce0a38132954f0b2c55340dd82960372559c147052e04ca558c6510cc12ab61358aac955f0b34191462f8d9a18ba556c5c1086a0ad4085863515571b042fd4aa9856a1a6434d8638954f0e9c1c74aa58402057a340c6810921192633786488c1f29fc30745d38ba6191a309c5d30c25194635586509547062c25f4aa1872a2a4254fc5d30c19181e19282d88b9f173c3038156953b0e1c54dc2d9153329a432f4a9783d62a560f38a8b070d2a4e33786648d0b1a142484a9189220e1c342c6850cc71a543314a8f866612f2546c38903d22a2e332866f0c512a2610a8a75892229d40f440ad81fe02b2543c21503d12a16342849094f307bc53c8a8382ae2a063108a7f8d6a181a53eca7914f729d42484a7983de079a2edc6b50bb529de530865094eb1a14313c6950c4d29ce1928a6e94db29b418b4a7189220d1434383170cab19bc32a4a6f862a29b62e8865094d70c5416c864f14d31ad43204a67806e023403d4a65806e001a2e8c5d114c71a0c2484a618d561a0a407c0170036203a308c6b70c21) (ReplayFast.packedGroup 6 0x132c3cf471f828e05240a5871f01c61c8a3c0cacb01fe03323bfc14d027a05240a587690f021dfc38987210efa090412185c10452073c1b586830d3e13723ddc77f01c21eea634c0e1086a1ef2392c1470292052c39280e10e41181605e82230c0a04b2633c1470292159c2b18bce8f57051c0a485610edf1dbc3d54b4d878e2d32582c4391609319622b83d087632b3c2dc41db846e14542ae409983b602621d5c3ab07620b22631c333064131860e1819298bf13cc2c14c5d97260ffc55c4c5b86420db45574c5989de164c2c04c57874e0b8a191c2cd064531560df81b904152ff60f68be582ae079c0ca823f03212d4e1b684f717ca13dc5a98bfd071d314e1cf8ac698a30e5c1c34c4f97de11641904c4d847e2a52625c3cb151931262568a8495072a0c0f34c4783da079a622c5490a352c362f88b0c8bf70a9415385fb0215310e135858c988315242554c3f832a055a3f6c14d0296059401080350fd917a605380a50bd130f60d8815e97270ffc1c44053864e014a584c4af1725137e0e7836b09bd0dc616684cb06e20d6a13cc4930a32147413c823304150f6611483e3019e2c2404443d587b211f41ea4c3b8596120c242830486bb0b341ae4c39859611fc23e8304986f08b40e98186986b11a409d4b6980262da2619c3ff070d30c60d781ab041530be1c28a9995320b5a616c357063d068601d81a10321307e0d0818f03222fa460f42e188ae0b241f383e505c12b3622b8acc984f068c2614c1f83422eec60f8c2702bd30ae0da818e985306440c7815b02be308c1368c28984f09b46134c29852a309e0e9820a984b111408f4c2382be08cc0ad4c21870e1a96352850482f705ec0ae4c1f83422eec119815e983b0dec2754c1b81fe243a60cc11500c5305e0c681910082071a60ac049063d304e23285ba973b11945ce4bf5832609bc0c74acd87ce2b325cdcbf5173530460d38c0f84960642606c1a91799301e0c98c07031d302e14e84630275302614b813a980f0764137820a980b0e1c601c5ed0ccd30060a6814b00592ffe1b884cf03ae13aa5fec3e517f7117c1644bf988260c82077c29708ba03bc09b4bf784422fd629784948b4f08ec2d34bf38c32065a5f8c461053e14e42dc4bef86660c7a2fdc5fb01992fb620984f7064200041c74beb867e0b7a5f4c03b031e0a540c84be789c6135a5f2c439087e0e3a5f1c06300be076c04b4be1816e02cc11a80dc96630d04405c4e30981074640581d0964f202c5984acd90162c9a247c80b15990b26405848e8417202c164420984160af41044bdf89d6075c5eec19f031d1e5e09082170f2d2f3e5e787bc8edf038c3b745078a0e0e1c352ca930d492c9659283868bd317a416b4bdb87322a425ecc1f117452f5e27b84948f171dd43d880e10fad1e26103815e8e571cac3c580e50f112f56046802e97a709540c84bd195260e1a5e7c7e101c21e02553c09d154d2f3601d806097970ff41c34bc98c4e07925e3c039021a018a5e2c1eb1787043404d80b68d0b0f2c3424bc1808e105419040c38f461e5406187228f5b15843d64bbf809206425dec3c70d6d2eee0d0815a8d53085c3544bb98a4216925dbc1ef17452ed633a867e9767095458b4bb1814a2bfa571cae305a92ebe0b2819502a52eb60d4803b031d2eae1938a7697531afc31d46418c820b5a5d3c3fb07112e961fd8684974729ec0f24ba1808a09540c946778d0219dc24d4b9f807a0cdc18f4adf85de2b7a5cec4d10b792e6e118855a9733046408e82770169210600680171081105e27b8417013e0e3a5cbc00d172b005c4214b93868a0c4a5c8c46506b52e3e0078854971b1afc31a4b8b87260fdc1c74b89803628ba513c01b144d2e1e00a89e8970b085c0f447e3859e1f8a5c1c2cf159d074613a81d105912e060068017108d2dfe006886882c708540b14b7d842a0792281c5450a052dee1ca891c96f325641ca89649497006c5254b778032258a5bac00d10852dce00b89f896e3005c4ba4b6f8466061a5b6c1e300f52dae4ce809b12252da6004885896cf07e40ae405581fa01525b2c39307ee0e1a5b1c9f916c300644af42218462156210fc221056e087a5afc01712a52d7600d8a3c96b706042ac4b59801e21725abc37b07da0c125aac3a505c52d4e27b8390811f023c02e4b51868a29da5a7cab1070d2d361cc83849683085c5a045dd85fe2b1a029c2d500a617743234b4b802e252a5a4c2290c790bae1a282ea8c0b181415a4947842a251a5a3c9b3168b00644a24b43859612525a0c1ef03c92cfe0468030967b0c941c982e28a0b151428246b78d6e1242598c24d04a60b222b6c56d09292cbe28286750c4125464e6801912a12cb60f5851c96530f1c1e5894a964b2a4c3054b2183da2b02582c4ef0b2a1602581c3970d612b0654181e4956f00e4556c2cb000d1aa634086a90a4d2a6e00c89568e9f27a4366c01912b11b062a283990a091ade54983848d6b2ac418a46b195360e12357c0390136043407c46578c56195a18bc3fd062d1a8e1fe83888d43137434dc6990ce51a561db82e28283050456045e586d22cba0a1c1430bc9175e0a085d68d1f1704357468b87be2c12343c14115590c8e02383228cf70f7c598466f8b822c82132c5c304c9193601c8b0e8b97172c3a7463f845a08622d3c5cb156d)) (q (ReplayFast.packedGroup 6 0x29c3ed8bd7077903360a6871902161f0c0e5810102961c9c07a813d019a11d423883e3163a1e54300828905690336160848709f204ac3f0859d029a1c6408587c302961c9c38180f50916051c0a485e50faa0334219842f0f161f6c16d8bd7077103360a6871902961c9c08587c30bca1f5402681cb09f204040a387a501ea122c09e8b1d15fe17f430080210be21f0406685a702461e542e182b48257053438c810b0f8601340e5814b0e4e051c3d280f5086a05043ca83e3045204ac0518687024617ea095c1410f2a13ec3ed84fd0f92052c39382290256053438c810b0f8601340e584f9020203d424582c50582121c10683c3029e0b6c0cc87d5161a18720a0c4f9029a1c6408587c30396076c3ee85c10202052c39380f509160b1409e855d0512172c24e87c10faa089c58682b4825713e40a6871902161f0c0e581db0fba01340a5872709160b140a487d700ca04ac3ca855d0b9612743f687c08257053438c836702161f0c02681cb09f204040a58727028e1e9407a848b058a0b0424384fd09f60f8c11487c90fb604ac051820d0786053c1688abc825710d42e0868702560502085c4f90202053438c814b0e4e051c3d280f509160b1416081050fa6170421a8207055e07340e787c10fba172c25c87950fae13f41f18367009e1f240ac820d0146042c0a085fd024a17c40664207820a1f4c21a814d0e32051c3d28481091a076c3ee84b90fae0d9c02782070baa196c043832900ce01ac036830d0f8a1f64267835e840f053438c81050fa6076c3ee84b90fae013c080814b0e4e0b1416085ff163e2c4405182070f91076e21a85c10202053438c814b0e4e051c3d2870301ea122c162813d029231d41b587950aba0a2424b8ac90d3a1a7c34c85e70d06305c11187c10eba169c64187d50e8a0f8422a8672820b04040a6871902961c9c25b84bb0fba1f5c0278433020a17fc08580a303b602943e441db858a0b041034105829a1c641b581cf090212342ea865b0d322b2c19484dd00ce0d2418684c506be1f62080c0f505560ab4133810504c6040413587c30f921f8425b87dd0e36053438c836b02961c9c245808b1616179c1ef83e30d3a1f6c3ca84e1092e076a38dc14d0e32052c00f87268d3716441b38ba88cd7073c1b58aa88cd305240a687130ed203d40e581cf0e9a12dc2d04659896a1eaa2c4c36b0d362b221cec367009e18ec32c83288107051c0a480f518b218b405480e30dca1f7c3a2844d0b7e053438a842b0e3e13e409e814b0a22144c05c87a10f220f7c0538225010502a607a862d0e3e316427c814d028e04f40a4814b0db61c4439987df089e1d142df85890a22144c05c87670eaa10941ef82250152020e402840107fe200c1ce803d0cd619a43fc85f50c76020c0684589828e05243998291089e0534388871f09160b140a5876f0f5610a42c486bd0d8a1b2c34c85a5028a1484262855b092e2b243b5849f093a1fd43a3462d98b213e407a848b058a05340a3814902960394073870f0db21c743ef87450ace1134143862d0e86097c2c586bd0d8a1b2c34c85a5028a1484262855b092e2b2439f849f093a1fd4394462d828e052c0a4871d0a22144c05c873b0e5e02a440241f7828e052407a8c590dc21f7c3a2873d050a1c9427c813d0482319c12285110a261de43ac8225015218d431681f68b43051c0a4877d01c21ee2012c147029203d424082bb0b721d1424582c50ab61c940a6814b09c6127c24e80351902168401080250e3532060a381490e9203843c34bcf8ee22f3a60bc021044e022c0828682979f122c162855b029a1c640a5872709c6127c24e87c10feb00d401085a18fee1fd42d087f08fbf120415d8c8a8f2b03d43ca87de8fa703d40a38149179d1f1e24582c50582121c05180a7014a081c1de87c68f770b1c15d8c16831b068c0c64795828e05243dd475d81ea051c0a487d30f2a038c3ae4b9d8b0215fc2798b9c9033134464040f5828e052407a880700322062645c7710b71322627184d4990f073c26e46a1839e0dac3504c85859a12525a4c3e3169114a62d08528807b00f419b832098f705fc0ad481d8a9212923dfc81d06291eb61fd8a6e8acb1eb42b285630f7d1eb63d687a498ef17d42ec8c768f031e041b581cf0c7a0ad408181070bce17cc565812101991e060e7878098eb073c1f1822904d631d43c0c12b0252049415a85e70be61e0263ac26b086a0dac0e783e3045218f423c81270246176456580ff02850a2638181470f4a052414882890e8a320c3e94b0d8be6179c1f08c78905b122c0a38227044a1e1c3c985150b4d1b3e24582c5028e1b3c36485a50a42156427c851118f50ec62458481058a0aec29883b10ab1168e0a386eb02920a0414387990b1b320c3a244df844e073401082b5161a179c63a4221828e052407086eb19061d140a6871706d6097424582c5027a2c8c2ad822118d21ef42bf849709f220b42c686c50d8e1a6433c85a309bd320e2458481057614cc1d882209903120415d8c7f8b7a16ec63ec4f30b0131ee2c687bc98f3008c1b48c7781a231d607f808a961b00840e68b0d01a10c2600e830898e714543bc4c71828e052407380e50aca1d0a637c14d028e1c540e787a698db051c0a487a901c61db23b7c14702921dba635c14d028e1c541b583630f4e) (ReplayFast.packedGroup 6 0x1b43bb80f700d620643a940f7804a05243e980a7085a1de40a380f508621e2c235876904be1704043873d050a052c390814d0e261b8409e80f680db052401287d3014e10b43bc814701ea10c43c5846b0ed2097c2e080870e7a0a140a58721029a1c4c370813d00da03de302875f19061e54114813f0baa022400e802301ee1dca03ec7d3028e0524012873d029a1c4c3b486e101ea120415d855f0ac6161c04287450eee16ec2dc806d0ee21ffc0e1807c814f052401287690fa6097c2e08087028e1cf4142814b0e42053438986e101ea04f405385630e8a02143bb806d08a618145a4875f19061e52042c55f09020aec0a3814901ea1f4c01287690ac61d142dc85bb098a1b84042877f01c314ac24a40a7829200943b4825f0b82021c0a3873d050a052c39086e101ea122c162813d0b1e1af436386c90d961a0c1118229044a1d7c3ca875919061d1422a85a50cf214841ef8c730ab1021e0a480250ed2051c39e828502961c840a687130dc203d4245813d08ee11cc1b3836b06c61e2c2d08777097212d43e98269010a163c3648683044e088c11487490ebe1e5424f8b9a810b03d4240814702920aec2af856300df1d1426585ba804b03d40a68147014e1c94070871700de040401282a70486168c3ca83e3010e1f4c634866f0d861b142f885d50206034406780ff00220212081c0f5014e03840a3814d0e2e1c940378101004a0a9c121808718d21f4c33786c7161a1ebc362869905061e3c1408799003a00843c38c37092e128456485a0810f03d4053872501c201bc08080250b461e541f1814702920a1c3a282830f1e0a043cc814d0e2e0974240813d091a040c2d0836b020a1cac25d87b1009e10cc085869d0bce197433c808706520d1c033830d0f6613441af410b829a051c38b836b0dd6120415d8c87020f13140a0410586d601340cb861d0c32179c34b808b09c200740108497186e1e1a081c1470dd6120415d81da820305340a380f5014e038438b81490b8a17042d087bd096a12dc3d88065009e1f9a037c14d028e03d405380e10e2e12040a482bb039607240e7872b0f1e168425b806f099a31fa037c14d028e03d405380e10e2e073c2d0814903961cac25c87b1009e12dc3e9857f0aca2c5c3fe4025828e03d405380e10dd60974392813d02920b04243802508da11c41ee83df07c60f843db87b50f2a1ebc1d8882d0e8a1a0c367855f18ce14442ce4025828e03d405380e10dd61c940a4806f044608a411287990f2a1e4c6418745019a1f4c634857f18ce19bc36386bd0d96040422887b70a6a009411085a0820305340a380f5014e038438b813d0cf20dac2d285a10a420092066c48b0582121c591851318be1672037c14d028e03d405380e10e2e0974392848b027a0524246813f0d0618d415a861b0cb61a643648aab0be62c343d780cd09be0404037863d18d210cc081842f0f1603443da84b5003a0b6c2d0830b092e19aa037c0f5014e03840a387870f5e053438b825d091a0b1c235810509ba168425084eb020e1f4c2c785650996133403787b2820f05340a380f5014e038438b825d0e4a052425b84b50e561ec40268199163a17a4195410580ce051c07a80a701c2120424684c5069a0d843d94101827a029c12e8635019a1a0c364813f0d3217540a6814701ea038438b848102920aec083808708d60134027872b0f1612ec25c87d30b42163c643855f0aca13142dd40cd829a051c07a80a701c21c5c12e814906ce0dac3c585a109721cac0268bf2814f03d4162814d028e04f40a482bb02961c0c3d287270e32040406680a702161e542e183e3020a31643ef8745052211543c087dd0256125c14487d917fe1f143b881c900d6181410d875c851304f407a81470f4a053438c814b0e4e042c3ca85c307c6029c0808149020a1c0c62c87df0e8a0a443c087dd08aa03341b1806d020e072c3e184b70fa610d433c86c70b21041e09f863d0baa041c043410582961c9c085879507c6170c0538101029a1c640a387a50e0603d409e81490582121c08287dd18ea1e043f082910b3a081e2b68744820b051c3d2870301ea12040a482bb020a0a4414687450f8a076e26681418b762ad42de410582961c9c085879507c6170c05380cd0202053438c813d02921234163812b092e13ac0828683040e1b243e1804d0ff6019425a87d3086a1642082c14b0e4e042c3ca83e30b860334080814d0e32051c3d280f5027a05240e581c90f861f1408284b9099a1f4c3eb8745086a16441b38455175104ae2e1868f0a8e1f8435984b70d06072c3e1410b814e0334080814d0e32052c39380f509160b1409e828902161fa42ae84970cd61f742e5849d0f8200d401087f2821703d414480a7019a04040a6871902961c9c0a387a50e0604f40a48c590fbe1d142df810b0fba073c3c0868308e20f7c36487db0b2214443f0410b828e052407a870318b21f7c5e78744814f0334080814d0e32052c39381470f4a1c0c07a813d02920ac41118229044a1d743ca87c919061d1422a810b0a2614543e987db086a0f7c05385910bae1b1c026804f0cf21f0c3c5836b09721f72085c14b0e4e08a43ca82230eba1c0c2458bf6819b052c3938703091613e4066822304521d745fb8794819b0b0424384f902561f842ce814b0e4e1c0c24580cd0146))) (q (q (ReplayFast.packedGroup 6 0x13dc3e38143043a0f4c06140a98582121c2af859d0f5502160a3814d0e2a04f424b84a10109029e011836900d731dc23c4067804a051c0a4873308561b940a68715006a03d438f822907c6170c09e806700d6125c04180858b121e9a041c4810576138c0a0406b828e1b940a48733029a1c54245813d091a0b1c03587a709d631ac23c85d90bea31dc63c808280d7120409e82bb020e1a82033c1470dca03d4012871f006a120415d846f089611243cf87a300ce01f43d3806b028e0524399814d0e2a08a41f1848b091a1314643869d0d3e2c3463b808386121e6a03ec48d058e132c2754067828e11243d1846f0dca120415d849700ce13843d384e300d716f429b849480cf051c1fc81490e6610ac37282c1090e1a5c35f804f8cde1dbc2b6859c806b009407a848b058a05340a3813d0292052c01a80e30856039438a87230dca1ea4027806b0b4e15742e5879b092e019c3d38c6f07c21714564869d161a19e4111844d0b1a1d72035c04f004a03d401a80e3028e03943d486e50856052424682c709f231643ef80830e8a1dbc22687ab04d6164435e86cb00d60aa46378145093e1314275406b89f200d407a802501ca038c0a387a901061dbc135842b0b221b1434c86bd0d96052462c86e50fbe1d143d5844d009e053438a848b058a01ac15385a50a42156c24b849f00ce13843d3406b89f200d407a802501ca038c0a387a901061dbc135842b0b221b24363814918b21b943ef87450b7e013c09e868300d60a2c3ae406b828e1b940a58723029a1c542458b0d0f36128c5cd404f804a03d401a80e3028e03943d486e502961c8c0a6871502921e14010804f18b21f7c04187450f5630043fb404f81ea009401a80e50296051c0718723029a1c5401081cd0f521b9424582c5029215642ae806700d6022c026804f0e561e7425d84950ede14ac297852d09e61594061881680d7051c0a68715058a122c2ae8067092e052c3918021039a089c24385e30bce17c4325869d0cf613843d087a7093a1e6c1f082f715da0342033c36b06d21e9c24e879a806b009407a848b058a05340a4807d0152157403580670e3e1c4401a808506d60da43b5849d0ec102160a681490e221d1c01081cd010a022201ac14d02921c443a38021039a089c0a38733058a122c2ae8497027a0b040908127006a1dac2e28ac90cd61a7434f85f30c2e032c0ba80a3029e07cc1068754806b05340a5849d006a1fba042c14d02921c443a38021039a089c0a38733089e0b14245855d092e04f4243814b0bc6179c2ec85f10c961a74270876b093a00d43b087e507c20bdc23c80d105a2109405183c30ecd019e162848b004a02a42ae849701ea05340a381490582052c073870f0e3a1ca411381cd0042021439f849d09c600d439a87f10fe60f841b480a70c2a05d40b9814f00ce02242f185f101a2028c0fa820d0e5d019e0a38149058e0aec03381b7038e1cb2053c149029a051c387836902961c741f08481091a179c318808905ea019c1a583610e7102160a3814b029203d401280e70e3a05343878021039a089c1b58ac90d3a1a7c2f386170112004c0b9406b81ea009403e82c5091602a42ae849700d6169c042814d028e052438f87110e661dac3b081cf06d62b24011869d0bce01a40444085858a122c01280a90aba125c07a814d028e05240a580e70e1e1c7439f8735039e0dac56483e100461a742f386310112005417a407d828e052463680e70e8101ae012848b058a0524035876d0152172a035c02501ea122c16281470292039c3a0862d0b95009607a848b058a05340a480250dc21da4389806b039a073c3a485a100fa1e542e5849f0ee2156a03ec02500d603d40a48769029a1c4c0e785a100fa07343a482af028e1cf40a5872105760f8c04280cf017a18fc3af4085804a01ac33487d30292053438981cb0e9a03d43b481cf0b4212e43ba843106ce0ab415981470e7a04f42f785f10d7e19c42c78453010a1dda043c12102522c04067407d8292053438981cd0e92052c39082c5058e007401187730942061a036c3e3045218da035c149029a009438981470e7a01a40358087029200943b480f5028e1cf4142814b0e42053438986e1027a0b04243806d0abe09042ce87df0e8a16fc22a81f70f2a08a4319813f0c061754096800b011101b60a4802502961c840a68713003e01ac0438149004a1da40a3873d050a0534389848b058a04f404485e700fa029c3ca855900da2c8c62c87590fd6096415a40a7829205340128713010e051c39e814b0e420b1415d83d9017a08743af407d829205340128713010e02242ef86cb0bce1da40a3873d050a052c39080f50a4201f43ca83d9017a02fc092875f0ef6169429c874480fb01ac0a480250ed2051c39e82850dc204f4036807d056a09643ac80e1019901f60a480250dc203d40a385bf040e1faa036c14b0292009439086e1044608943af875919060332035c087029200943b480f5028e1cf4142814d0e26029c235807d00d61d1403681010112177c07b86cb177104060a581490e42053400f871281ef029c03e8149004a1da43e9825f0b82051c39e828502961c8424582c5027a17842f386bf056a162c11484f90ab21e52036c06b0afe051c0a480f5014e01f4012873d0242205a035c149028e009439e814d0e26) (ReplayFast.packedGroup 6 0x31fc0a4814d028e1c3c26284cb190e1cfa01ac147029203d40118745004a007c07380e50db215b41608487006901360a3814901ca039c36c82c1090e157c63880358fbe1672010c147029203d40118745006a009400f80e50296039c38e83e3029a1c3c2e18481027a0aec02682a505061cb403380210e86163c363867906d60d8c39f8739099a2e742dd4021806a170c07a8025003e039407381470296052438e83e3009a0a94011874500ce01ac30f82a9029a1c3c36c8481027a0aec01086730d32013c39b805100d21caa028c051032d013e0108147029212d425d804f0e7d019e0a381490db20b042438429084a1d0c39d856d0a161672027c4dd098a1eea026c147029203d40118745006a009400f80e50296039c38e83e3029a1c3c36c85c309020aec026869f009e1cac12d81cb00d611cc21484270e861cdc25a873f00ce1372035c6c9028e04f40a484790b1e00843a1404f829205340a3870f027a013c23c836706d61cdc25c873e809f051c0a4806a809b00d407a8025003e03940a3814b0292039c38e8229029a1c3c2e1813d009e1cac026806b8852109c3a184bb0e6d013607a8149028e009400f80e7027a00d42e180e5029a1c3c0a5871d0452013c39580230e8a0f8c36c8481057601343a18069896e1cfc3508067898a15b42dd404f84b6072c341404d806a03d4012801f01ca051c0a5814901ce1c7411483e3029a1c3c2e1813d04be163c34186c7039e072c33c873f0e560d9c25c8736804700d407a8025003e03940a3814b0292039c38e822907c6053438785c3027a159c226828700461d0c214825f0b1e1b1c36486790d060d9c1b581cb0e6e1cfc25c872a8047007c1438025006a03d4072814702960524073871d0452053438785c3091604f42468023084e109439b873b096a12ec39f872b04b619ac24b84990e6a0b6c182402381ea009400f80e501ce0084143844d0ace00d40a3814b02921c741f185c3058a04f415d86390d9616942908523043a1cc2010c149029a051c387836706d61cdc25a873e803f00940a3814901ea008462c802301c61b943ef8745089a053438a842b006a1c7c1f185c3027a007c1ce840107fa2b84415401f804a03d401180e3028e05240108c590dca1f7c3a2844d029a1c5421580350e3e08a41f185c30f3a007c02784b90e56099c0268aff014a1e4434584950a1e1e82027c147029a1c5409e87a718de0dac035401f828e053400f8714804703d4012871f029a0524388801f028e052407a802118b21b6c3ef8745004a1ccc227814d0e2213e401a871f04520f8c2e1813d0046013c3b58067055a072c3a584b9096e1d8c34d876e80cf052409e871f029a1c440a38733089e013c3b5829101060d9c03386590ec5013e0e7836b0105008e0a381490e6603d40108c590db61f7c3a28291004a0534388871f006a170c09e8429084e1094053876f0ec61d9c3b584bb0a2e073c3a5875504c202ec0364021804a03d402780e30e3e01f407a80250046013c0718149084e1d8c2128767029a1c44010876b006a1c7c034806e80fb05240a6801f0e2101be0a681490e220dac0e7822907c6122c24380890bc6179c2f8869d01a22b24051849907860b6c3b04023829a052401280f5009e038c38880210ed60dac0e7844f006a1c7c11483e30b8604f423c85d9003e021c0444021829a052401280f5009e038c388844f006a1c7c11483e30b8612040a3813d0576029c010874700de11e433986790bb217d432d86c700461d2c0e580850ec612d403e876f04d2157c2b0863d0e8a0a342dd84cd0ea1008e053814d02921c4438f822907c60b1416082c7096e1dbc132875502b2083405180d1003a008c0c484a10ec102160a681490e22122c24681cb00a2022c195801d00460b443b084a1061501f60538149097212d4134858f0edd01be01280f5009e038c0a480210e8e053438880350e3e08a42e1814706ce0d8c1b487630eca1d8425c84a10e9601f40e58745052202a4033402181ea009407180a7029a0524388844f006a1c7c11483e30b8612040a3813d057602141b383630ec61d9425a876f0042157c2b0806e8043038c0a4814d0e2204f438f844f014e02141b38763096a1dbc25c826900420734033858f02461b0c2f880ce814f052421484270ede12d43b1408580420734041c08708f217640444067829a0524388813d08e60d9c3b184b9096a09a43b786830d92163a027c03501ea009438f822907c6122c0a681470292121c38a87330856019c3c28021009e1d1405f80a906ce0dac3ce87a7097212d4395857f04ce01343fe868b15fe0cfc57587a0809f051c0338785029a1c5401a802501ea120415d804f06ce0dac635879d0f4e16f42dd84b518f9013e38f8147029a1c5401081cd02921ccc21586e504520f8c2e1813d0582121c63b86c908f20fe40274067828e1b940a6871501ea052424682c700ce31bc0e581c90e561e3425c879d06ce02fc04184cd09d5019e012814702921ccc215814d0e2a00d407a871f04520f8c2e1813d00ce1d1422680a70f36021405480bf06ce0dac1b1879d0f4e1e7c25c84b517fe1cac3b7878d04ce163c1478b8c817f03d4012814702921d14054844d0e6610ac01a871f07c6170c2458481058a04f416084870576052c33c86c70cde1dbc2ce8c5f0b06)) (q (ReplayFast.packedGroup 6 0x37c16081ad003e233c008894a835b06b40088984803f1aac1a984e3000a1254000801f009a12940b282ed15e206540c8818f097e0a542cd8256803f14242a884bf0592007c0d382bb04ad041e18c8107083d0ca64c08227065114861c085208a470e04619865f14d2181c290c0df009e305422c8357083e10ec25e84e311da00444c0450185da0c9424a84e30952129426084bd02ca150c0ca85850a12054c28089ce8a2f1dc426f42c1800211440d182c08a2b2004228890a8a27202422889448a23204c22889528a1f206c22889b28a1b209c22889ca89bf20a426f42e78cfe1adc53482e689c3005c50144df88a2274226ec4b1095a28da268c3ff1491133e3038c14896f006c4c344b594b212b452e44a780362622251c9fd095a280a24fc9670032280224ec9e7095a278224cc5930979108e1e5842281c312b4070448d832a06a40a9889902da22ba245c3970cce191c344830f98a20c3c16c4481895a1a1223cc1a7049206420efc6631891025e0ef809688ef138c254447589621a22218c593086111ce1cd850482c715cc261410180020404543823f0322064c0ca81b502a6183c0b141018c4618843088a7f0202058a238c61302c511be30384c281270f2c1ca8093168110c628f851b024a10c2236c21707962bea211c4ad084511ae0028ace87b3164c1ec8c5888cf164c28f444d902a114207ec0fd089a114222ac81108a10b162b884c281fb0b44002800108a2068c1628495090e12340af80fd0686143426142c185760b0412b8190884313b4210445383522cc2162c45103460b041628788803f0c8400f8335059103160f480c501d502a61ca80a888a300040d18c28889f0e5454c82a888130cd4204804e889b026c403444b87fa283a219c005156910c61f783ba820304040a9442f802e265a1b5c397070e0dac16c4145953e18ac0ab814503cd10b61098217142d10862a484210a3611041dd414b829609a2215c8e1002225a2214c9430136241a212c54316590f0e1ff83c286d70fdc1b54423950a1ab429444218a9214721fcc01311910f8e2a4853a87bf100418a43dd8a3a146c2ca83ba87b315ec14c85bc87af2364008895e858f037c16343d38b0a07ac28f43c3848a15aa1e0c97f013a23f21dfc01311c50ec60f889ce873b004c47743719282026c482436d91ee026c499436b864a013a1b4c93f013e262a09ec0a3070204f219dc98b013a240a0e5c33b03950d9e1cd80ac818312bc34440ab8bd62a4c05580c107090d8e20c832086bf07bc103434d802e27621a5c01713ed0d1e2a283cb0d510cae55c838686530044476430b802e27fa052c2d9014a0e1a184c469026d089e0008357044d0bde10b852885eb23ec04d893685cb25bc04f893685c3253c04f893285b709440c942918522257a163c0a301410a061408688855b23e404d8934826b04d455980690b050a3e156809d051d0ad617282d48567240404d893c85630ff42488a6d15260ba435142af83862eb2156c8f501be027c14742ab87fa1ad4154c39517950a9e00c895c854b006c5a24291813a23e2147c8ff013624ea146c467026d0a2e00d8956822f045c138827b03210a260168add00650a1e0f68886850b0064444413d81be0282065c397025a04f432380cb18a10a0e00c896485032a7c134427788322aba134c1ed02a9099e0f6820683b700540ed412d953e04b2132c29904ad0986314860b17f9097e10981e884bb006c4ac4227844e2aba12cc24518b9090e046802c8483023402e422980362592103ca9f0c56081a113c06d038603bc03f4223801e006c00c883c8443005c46a420d818a2a32103c00117c908161cb81ed0c890146028803083ef002c43941f3835219920edc0191189073e1f283ba839b11ec24183d083970d0416441c9821a02ca0a6c485087e2f8a0a4c20504ee02ca07ec149029a0172074c0fd01d1066613b827503320afc13b8275012e01720d9c23f0366055a0dbc459083d03961fe80e4836706545df409395160e12030c33b0126018208ac115034a01720d6c8ef072a23aa0ccc06306f201720cbc2710235062610b8ba282eb2abc62d8bfa82e716a42bd413588ba04d20acc1d5012d05060a088bf03da2392061c03b0185052e5e48608828f06cc0d6820a828b06540a1c23f177d05060f781f5117904fe1fe8314827b197c3338a7f025b18ac5fe412b802e22e2094c01b11e5049e1dc83f10161032e1fb80ca824b10dc21f83208247034c019410b801a20da083c45b09a5041622b83d68207003c41a4101832a30aa07bc41317f22d4c55740f5919a005c46040e78782120c1df40e5969e0c52071c09d15dd03861fd8a9081b70bbc32040d187f612c454840cf847e29f2066ca7f0c4e2f92065c6070641030e0d28c0e817f09141ff8a8c815307bc05440bb8032230a054c24507fe2a52053c017118d02961fb83250641022e0ce81bb031d022616582e0806b0db401a40878666313a042c4351885020e1db8ac680fb00545b4406f886a19ba036c04118c101ae232837080d30a8c61a4067808a2f4a028c23901b5013e0248320809b138c253403586de0b7a012c42308f61082011c43b0b39008613985710b39007e240814702920aec07a8025003e039407380230e8a0134010846b08de112c39c80350e86097c2c786c50d32) (q (ReplayFast.packedGroup 6 0xd8e023836284ef011c13b441f808a11e21a5c10d01e108865d78664841b0b3458a40c78032031a0f4c1bb0415031e00880c681d7164c2bd40c786da0d2c11080c7047e0ff41b6806d002e0ca458b8a6f064e2272063c3fd018e03ac2fb86250cc207a406486a2818f031c10643c389de32121b8c1a315490db602482cd06bf007c0034145872a05121a6c03b183d0b4e0208190858307945608629032a18342374145809207bc0a280a58cce191c0524259859a2ad20efc1210dd506b62768c8481570b34583409389da311200fc0930616007c04981df04b202ac245862b153e006c0008bfd0a2503f61e382c08157006c4ae401f835a09640ef80ab0126007c0028429078e2b3c1b88395070a199c07e835f06d90b06257834509221adc32482eb05a629da12cc09304b20b0217ac59309850966055809304b2077c4be81ad130e256c0f68b7d0c56122a0efc0930156077c4b582f5072e007c000843312e20f1c358832506c624da156c0151185077e0ef82ad0146007c049800107020d342198967078e2c0c192836301410d3600d81df83be053c1a6431989c612920efc319055a024c0ef89448633006c156809303be252a156c0ab01260ab404980ab00360962145c593045306a426140ab845202ac049828a8453024c055896a820f164c25f40ab8156041c0a780930631041e11483c3083e024c00f846b12ca041c4a2441f812625721e9c2ef078e30ba114c01f000a2b3c00f80ab07a6006c1e382290126000428883950d620c9419089450346058c0c843d3812608a400f8005156a11344aa42658b0a0992114c01f000a2b3c1e18229012625921e1c01b015702ac1a6c093058109960ca84c28157024c00f800504ca25f4055810783de041c1544265803e024c002822901572b3c4c2409380320d341328093000202ac130432b939a12bc4e4432993fa12bc4fb40ab872e07b405541a789de10c2049c1a70032024c1a640a995fa149a049c0170a1e005c00f8005156a0ca40548017012627fa194c005159e007a054c39513fd024e04981ef040e199c05482a9148d06b6219801f803e06b41948968848f18bc1234329803e129c0d6c01909c2007e0d6801f06170a2c4b54267872e034200fc30b04ce06b400f839701a211544a64267803e07b41338397040e199c3238af88617099c18581ad0633006c289430b83be007a133c1ad003e099c4be81df0581099e1fd8c510582099c33342c19296203422841df872e07b40ef41ad8032005c4ec801903590aae10b8422835b007c00b81ad04cb005c28741ad83da0e5c1038667015231441fd89f6803f06b400f826500360ab2132c019035b007c0d6825884bf005c12cc939013623f2114c39503de077e10380a8835b007c0d3c01716d504f61e383848153191c33380010149007e0548019003e25a400d80a8820f081c33340bf802e2622054c01f1312138400fc0bf01520a2c00f40bf8032007a054c13d003e02a400c824507fe02fc25884ad12ba258c00a8227118502fe29280bf12cd02a600f80df01520064083813d8036007a083c2c1128902a600f80a9003208a205fc4ed017e2a42080c4ed0a921462062c01712d502fe1c98a85009f189c35d81e707a615a200fc0df000a0b0400f89c3048a252c02784df0ee2273c1ca8c330cce18ac0f482130a1d007e05f801f092e001400080c512d60404519877114620e54619865f14fe29a400882d911c6070c113818f14520c9c246410192d60f2c5c9866300222a1447184b1044e28a2062c01f07fe0914054800501721dc40628017036e2802062c98712b605b408040bf81be0b041ff8005018a270c4e684ad07862a8426f8771017d03160628395015230cc0ef8a2e817f091452b8985095a2ce44ff401f81be0b041ff8005000202fc00f89cb138604f412288cf129604841958259072a2ca428b89ce803f02fc06f82c1003e0e5405481071459007e1ff8005003e28b452982450ee226040db8a54803f02fc06f82c10002041c09e801f11c600444b5401f8002037c05f813d003e09141ff8005070206b43b881a7130e25f42588a8912b504f60e1806d17ea09946444107800a30cc32f8a7f14d219d416c850105ad02fe09e80df0582007c00281071392270c28a89cd09620f0c26f8771139e0aac1928327017e224a083c13d01be007c1ff80c5072a02a44918a2909ba29ac1928327115a02fe0008b17175a06a414a8c1904ad013e5948217017d007e00f8107009e0e5406241a7834e06de10b8c4a834f004447840c587fe001405c8771018a28bc519848112d503161ff8245018a261c2b58982818b09141ff8017140215ac4fe40b986162612027cc330cbe29a405c8607009d02e606f80c5070202e40db40c59866197c53484ce8173037c160800108f612142438335024a10ec21e8c1509860d840ca81a7018a30cc32f8a6905ae0bb453f815302ca055c0f586670c5604f41ff800500020c642558329017208f462a8193047e097c3b88a91096a12b44c18b85145d097e51889ff04be2612194cc330cce18ac4918913048a05840f440c59866199c31586610bee0ffc4e18245018a252a18cc0a905770d344b5410787fe0014516850d14a20914054856b14a61dc452a401f81be0e0429183950a420c9419a832f0652138c08386ab06ae) (ReplayFast.packedGroup 6 0xddc277851908ce08dc0758c5904da0a6404c84e717bd0bce17a8593097e0ddc277851908ce08dc179847d071a15042ad42f3959e164c25f84ef0a32119c11b84e905e6000c22d857d0ad2063a179c0eb18b216cc28842059196234446180c711a507de10283c9079607da102c3810baa0bcc1e38b29108626044b5897502e20812179c84912aa2644179897a871b11f42d542f1878a13bc235838d05ea164c25f8377064a1464233823703d6116c105855107ea0fcc2a5818500662b1c1788b73079a21e44ea8a5f05e62902178c94f12be25fc4bb82f1108d17d621c8459157517ce00d897e8be327e42f7c01712fd17a60b7886b02da215a2f3c41306391796199851507da0b8a2e8c33317de021c2f24507821207c40f7887e84cb141c13285d08bcb0b8c16f836f075917465928ad683e7230c00a895a80f70b3c4af82cb12b2256c166895d00f603444b481f3126a0b9c4ad82cd12ba12bc4b18ba103860ab20f9c07b059e257c165895912b60b344ae83fd153a003c00a8325064e20f446181f3111101ee167895f059625644ad82cd12ba000c1c983970ba223e403d8935056212c4257896912c6304423381fb0bc707a40c98bdd0b37094404c407b859e257c1658959072e23e42e88393059a2574001807b096212bc4b489631822119c0fd859a80f70b2c4ac895b059a2574248867f0d12183453f862b00f6222415ac327056a29da03dc2cf12be0b2c4ac839711f217441c98003178607ac100895717ca251202dc1c30082063c02d807a8bc300dc046828c897305fc17f84b88bbf043456245d9859e13d424a45d7859e011400345d591fa241c1e388fe8b5716ac2d7855b058613aa0c2c1e1030905be42789c702de26c22e9c9b113720bbc4d945d196f2257a143c90d126207bc4924109912e0a1c4584085810a04222e6c3e707d20c622e5c5ed0d4d155e196820a8903120462985568a2f0bbc28b446789de119a075c4ef01d517161d2838e8757149402183ab06a22fba2e1c10d016114165da85048a0f0e640fa85068b830d4418f45a589ee10ea29ac4b10a690dce1b985a487a70e541e945bf90a212bc429429385260a7407841fd83fa026208dc06509862b4408d408f806e023a2ddc17902b516e62448abe8a53074c16182b90a51169e07d80f304e230922d2c07302b100d601e8b9f08b20cdc28a803505c60fb42e4820a8693151433b4313869212bc19383128b4701142d0c1a30a2614060c8818f02be308c0e985688937151428185010935166e0f48ba08b2b123c19985208b23012407b458f806600b41be83048293052405a458d81e6302407c42f185e205ac57b458b84aa01b2179c2f302e22bda26acb9901650c26151830884d716a426a41838472060a084c43504d604222c4c257052a063a2c3c3a305c5160e00b88fc89ff0f9c105427384e602621cdc1f507361bd2093c2cf000a0b2c09380b689530b3c166845b0835129625484a503a613f611d809889f713ec37a84fd0e1113ee27f84fb0df115ce12b8295175915b627883a90b9912860f084a11839117617e8ac68273117409c40dd847a0fd406e456b887e0dd4105405b86f2016a2acc3f5047a1562268c29909a115a613682950131123e5f78c63091e14522b3c2771742106412a8b9c8acb0dbc105456390aa218c0f7884c8abb256c4b383c712bd12de00b84b68a930cfc17144b7896e259a2a3cb5f1379150e0fa888284df09bc07c40858f06021221dc09d074e10ea223c31906ba2f9a13fc4510419046e223827f02350be617c82de8a730b3c5eb4537857a08cc246453587f629b221dc43b0719144613680988877144421d41e98a2207a21d6c511075905d628881748897144422544558a2211520e5c511039511462888450869b14441a640f78a2203da0a3c511028d0eae28883aa84f3144413c452f8a2230c2296c51118a914ae2888acc8a53144460340898a2202220e8c51103a1149e2888b26891f144424742c98a222b52105c51105910266288820a80b7016c04c44b982b60b7c25c84a8835706ac0f0815a8a4b010c0434523868a1742010c021097d14860218c2c8a27068c0ad45118a22144a28bc397185d0c5e2578316829707b40a5451586660b7a289c81b00322022288c01b002e2032286cad70736174a0b9c4f302e50eb61d683b3059114261938a6a8a0319f434644e185c60c12268c56f0b71100620089a909a2290a200c4e1149e10044d544e187fa0fec4d644df859a2ba2201c63b0cda100a242c29304310dfe3738006823b09ec02b837f090a04721bfc05715cd02561bf809482ef05dc0ad44dd849e064a267c399180a02b225ac59318b215f422d84a7886e1072246c0b1016a110c08e444b886e116c16441e9838207a21ffc3ff143226842008a0487ff112c1ff83fb133d112e22589a682eb04940ba448b8092063a243c48713d627c41cc8910890f121c5bd8916890f0e6c1cb8a14851b01dc146807a83c7111c2ce409583c602521c7c4f1071d12061f9855688f3138c1f2c4c1097a09f4220859c82eb0f940ba446f88fe12241e84455886e0f9422b82c8887710ec5634315864e0c52118c22b0462146a226c4610a620f3a21ec6a3156204fa21dc2e3159a0e3a218c4e309a50576100815c88470b345eb411580760452045c03b0115))))) (q (q (q (ReplayFast.packedGroup 6 0x13cc1ae84948a53125423b8319000614a411d8c11013207a42d88c8887c70e4c1f1453189de0ec2293c47703b20c62267c1f5099d148600d8b4a89bf007c4a444bb8136137a20cc01b014d0a8620c836304aa2e8403384bb0ace0a842bf4357872e07b4572405b86ae016c2904383982202642968bdc82c7006c0b18b4a816f0e4c1c180b68a2302742c843a3872617720b1c01b02c50e7613a818e82c70e8c1ce836d0a4d00f601e8337162e06a40b1439d859a2b3c024839d091e1442293c01707020eac4ba439d877e05141ce43ab808617441d54519803e2dc2048c0910a5a0b6a288c01311cd0e8e21185ee814f004c053431d87460c72283c0410386063a23ac39308e9096e1db80308333096c0cc4501867e1992174c3fb096212445368a9305d22e9a27fc12d0d1113f61a2853488d32a7c060402f88d200ba275c4f3168512960f7839515290d760018c110b52138c2188c89038607040dd85b9094a0d74569422184422cfa23aca7305c511ae23a846a89d30e3459e80d0894312842ee44d385962b3a25ac47716b60c62250c39301a1126e25883c71749125e1938af2890b0c9c5378b8b15e511d600d8017127111ae4ce8019126905ee0bd8030858b138c2ba8571154632220fcc1a9058a2c5a0bdc393177901460fc817a805f0144017446987e20fb401741e384e215bc0f1438b8716073a054c8a3113e02a44544467864a130222fc85906f7005441a4069981601a429d437988ae13fa1b7c01511bd0d561a28baa86a703ac2328342869f06c440541c7857e071a18ec31d069e0d4a1a8c37b0a290d2612281e680472a3c631802309810b261b782c886430d441aa402384fa008a0cbc3a3066a082c190834900020e420acc37902b103a62228196816f03a405b42df88be0e8c2f3856505bd117e1988556874f05b40a5434988ae117c18e42fb808617020b2c33905f60b7a054c497114e02a41a488a1074e12bc45281a308a2168c2898461111a05940f583fd18420e4c1cc82e3158e220419e82ed09aa126c015858516de139c25f43a781520d244508899114e0d1c44440a9874e22ac44788a71132222405484638a7222821d3c899114e11d4315888f168222221a4c8a7113214e445584b10a2605941a482ed158e0e4c1d3850503e22202230c1a302bd0e961d2803088b713dc5a1440d867a161a1eec04102e3005443d416f80d20a7a0b5c5e902de05ac0b889ec866b10341ee432f866a0cbc105416b82d605ba223c5bb01310d761ae81e90a9a0604026435d991216d42db835d088e026411d84768757010c19985e518c60b8c2e483ab07790a364c2839512fd07660ec84fc83a327144cc89d3018e25320dcc1b9037e07442b482d281230264296804101220a3222acbdd01311136023809f01ed112e1ca82e684e70a54139441d834a00ec0c8441187ce0f421a5c03906950d561aa820a80e701cc5e6435386a6082a202c017107d0fe600b83f887970fac5ea40a98a8a0f2c10b80a91681052e10a814a87e7289c4eb42f184260bc21f4c01713610f8e19280e487bb101410543d987da112a1e4c0370326030c29643c583f62caa1d8c4b500610e3625887ac86fb026c2e1437789da0f8a1bac3ed0ad50d6e27783dc868713bc1ec43078a7e118429e409797d60cfc0d88bbb09421302014c37d0052025a179c451000d0bc610b89f2854711bc22a429f8a8214f40e6846f08c60fa4105427583aa2fa40e340ef8b2603ba095c12b1175091e22f846109a5087610a821712c507de00d892a830b06145188b1b138507761d780308213141c08485431121075e2ae81d714020f2450b41d787960f344fc41cb931a08544b74199848e18ca0c2c18503da07bc49641858762242a080c411041503be15082950af900c60188ace80d7160422d857c8063119c01884ef0b26146411b800300d503b62418489068502160ee84ea80ff10e420e847f068501ae13a819f013209442be806b032501e61658375060d01ae15081d0806300c42c984ef00d615f407780ea80d700c456780030b2612fc277851908ce08dc035830900d201e429381d716d901e6018830901be13bc2c9851905ea12fc1bb8acf059e01e416582cd09f2157c2c08b0501da0d0c025807f0e16021436f407f88ce00c415184ef0b26146411b806905ea12fc1bb8acf059a0b2c582834306121604076808f013207fc562800508d2082c1fa80b3011a152c2a8832503d607dc178403189de164c28c8467046e00c4242857d053e14cc10e407987d201e422680ea80f310e422b820a8063119c27785930a3208dc17a84bf159e01e4080803080f30b3c16683770b2613bc0c281990afa01e422c85f506b6139c2934079800601fc03c81d50ad106661bb82cd059610e41a182cf000a000c035845b0aee01e420e805901e1061600180eb18b201ac136829900fe01e40ea809882030b3c1ea83e918ca14c4075403185ea164c25f837709de146417980310202138c2a883d90872082a018cacf0b2613bc28c8467046e061427785930a320bd425f8377159e0b2c0e5815b006206620c2c0030b2612fc280818483970fcc1824031806200cc04a83f50395066656782cf0596000c16682f50b2612fc1bb84ef0a32119c11b8af5071a10e41a1841d0332177c101438d959e000c17a8593097e) (ReplayFast.packedGroup 6 0xe8e00083ab091d0e6e1998b54871707a422a438780362722197c521168d0c7e0218321065e0c7a1c1c04501e3026c556405580aa03c21bac1ed122d0d5e00f89d686970e640f885048203040446b4331965e079a0e5c42d0396257a196c32715390c3e11c8288860313fc48842f3802e003442542e180820bca066c67f019a2a1210bc2171746109435442df93ea12b44f7428d813a2ab2143c28703da0a32163c3271669071e024848b177e0a540e38588820300444ae40f581ea004c08042b383da0d22154c4f119090a8e0f68914851b07c44de4287921207bc48e427b83fa057a132c39f05bd065e1cf819684bf0ccc1f240238666008a11cc2390a6d084e26f82e08393026c0e44211865a0b8a107cc1d0a29079621b838a837f0ccc26141b98662161a0b4c09b0695054e25883de80d7053c035414b87320992093c23f0a96063a091c4b1095e2882080c0111289030e00b801b00d6252a060c09d000d024604f85d680d7006c093806b059e0244589841880d7005c03585f28123005c035809100360f02048c0c5074e005c035809108d6027c219898c8123150c163406b802e006c0808567012200040358419018611ac04d8255174201b40da812302da030427f814b086612bc4ca40c1920610cc06084710851048e00082b30246263a061c41900d602442b381011302030c0b680050002260c0e1806d156a063c11f8987032a2a1c540815281870ff400f84af018625d20b0c3fd018711d454840918832123400d8b71003603142b38169002e00340b6841900d6058c0b088430372222c5d980c30082001c23580910552034c4c28bd5078a0a2c61c83748373012c0df825500ce01b40ca81b9130506fe0208c11070211ac04882a901a6109c4c241b988d2054a0b0c0c50ace10640208583072e0584130860d15260c3a0b4c01b024f005c0358980821f00fc556406b803614cc00d80c500d600142b380010832058c0878127037211ac033819502d106e60f68ab507fa06e40df81c300da2b3c0c7823f032a2a5400683a30ab506fe1fe8a59001a2df44378629089217720dcc3fd01be12bc1e48bdb001a0ec4438412780d6097c08785670832049c00b898300da059e1628b42824f12bc1e48b96824712bc27f410f8a3201aa080c01b12d5024e2ac804c80d7006c20c828d007e2ab4087806b08320a340b381010126095403685d7024600342a841238126043c0358419051a059c0808067032a09540368bb3001a21c40f781230ade21b2091c1ef072a2b940aa8327095e20ca087c419051a059c0808163070d01ae20c828d00d6059a080cba1037e095401f81010705024e00d8419051a059c0498b7f00ce2e8412a803f000e124c080852d037209f413d85810816049a080c03f0302034c091802d06060c0403880f115b6043c08041238302048a049c28d08320f64107406b974206fc12a806d007e164c1c1806b03f6024a0b3c01b051a019c0ca80c5050e059c165838502d32c8410982150421059e14380c5051a10642eb82a302d22e0403381950832095403684a50036037c2af816706ae003419381e482d3175c06f816302d10a8e2eb84ef174206fc12a806d007e164c0188c59070601ac11882a30aa614fa143c0c5051a019c0ca841904aa01b42eb803f02c62ab41ec820901ce10142b5828700360f6c526839b0a1a0c9c2ae4287925e0a1c2b7c46902ad15ae2eb8419007e2ab4073820900ce065412a806d01be157c252801b0ad6059e40f882102ce28f22b5c1ed072e05841ab86f5095e0c9c53288b4894b006c0c284a5125510162eb803f155a037c0b4c55f003605a21ecc4ef04aa164c0188c59080a15f418083d882d328e45218929104a208c0b44405974206fc12a806d007e0e0c03581811881084655a898682cf12bc0b3420f801a10120ccc3931789059e0f6867f150a2e8c53f86270422083c134815703ce059c0cc4569887e0eea2b3c1630acb006c29a4355895e0d522aeca6511650a3600d828c8aa321d42a888768ab721a453c88708aa312bc2a84557801a20c22a8c1ef02a9152e0ca8a78851b0a34299c5390bdd0a361468419091b0b2c589428d80360a32224c39317a10a3622480c502c611ac20c828d0082070c036818f047e0654246853314f228fa299c01705522612246c16308d6123420c428d891a0a3451f81ef147a12962578154851b0aa406383fd0702295c257828d15210aa61fe81ef0552129432f823f14fe30fc169448d87fa0ec6277838100620ec42468393047e2a5a224c01b0891123627780410b260ec428d82510aa60e0a224c163147203140b1846b018e25f2213c04109de30441d8848d04a207ec1c143e380362dc21e4c5dd07c62b0a1c3c00d0a650e16006883a818b006c06243658186166c1e4428187ee29c20f2cbb3106105563448155174505860f6828102c22e8a0aaca9f02c205520b4c1ed072e0d94305862904d2055c0b4816703c90d963068a9305b20b5c1c28365070d07960f281e704220662201cbc316ca1aba1edc5d714750d96224842707b60d94201452b8d26131a1bbc59306ee03ac40e852b097903be01885930b8e12f2035c59309de09545d0806b0afa16f427780ee8a8700145eb453d867e07e45a14317868a0c5a29ac01712f90b6e0f482db013114ce00b884486bb)) (q (ReplayFast.packedGroup 6 0x244c4ad8b4113fe0ec41db89f903ae0aac10b84ef1405020e0c48b77054e12443248019010625940f7818681070ec404181d705da0baa0c4c01911f207b40c3c0cd00820ab20b8c91703da03340208226820b0a1c06640fd80e6041407e891b03da08745d140fd81fa244c0abc1ed0312256a07ec0fd02e2061c48881ed0d122a7c0ab81950c56079c11f82d303b5061e00c8355030e00ec06681ed122e0a441678aee830f22040f683dd019905c648a81ed03122572082c073020a05c44fe8a09142627bc0c380e31149061e248860d056905c60b889f713d227e404e818701c622720c3c4910caa0c4c19388d5030e01044ff81ef019905c60518019052205c44f582cf1626076a0b8c0a30922006414886810d2219540b881a9175a06d40d98345098e136c2338b088367038c502417183660d5445082cf162605c20d9ca05059e2c4c00a88d6828b25741aa8888820b041406a40fd803203f2082c07302090496193838d15e60e4c081410587021a2431581d70d6e0e4c07e82ab16820064081c9ff0062280a07ec95d12b603f44ac40f7802a2342039c073038d03565bb89fc80fb00644b34073809201cc03e85d1020603340a781ed050e0aa448b407d80e6012403e823700fa01cc024824100fa01cc024830100e61a2454f814500fa040c0d980730d122a7c0a28a850d5a053c081804901aa041407b8413040e1aac1a98286820b285448b81ed0395035606a83db0209035650c82f712bd01f6060810300e601f44fe8a13001e1a244308a9f028a035450f407d82060304039807d142e2804007868910ca2a7c0a280d5144501f63448a9f028a049403e81bf0a22089a03ec9f913fe035403e41bf950a1ab403e822701aa041651282f712c9035604e856d1632011c06a8104824b06cc09281bf0a2228520d9c9f902f70f6c4ff414583de06cc53e4125950a1ab40518049059a049417b8291000d040e1108073020601240a2817a848313fc48f4145809213fc00a88ba820708840398145020505ee27f8912828b0e041d54103809208dc081804909fe247c489817b028908de27f891a8207012427f8921123e0aac47c407d80fa040c46a407380e6071e54d89d880e701cc060cbad066e2e7c6068275011a0dca039c1c7084601cc06081c7046e012415081171142245c4d080ff0756053c48b81ed13d6072c10480e7090e1d5a0e5c0310b260e4c0e582c0846f08442118227802a2362108c8d5040700444ad41c78946071c2568b76838f128c0d3c01912d10306060851116c5030602482cd024a12b40608a12824b030450c4087802a236a039c08700e600f401a822680e700f40d48bad066e2e7c5e38073038d021e1108381009204940438bef0746318c0d38407040602ac1b0414b9226052c4ff4203866612241a8821109320ef20d3c049024a318c1fb8381044202b41308a9303ae0e22092c14f04420e0402482270542304405284ef0062164c0d38393024a0eec0f5820308fa0adc1a185bd07ee31342be422785be032c0564221809217441b6874e825b27a400a88d2815b246c2568920814b053c0248287090e0514130812d0bd6029444d80ad1335051648e81451221083e3448a9f15e6190419282ed044107fe0be8b4a83fb138c2e68247079d0796138803683c305f429041d3803622d2075c0eb053231620afc1a30a26168c0af8b6f03c207fc15c81d3020e095c0c6418795e609945374075882a2f0403a832282ef0b34113411b977606c419f811b17d5025e0d88501012d00de01b82408257004c0954175813214bc0bb4097812e061a0b9c59302e600c2023c04702e9071611b804c82e717640b985a9086e07941e683ba81db03b42b441bd802e2624258897c81ab035404e8483041d06ae2ec898682fb10640bcc0410b41056e0be81ab0b6214bc0ad815f02f207f20d5cc8902fa07140de852f04f502fe05f82e10185061e19f81b11776308c26081ab030d025e1a4809685c7026c08740af85c60be418e85af06b210c2032c0af005201921a4c33f069d0ce6297844685c3106416582e082a7054c32b8348817f02fc20c8041051902fe05f80490ba102fe2b2801b0bde13a405f42bf97ce11946444085810a307415f859c85f30ce417c410b8026042a094c01302510e7600d80be8217006c0854227844e2c4a0bec17d16cd0cf601d839c85c70cf41d982e2866b092420e406380760cfc58b81a905c6018c261844304e2167218ec3ad08ba082a107c3a109a900862718b170352114c0104085951e0d44042416582ca083a12fc4db0a55083e10785150bca0ccc27083350639083e0cb839b0a2a1794199808509c211042ce825f057e083a202c33f08f20b8a1bbc4e306ed0e3e0ca823f150505d620a8174823700a408d417589e205d41c743b588e6172c1b343af83e21b02190c3fd099d0c7e5d9846a8197012406541bf80620ebc1da831f081e0c82042c1bf010a2a3a098c1310835017e21c805e87d30f1c28b407580ea169a1f2c049091d038e16780e2879b0fbc29d42f7879a0bda1efc5450eb50f6e1678ae084eb06a419b8bad04ea30320cec19d031d0f661fd8b33167a2a421e4c48308fa106a1c8c3e9129105d60ba839084cb0e4c1fb838e832f0ccc27b8bed032e11fc132432180860c8455743b189e210ea1d3c2cd0c99) (q (ReplayFast.packedGroup 6 0xbc06a89b4805f12bc08389ba8057008403580ee8043008403581b5070d0086010802b005e00ec167809d1626049204ac0190421020660885e280770524235808100760252054c2c301a60c3a04ac0f50ba626c44da89b70082141c0368c11033e094416d8141089e26f201dcb630292020404a80410a0e01b46088195033e06a411f825105b6034c0a0803b003e2c4c11c80330b1e0fb461d84d4812b052408a80818596096c55a8081012a288c4f289bf03de06cc1b740958b4a0524235809501ea26d44db89af00da0ff411f81b71289025612d8081002a0064461896512ae07bc0d94081936627644ff81ef015100be010814908d600bc29e8081012a26cc48981ed015306cc108409580420524235802f0a7a02041658ab5012a2b3c0548287016603a45068a23142e0c844df40e981d206b44db40e9836603f41138321031102ce0a4846b0a7a0b2c5678081050e24240d980ba812b116c017408185962ad44d789df13b2243c4f2889901fe02041d2840d090208244f1811903ea0f7a040c9dd159e05ec4f1406f81ee276201dc9d714f227c2017c021005614e401784f302e600bc21981490412039c243803b175a070c07a8aef01021bd201dc03b090e039c279846b022e125410486f50dba0a1c60d8108807713cc0018494805f05240178003008200ec5678145090e0252017c149005e121c037806d162e051404ac13d03b501be10480e7090e025437a84c50abe08fc0a78bad035212540fc85790ae203a43e787d1097e1d5c5ff806f0f961af418884b2812b06141438170805f30442778593006214c45678251071608c40178bad0516070c1a080b301b20eea017c59309de14c401880ed05ea12640c58b57005e13642bd8459094d00be26583091676025401741499742070c1088ba1038602ea0a0c0d309de164c12d81dd03f6146c0ec858e8057213442a845f0a0e070c036885b032a2e8411f846b035220bc53c886309de00c41c9802b10ba2d0c1fe832d10ad00ae283819500da08fc53c886300620ea441c81ed03650086010814102922134015856310b20dec0d988548293008403581b510a10506010813500d616fa09ac85b095e2182010c02101de041e03580d481df0a9419540b581ce014a059c3d503ae01ec09a870101271b5405e86e880a70f5424381d70e0d00860e3802b03e20082015c4e309de00c424c81070a5206a42e34021838e014c059853909c600840bf8303005606fc05a402b8056024a05ac149016a06040e24021800200146088495058a00840c981bb03d206040698288816703d4035853901ce121c10480f500d614e40fe81d70f9a02060c280150281014e29c84e30082141c0e1806d17ba30440ca81a91742135c1358c89057e08fc1288167058a134404c8527092a12f40c082ed060603bc1648005064a11142e3804d0ab200b4059808100a60e4403589e9003201ea029c46b05aa191c54f8207042e0744029844f1129085e0358ad714f2243a103c54700d62b8c14389e2837f0ee421f81be840b16a41bb42038a5e31ea0d3c1a7140505fe23b8319096a05fc0c083ef07ea052205dc015017505961998ac302c907c62ee82ff06320fbc25a41b5836a072e00d817d00d62d2a0e3c43306b906fe2cb84bc836b12c41ce416d82da01ac0f682690c1229fc313867f03ce12c411f806d025106ce036838f0a0d06b64dc89bd169a197c33a83af135d06265038a0b02f70e640bd4009801223520c3c06b073905ee0fa86a5169904f609e891d122e24641e9891e827b05ec17782d70c8e190c2f686630cfa061c511813d1429061e0c48473030e22a20c4c1f5065d061e2398367134905ee4d18a111436228c4dc8a1d169a07d46018366829f121c0a28171050e053c0f386290bd6183416b82ef1346246450d8367114505c64eb89dd121e27941f489de829f27c44f9891113da15140f88330828b27644ce89e913f628044ff8913113a07c41da4125820a048e05d88d4822b0814082c0150405035606381c6819f2c5c0d4833d022a177c2b940c781aa01ce063815700e6096406740fd802a2372067c0c700e6033c4fb84a3009203340f781ad13fd033e06382a7019e12b40d340cf809201cc06681ad019d03c61af8a10819f07bc14140c781aa01cc06384af01fa033c4f4810513f20584235804509fe03c44894105820a256a067c073018e03f4257855f12b6033c09189f915e60e4c1ca8102824703f4082c4af02f5033e1928327113a2c5c14580ce81fb041427980fd068a12bc3408691024611ac12a8ba1036a13242cf828118bd048e25784910caa0c5c5b041058bb212bc186801912b2257c0a282b1063d033e06789fe81fb12bc53883f7154e0622063c0d500e6048c06380fd1406256c0bd83d913f103f609181a709fa124400a86550a4611ac07e817105c6236207ec14f09221954291846b008a13d421d80fd0209031e0918187140627a44ad817b13f2031c235804507f6020c4898aa101a20334092839303d62f0c44e417b8022235402080cd03de05ea0c3c123068a2d441928187050a0c9c366418783522eb426081b504bd03f604f80fc810707b41cb8a950a1208fc58b889c80e7071c039808302af0a9c4fb4083810612bc06a40fd8caa0d1440785c48107127c03986890c5603f404189fd02ae) (ReplayFast.packedGroup 6 0xabc0148003045e08f406c80d3004e319429f400380520fdc01b82af024603d4012801d0596000c166804b007600cc026802d170d013616782cb06fa07240fd83ed086e0ee2016c00f005a276c27f8914807700ec1578025003a00dc1678493046608b41be86f30da201ec01380bd02de1b8a025c037059e0abc1eb403b855e03d40128037059e07ac1be803b06ea277201dc037055e0b2c0918b87059a00dc15780f5004a07ac1be803b00520fdc016812280770a8c4ed402d801e00544ec8083122500a61578025003a0adc01b82cf000a0b2c249800300f600a40138087007607340e7802d02de0c1c1e8841107d600cc02f84870da61bfc05e837e805b0b3c237801d006e01841578027010e048c15e822d04561ae4016803307ce0054046403b803a00dc15780250052009c04382cf000a0b2c24980030a7e14ec1168069045608bc016803301f603cc089805700b200ec0c7851d099a078c25e4027859e087c1ea81d7004e1c02014c2cf000a0b2c00180d306fa072408681fb0b1a11ec23e83b8804f0b3c0eb83d500f60adc0258027005208cc11a86d5006602f4374813b009a30e2013c2cb047608f42a9802680970b3c16580b480530b3c0eb83d500f60b2c249802901ce146c22083bb08fa0fc409d809280530b3c16584930a3a014a013c5550b1d009600e82bd056e018401b82cf059a11ac01283ff04ae01b4091807b0266077a00ec03700fe022c167803700ee01fc03082cd07fe009423580030096007404a81a517ea02cc0c8827301ea09c4136870d00ba1b8437b80a9086a00a401387050dae0f841128080812b000c0f480b10dd62984091812100f501de001833500ee022c0f484dd013101de01b807e80c300dc03d8095006e0b3c05682b701460184052807b00ee0f540eb87010186090c5ea86d5030202f461c86e9026e2e840e1807e81870b3c16580d901a60d6c05a40ad800602b40ce83648167000c15e80ad17e902c60018bf503260a5c04c405f85860b3c1658493046609e41be851b0882073a01bc03700be01dc20c4069892601a2046c2cb060a03d41678005059a2fc40e68379011a0df40588401023a02a2046c2cf0596073c210859d030a1bec37b86fd09f6158452d4087859608ec11e854f0a9a163a03bc2cf09260184052853f060e0f4420883ca80c308ec11e824280bf005c25b82cf043e17cc00782cf07aa017c4b5894b042a01ac3808a7517462624542823f048a07ac0f6866308d6100c2ea405f878e01dc380806b128d00de01b84b7001e106402f82cf006e030c10f83d505960b3400b806100ee25ac4c4894b12ea25f410a8267041e1c042ea8199174501de16683c70e0208544b6849b12e5018616785f280bf1064001808d015a01dc2f08297032500de167849300060b340598087019603d40468a6700ee04bc10c829f006e16a45c8814700c100de10c808d000a000c02f80368197021c05982cf000a124c001806b083202345338077025e086402f829f006f00dc609808b0131017e00180c10226017a060c2cf09260b3420d84a908ae1502043c0b308320b3c2498003011a178403b808706120a7a059c419015b000c29681a503ca064201bc11104de00da054c6f70dde054437840a5845e08b412140a3846a08cc12140878006021a044c00f0561021e14d829d00ed02160088017024502061318bb080eb003c5de406f801e19fa032c00f092100ae08d8c3d17762fac19f81b100ca1522010c5cf001f01bc0158021001e256a037c00b0041016e1c98031090d011e17e808480770fb41dd4009801e0022015c00d0043008402385a1005600ec25881290042011c2d0802b007612c4215403b808e1684015805b0076040202dc17d005600ec1fc404780b612c4023803b00820fe202dc04700820084094404780820084215803b09620104080403b84fe00ac01d8123020a00ee0be802b083100be199839f05b900ae0158021005e006c0de402f805e00ac0ab402f804212c40da81a6805705dc010806f010e00bc037808912a2021c040805b01aa005c060803b16ba00ac1c08369008224fc20f8409082a011c03a811f01f2049c4c9402b87b6008421781ed056618a40e985eb06ce00aa044c06f12a201bc043808903ee01bc04080891496005c06580ab074625e2043c06f059a01040038087011303544dd4087814602fc5ae801f002e0cea040c06f00422e2424e406f895a008403780d5138101be01084ad0739016e010805b095a0bcc433405b80b621bc02d801b10c100be0fb80ac8057006c52b4021804200bc015403d80322762017c17d02c500ae010802b005e108c01e803b05420124166808701ea03540408acf07ae04b404480a500dd022600f80a8810f05dc03fc0d5065d00ee1f28165075500be010802b109a035402d845e805709fc010c02b0042068c611402b80560084017803b034205f404081a3031a168c0018ab5038207a42cc821b184e12fc27284cd0a7215fc09c807f087202240eb80bb13b223544ce8a010f2e256a01dc021005605f41948101095e021a017c02102fa092c128802f02ea04d2017c021049609440ba8021049600bc0cd85a10006094411f817d10aa118419c84e7156a07ac42f815f097e21940f388630b0a188433a8502805f092c2cd402b80821684010c0210056)))) (q (q (ReplayFast.packedGroup 6 0x642874011802200f400240118052027400280110246006401c81b3018d00a60118b730009008e00c80048013005c002c451001200144ba80090616007c4a583c103da02344ad4009800a097400f830b003625140148290800b00144ad8005001225aa010c1ef0119002605f817d065e001401488fc800b001422882a500360352002c00503e61064002c0010b4200144a5896b000a256c01180bf01420024010897d12fe23f44c4816d130212845ba402387b606ac4b5894b130a085401940058002006c4a28957000a0f6c1468287001d0016002802112ba257c01584d3004500ae01780ad00550016010895d000a176455a895f004713a44b44021800200842ca80210746065c00083a30046123a010c021006900a60008036804300b400f8021042605f449a809f12bd008600f828f05ca07b401480210c5606540a18c46805b00c401a801f12d6256c0be81630782252c0168988806b25d4018c0150036048c228894502ee0352016c02d056500ae051846a801700ac4f4801f12b6002c038808480570cfc01589b30062012c4fc8035007e055a018c04d0012116c4ce803113f101364fe85490726280c02689f9006a03840ab404d87b6018a025c3db005e00ac4d9833f18ae244c0fa854907261764500808713f614e4202403f807e00c44ce801d0096052c1fd8a02807f0cfc2a482cb0a1608a2015c097005500c601a80a302ad009e0e58031005e015c02a8009004e1b32018c1cb00620f0c01f403180ae072c00489d700620b341b18325016a2b3c4f140318012072c4eb805500ae032c0e5815700620e4c0e5805500ae014402689e1040a01d44f2404d8396013444c800913ae0d5402a404d8012015c1c081cb009a015400a805311a1015e0e5805500ae00fc2268b6080af072c29c89dc80a30024028844d0396012c01f89d713be105c1c9807e80a3014402ac1cb0095014600d80511535014e0128b8e80a3006c004803f003225641b1832504ee0c6c166805301e101361ab89dc807f012c01f804d00a200c41c9806900a22e0c5b0804a80a3012c06587e316c100fe02580090d9a0024033803f0a72055c02d8094807f012c05d806700ba055c0258009007e0e040268327004e00bc277859300ae057410081af0a36076412980eb0afa0fdc2d681d70101013602580090d9900fe02580090d9a012c193804d00e6284c584864f0bb629a459b8a1116b200fc04d805118f6080c0588195025e0152039c32702b6014c508404d882e0e4c026406788c6012c004889b004e00bc018839300d10176025828502ae019c039805d005d01ce02580090d9a00c41c9809480cf0a94025405d83de00840ca806680af00c417a8aa501d9012e00489e900ae26cc04889f900ba227400e81b10096244c03c82f480bb02444fc8057136600244f4805d005e02941ca84bb012a055a02ec9f9001227a42af805d001227a44fc80c306e2244a02ec07b02ad015e0a480d4801301f402e80990012015c03989fc80af017403e89d88013017403e89d90132017422d84d3005e01f427581ef140227e400489130732023a004c07d00ba13ac22d84d3005e28044fc805703e22164057800880af27ec02b895a8133017403e809913650176062806b017e01f404c890b09d601ac04c807d13a2026403e84d300d6273c10a805c80fb006c27580b3005e00c41c980c100ea01f2060c45b16c102ce05984eb08b603044ee8a17008e189c5a0895e818302ec2758019015b02b41cc807512cd02ce5a280998a7205f404c809b021e0492058c24d04a60ce204cc4d3014a026425c8222813302940be802f0596006455a80b111f202644ab40b182fa2d82052c17d009627e204cc961014a259a047c46d12b5012e489802f13b20e644ad805d0192012a03dc4bb1226280c1b18079864a0e5c0264071804a2162022c9d902a6267201cc91303da276200ec09b156e2ecc00e81c9007210fc0d48bc680730e9c00e81c9008a01ec127824906fa1f8c0868039013606a42ef808f01322eb40fd807107720f24079404583521f8c00e837d0072043405981c9029a026c1d380cd077207ec02280ce803b026c00e81a900f101ee3f186af02d210dc098407981ba0d34058810d0072026c2ef8bc700ce0c9406c8bad162e107c14a815903aa02640388183046a035c57780f3178601e40608393095601ec026816b0dda0bc41f9407b80f6013442040d9890610fc5f040d3817e17440ab40cd890611f420d858c8197009c01740c3872e025205ec395012902d61ca804c8167026c00ec03900390116022818f032209240f440b1821a026c01c8293043208bc115837c815b00fc03d8b0f11f102a65d081c301a9003e00780cc814b003c1a540a3801e058204ac00f092d024e0078508811b003c0aa408b801e1212043c00f0a09020e00783148103003c3df407f801e036a03bc00f0879013e007804e80d3003c1734061801e039202fc00f154101760078bd880b3003c09f4057801e0d1a029c00f15bd01360078af28097003c35b4047801e2a12021c00f14c500ee0078a888007000c5774037801e13fa017c28313fd008e1cd83330372010c17d85250046082c023802e8067003c5db402d801e29ea014c00f0d11009e007844a804b000c532401d800e000e1a6803700fe007401b82cf0926) (ReplayFast.packedGroup 4 0x2e401484f1000e009c00580e3111500a600e800b0002008e47e80bf12e9007600882bb002b07b40468000800f000400d8006802307840004007800e002c4be4007859e0124003400b802e0002002c0110255000600080150246008c005801d0012055c00289af015200a2002c00902ae000400a81230046002c00e80050b1600a617481a68047000400a81790245002e00e80010012002c0ab401d80522d8a005c08908d500060118001122600a44fc800902ae002c061889c800300240ab801d133a00a400089e9005600bc016889c805f13e44fc83fd01260e4c1638102803b00044f4801d113a00240ab8327005613e401489f900de29a416c8393071a040a000c383005227e401589d90d2a0c940048157133a134c030807700b2069c3298045048a17e40f58000805700240ab802913f200bc016889d017a008e4f4802b004500b6014800b13f100ae02081248053049402082cf000d000600080b6804f0004045402580020f12011c0011559007e00080aa80330004012401180022c4a003c001000d0026000820c800b031c5a340038006000600880090046280c00c80010012008c013899c800300141c0800101be028c06980a0803300240118005003e27a2008c0090046001400f838113d20e8c2748156800b001400b80050022)) (q (ReplayFast.packedGroup 3 0x194404185348027003c000817d13850046003800b1456003e00780070be1003e00080a7001e000400f8534801f007400080110086194400b83fb0026099c068808300be0e4c43e8885116e13b42ab8041008e0094007804f03d608fc28f8193032209f4296401d8002061c00840178002005c00e402187f6020a00ec001039626240218651003a0fec041888a803b0024000817d148e27240358a490076004c11f88e900da2914155897c80170f8c00040078002006c0058001003a001c1688022800f007400080070052249c010892d09e2009c44280030709008615d800100420042014c011057600a401080008053) (q (ReplayFast.packedGroup 2 0x6c00080c5002600540018001017e0b2c0024003800e0024000800302150026000800d0002001c00c8b94800f002c0078011115a003c000800700120b34032860d15260dac4918ad9077d004e0ff80008013003c000817d1386003c000806b0086194451480211469001e00380010012004c03584010086) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18711 : (runProg 6 (evenMask 217) (s18711,get4 s18711 0) p18711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h66 h75 h83 h85 h89 h99 h114 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s18711 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z6198 u99 99),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1353,(R (R Z7603 u83 83) u99 99),Z1353,Z1353⟩,Z2315,Z3456⟩,⟨⟨Z353,(R Z6904 u83 83),Z353,Z353⟩,(R u32 Z1573 32),(R u112 Z2476 112),Z3767⟩,⟨⟨Z677,(R Z7182 u75 75),Z677,Z677⟩,Z1863,(R (R Z2967 u50 50) u57 57),Z4492⟩,⟨⟨Z1035,(R (R Z7364 u75 75) u99 99),Z1035,Z1035⟩,Z2083,(R Z3156 u117 117),Z5185⟩⟩,⟨⟨⟨Z158,(R Z6535 u99 99),Z158,Z158⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),(R Z7629 u83 83),(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,Z2346,Z3553⟩,⟨⟨(R (R Z455 u75 75) u89 89),(R Z6964 u83 83),(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,(R u96 Z1607 96),Z2673,Z3842⟩,⟨⟨Z735,(R Z7226 u83 83),Z735,Z735⟩,(R Z1922 u117 117),Z2999,Z4916⟩,⟨⟨(R u85 Z1127 85),(R Z7416 u83 83),(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2166,Z3222,Z5261⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),(R Z6769 u75 75),(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1476,Z7752,Z1476,Z1476⟩,(R u112 Z2386 112),Z3632⟩,⟨⟨(R u3 Z521 3),(R Z7054 u75 75),(R u3 Z521 3),(R u3 Z521 3)⟩,(R u96 Z1650 96),(R u118 (R (R Z2783 u114 114) u117 117) 118),Z3875⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7304 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u118 Z1970 118),(R Z3051 u115 115),Z5070⟩,⟨⟨(R u85 Z1189 85),(R Z7500 u83 83),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2187,(R u48 (R u32 Z3280 32) 48),Z5368⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z6814 u83 83),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1530 32),(R u112 Z2433 112),Z3701⟩,⟨⟨Z621,(R Z7106 u83 83),Z621,Z621⟩,(R (R Z1762 u66 66) u114 114),(R Z2866 u54 54),Z4172⟩,⟨⟨(R u3 Z944 3),(R (R Z7326 u75 75) u83 83),(R u3 Z944 3),(R u3 Z944 3)⟩,(R Z2028 u99 99),Z3108,Z5138⟩,⟨⟨(R u96 Z1245 96),(R (R Z7584 u83 83) u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2260 48),Z3393,Z5745⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R (R Z6242 u75 75) u83 83),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R Z1357 u89 89),(R Z7608 u83 83),(R Z1357 u89 89),(R Z1357 u89 89)⟩,Z2330,Z3493⟩,⟨⟨Z378,(R (R Z6919 u75 75) u83 83),Z378,Z378⟩,(R u32 Z1578 32),(R u112 Z2481 112),Z3774⟩,⟨⟨Z695,(R Z7202 u83 83),Z695,Z695⟩,(R Z1869 u99 99),Z2973,Z4664⟩,⟨⟨Z1041,(R (R Z7369 u75 75) u99 99),Z1041,Z1041⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z3179 u54 54),Z5211⟩⟩,⟨⟨⟨Z186,(R Z6594 u99 99),Z186,Z186⟩,⟨(R u32 Z1432 32),(R (R Z7697 u89 89) u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2351 48),Z3560⟩,⟨⟨Z475,(R Z6969 u83 83),Z475,Z475⟩,(R u32 Z1629 32),(R (R Z2677 u114 114) u115 115),Z3852⟩,⟨⟨Z739,(R Z7257 u99 99),Z739,Z739⟩,(R Z1948 u54 54),(R (R Z3025 u51 51) u57 57),Z5057⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),(R Z7453 u99 99),(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,Z2172,Z3248,Z5265⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),(R Z6777 u75 75),(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 Z1500 85),(R Z7775 u99 99),(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R u48 Z2402 48),Z3649⟩,⟨⟨(R u3 Z532 3),(R Z7060 u75 75),(R u3 Z532 3),(R u3 Z532 3)⟩,(R u96 Z1658 96),(R Z2813 u51 51),Z3879⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7310 u75 75),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1993,Z3080,Z5083⟩,⟨⟨(R u32 Z1209 32),(R Z7531 u99 99),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2204,(R u112 (R u96 Z3306 96) 112),Z5603⟩⟩,⟨⟨⟨(R u3 Z305 3),(R (R Z6830 u89 89) u99 99),(R u3 Z305 3),(R u3 Z305 3)⟩,(R u32 Z1534 32),(R u112 Z2437 112),Z3708⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z7137 u99 99),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,(R u3 Z1783 3),(R u118 Z2879 118),Z4232⟩,⟨⟨Z991,(R (R Z7331 u75 75) u83 83),Z991,Z991⟩,(R u48 Z2048 48),(R Z3130 u57 57),Z5143⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7588 u83 83) u99 99),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 Z2274 112),Z3399,Z5943⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R Z6262 u75 75),(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1371,(R Z7612 u83 83),Z1371,Z1371⟩,Z2337,Z3500⟩,⟨⟨Z385,(R Z6948 u89 89),Z385,Z385⟩,(R u32 Z1582 32),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3820⟩,⟨⟨Z705,(R Z7217 u83 83),Z705,Z705⟩,Z1885,Z2984,Z4757⟩,⟨⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),(R Z7386 u75 75),(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,Z2135,(R Z3184 u54 54),Z5236⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z6722 u99 99),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1446 96),(R (R Z7702 u89 89) u99 99),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2362 48),Z3613⟩,⟨⟨(R Z506 u66 66),(R Z6989 u89 89),(R Z506 u66 66),(R Z506 u66 66)⟩,(R u32 Z1638 32),(R u49 Z2698 49),Z3861⟩,⟨⟨Z765,Z7275,Z765,Z765⟩,Z1955,Z3031,Z5061⟩,⟨⟨(R u118 Z1140 118),(R Z7491 u83 83),(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z2179,Z3252,Z5280⟩⟩,⟨⟨⟨Z263,Z6798,Z263,Z263⟩,⟨(R u85 Z1507 85),(R Z7783 u99 99),(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u48 Z2407 48),Z3665⟩,⟨⟨Z591,(R (R Z7096 u83 83) u89 89),Z591,Z591⟩,Z1712,Z2833,Z4072⟩,⟨⟨Z894,(R Z7316 u75 75),Z894,Z894⟩,Z2007,Z3092,Z5104⟩,⟨⟨(R u96 Z1229 96),(R Z7537 u99 99),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R (R Z2237 u75 75) u99 99),Z3322,Z5636⟩⟩,⟨⟨⟨Z334,(R Z6853 u99 99),Z334,Z334⟩,(R u96 Z1548 96),(R u48 Z2461 48),Z3758⟩,⟨⟨Z665,(R Z7143 u99 99),Z665,Z665⟩,Z1822,(R u113 Z2927 113),Z4352⟩,⟨⟨Z1005,(R (R Z7351 u75 75) u89 89),Z1005,Z1005⟩,(R u112 Z2064 112),Z3138,Z5147⟩,⟨⟨Z1317,(R Z7594 u83 83),Z1317,Z1317⟩,(R u112 Z2281 112),Z3434,Z6014⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R Z6314 u99 99),(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R Z7617 u83 83),(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,Z2341,Z3528⟩,⟨⟨Z405,(R (R Z6960 u83 83) u89 89),Z405,Z405⟩,(R u96 Z1602 96),Z2645,Z3829⟩,⟨⟨Z719,(R Z7221 u83 83),Z719,Z719⟩,Z1899,(R Z2993 u114 114),Z4854⟩,⟨⟨(R Z1121 u54 54),Z7403,(R Z1121 u54 54),(R Z1121 u54 54)⟩,Z2146,(R u118 Z3193 118),Z5253⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6751 u83 83),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1456 96),(R Z7733 u99 99),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2376 112),Z3617⟩,⟨⟨(R Z511 u66 66),(R Z7037 u75 75),(R Z511 u66 66),(R Z511 u66 66)⟩,(R u96 Z1645 96),(R u118 Z2776 118),Z3869⟩,⟨⟨Z774,(R (R Z7298 u75 75) u99 99),Z774,Z774⟩,(R u118 Z1962 118),Z3044,Z5065⟩,⟨⟨(R u85 Z1177 85),(R Z7495 u83 83),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2183,Z3260,Z5303⟩⟩,⟨⟨⟨Z288,(R (R Z6809 u83 83) u99 99),Z288,Z288⟩,⟨(R u32 Z1520 32),(R Z7792 u99 99),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2429 112),Z3672⟩,⟨⟨Z611,(R Z7100 u83 83),Z611,Z611⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z2839 u115 115) u117 117),Z4124⟩,⟨⟨Z920,(R (R Z7322 u75 75) u83 83),Z920,Z920⟩,Z2023,Z3101,Z5122⟩,⟨⟨(R u96 Z1238 96),(R (R (R Z7579 u83 83) u89 89) u99 99),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R (R Z2241 u75 75) u99 99),Z3339,Z5727⟩⟩,⟨⟨⟨(R Z348 u67 67),Z6867,(R Z348 u67 67),(R Z348 u67 67)⟩,(R u96 Z1558 96),(R u48 Z2471 48),Z3762⟩,⟨⟨Z669,(R (R Z7175 u75 75) u83 83),Z669,Z669⟩,Z1856,Z2946,Z4460⟩,⟨⟨Z1028,(R Z7358 u75 75),Z1028,Z1028⟩,(R u112 Z2071 112),Z3150,Z5173⟩,⟨⟨Z1347,(R (R Z7598 u83 83) u99 99),Z1347,Z1347⟩,Z2311,Z3446,Z6034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z6202,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1354 u89 89),(R (R Z7604 u83 83) u99 99),(R Z1354 u89 89),(R Z1354 u89 89)⟩,Z2319,Z3460⟩,⟨⟨Z366,(R Z6906 u89 89),Z366,Z366⟩,(R u32 Z1574 32),(R u112 Z2477 112),Z3769⟩,⟨⟨Z678,(R Z7184 u75 75),Z678,Z678⟩,Z1864,(R (R Z2968 u50 50) u57 57),Z4536⟩,⟨⟨(R Z1036 u83 83),(R (R Z7366 u75 75) u99 99),(R Z1036 u83 83),(R Z1036 u83 83)⟩,Z2084,(R Z3157 u117 117),Z5186⟩⟩,⟨⟨⟨Z159,(R Z6569 u99 99),Z159,Z159⟩,⟨(R u32 Z1419 32),(R Z7630 u83 83),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2347,Z3555⟩,⟨⟨Z459,(R Z6965 u83 83),Z459,Z459⟩,(R u96 Z1608 96),Z2674,Z3847⟩,⟨⟨Z736,(R (R Z7239 u89 89) u99 99),Z736,Z736⟩,(R Z1923 u117 117),Z3006,Z4926⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),(R Z7417 u83 83),(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,Z2167,Z3228,Z5262⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6770 u75 75) u99 99),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1482,(R Z7769 u99 99),Z1482,Z1482⟩,(R u112 Z2387 112),Z3637⟩,⟨⟨Z522,(R (R Z7055 u75 75) u83 83),Z522,Z522⟩,(R u96 Z1652 96),(R u118 (R (R Z2785 u114 114) u117 117) 118),Z3876⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7305 u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1972,Z3052,Z5071⟩,⟨⟨(R u85 Z1190 85),(R (R Z7513 u89 89) u99 99),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2188,(R u48 (R u32 Z3283 32) 48),Z5459⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z6815 u83 83),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u32 Z1531 32),(R u112 Z2434 112),Z3703⟩,⟨⟨Z622,(R (R Z7119 u89 89) u99 99),Z622,Z622⟩,(R (R Z1763 u66 66) u114 114),(R u118 Z2867 118),Z4204⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R Z7328 u75 75) u83 83),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,(R u48 Z2039 48),Z3109,Z5139⟩,⟨⟨(R u96 Z1247 96),(R (R Z7585 u83 83) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2261 48),Z3394,Z5746⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),(R (R Z6244 u75 75) u83 83),(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R Z1358 u89 89),(R Z7609 u83 83),(R Z1358 u89 89),(R Z1358 u89 89)⟩,Z2331,Z3495⟩,⟨⟨Z379,(R (R Z6923 u75 75) u99 99),Z379,Z379⟩,(R u32 Z1579 32),(R u112 Z2483 112),Z3794⟩,⟨⟨Z697,(R Z7206 u99 99),Z697,Z697⟩,Z1870,Z2978,Z4688⟩,⟨⟨(R u85 Z1070 85),(R Z7379 u75 75),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2110,(R Z3180 u54 54),Z5217⟩⟩,⟨⟨⟨Z187,Z6650,Z187,Z187⟩,⟨(R u96 Z1440 96),(R (R Z7698 u89 89) u99 99),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2352 48),Z3561⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z6970 u83 83),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u32 Z1632 32),(R (R Z2678 u114 114) u115 115),Z3854⟩,⟨⟨Z740,(R Z7261 u99 99),Z740,Z740⟩,(R Z1950 u54 54),Z3026,Z5058⟩,⟨⟨(R u118 Z1134 118),(R Z7454 u99 99),(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z2176,Z3249,Z5266⟩⟩,⟨⟨⟨Z247,(R Z6778 u75 75),Z247,Z247⟩,⟨(R u85 Z1501 85),(R Z7778 u99 99),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u48 Z2403 48),Z3654⟩,⟨⟨Z586,(R Z7069 u83 83),Z586,Z586⟩,(R u113 (R u65 Z1695 65) 113),Z2821,Z3880⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7311 u75 75) u99 99),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1996,Z3081,Z5091⟩,⟨⟨(R u32 Z1215 32),(R Z7533 u99 99),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2205,(R u112 (R u96 Z3309 96) 112),Z5625⟩⟩,⟨⟨⟨Z308,Z6842,Z308,Z308⟩,(R u32 Z1535 32),(R u48 Z2456 48),Z3715⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z7138 u99 99),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R (R Z1786 u33 33) u51 51),Z2891,Z4236⟩,⟨⟨Z992,(R (R (R Z7344 u75 75) u89 89) u99 99),Z992,Z992⟩,(R u48 Z2050 48),(R Z3131 u57 57),Z5144⟩,⟨⟨Z1307,(R Z7590 u83 83),Z1307,Z1307⟩,(R u112 Z2275 112),Z3418,Z5951⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z6282 u75 75),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1374,(R Z7614 u83 83),Z1374,Z1374⟩,Z2338,Z3506⟩,⟨⟨Z392,(R Z6950 u99 99),Z392,Z392⟩,(R u96 Z1599 96),(R u113 Z2518 113),Z3821⟩,⟨⟨Z706,(R (R Z7218 u83 83) u99 99),Z706,Z706⟩,(R (R Z1894 u5 5) u33 33),Z2985,Z4763⟩,⟨⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),(R Z7392 u75 75),(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,Z2136,(R u118 Z3189 118),Z5242⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z6727,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1450 96),(R (R Z7703 u89 89) u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2363 48),Z3614⟩,⟨⟨(R Z507 u66 66),(R Z7002 u99 99),(R Z507 u66 66),(R Z507 u66 66)⟩,(R u32 Z1640 32),(R (R Z2705 u21 21) u54 54),Z3864⟩,⟨⟨(R Z771 u75 75),(R Z7293 u75 75),(R Z771 u75 75),(R Z771 u75 75)⟩,(R u118 Z1956 118),Z3032,Z5062⟩,⟨⟨(R u118 Z1141 118),(R (R Z7492 u83 83) u99 99),(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z2180,Z3253,Z5287⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6802,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1508,(R Z7784 u99 99),Z1508,Z1508⟩,(R u48 Z2410 48),Z3666⟩,⟨⟨Z605,(R Z7097 u83 83),Z605,Z605⟩,Z1723,(R (R Z2834 u115 115) u117 117),Z4096⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7317 u75 75),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z2017,Z3093,Z5110⟩,⟨⟨(R u96 Z1232 96),Z7539,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R Z2238 u75 75),Z3328,Z5658⟩⟩,⟨⟨⟨Z336,(R Z6854 u99 99),Z336,Z336⟩,(R u96 Z1549 96),(R u48 Z2462 48),Z3759⟩,⟨⟨Z666,(R Z7144 u99 99),Z666,Z666⟩,Z1834,(R u113 Z2930 113),Z4424⟩,⟨⟨Z1014,(R (R Z7352 u75 75) u89 89),Z1014,Z1014⟩,(R u112 Z2065 112),Z3141,Z5152⟩,⟨⟨Z1324,(R Z7595 u83 83),Z1324,Z1324⟩,(R u112 Z2285 112),Z3437,Z6018⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R (R Z6414 u83 83) u99 99),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z7620 u83 83),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,Z2342,Z3531⟩,⟨⟨(R u65 Z437 65),(R Z6961 u83 83),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1603 96),(R (R Z2652 u50 50) u51 51),Z3830⟩,⟨⟨Z720,(R Z7223 u83 83),Z720,Z720⟩,Z1901,(R Z2994 u114 114),Z4863⟩,⟨⟨(R u85 Z1122 85),(R Z7413 u83 83),(R u85 Z1122 85),(R u85 Z1122 85)⟩,Z2156,(R u118 Z3202 118),Z5258⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),(R Z6755 u99 99),(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u96 Z1457 96),(R Z7734 u99 99),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2377 112),Z3618⟩,⟨⟨(R u3 Z517 3),(R Z7040 u83 83),(R u3 Z517 3),(R u3 Z517 3)⟩,(R u96 Z1646 96),(R u118 Z2780 118),Z3870⟩,⟨⟨(R Z775 u75 75),(R Z7300 u75 75),(R Z775 u75 75),(R Z775 u75 75)⟩,(R u118 Z1966 118),(R Z3046 u115 115),Z5066⟩,⟨⟨(R u85 Z1178 85),(R Z7497 u83 83),(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2184,Z3261,Z5304⟩⟩,⟨⟨⟨Z289,(R Z6810 u83 83),Z289,Z289⟩,⟨(R u32 Z1521 32),(R Z7795 u99 99),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2430 112),Z3675⟩,⟨⟨(R Z614 u75 75),(R Z7103 u83 83),(R Z614 u75 75),(R Z614 u75 75)⟩,Z1749,Z2840,Z4148⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z7323 u75 75) u83 83) u99 99),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R Z2024 u99 99),Z3103,Z5124⟩,⟨⟨(R u96 Z1241 96),(R (R Z7580 u83 83) u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2247 48),Z3372,Z5733⟩⟩,⟨⟨⟨(R Z349 u67 67),(R Z6888 u83 83),(R Z349 u67 67),(R Z349 u67 67)⟩,(R u96 Z1559 96),(R u112 Z2472 112),Z3763⟩,⟨⟨Z670,(R (R Z7177 u75 75) u89 89),Z670,Z670⟩,Z1857,Z2958,Z4464⟩,⟨⟨Z1029,(R Z7360 u75 75),Z1029,Z1029⟩,(R u112 Z2073 112),(R Z3152 u117 117),Z5178⟩,⟨⟨Z1349,(R (R Z7599 u83 83) u99 99),Z1349,Z1349⟩,Z2312,Z3452,Z6090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z6230,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1355 u89 89),(R Z7605 u83 83),(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2326,Z3465⟩,⟨⟨Z374,(R Z6908 u99 99),Z374,Z374⟩,(R u32 Z1575 32),(R u112 Z2478 112),Z3771⟩,⟨⟨Z679,(R Z7185 u75 75),Z679,Z679⟩,(R Z1865 u99 99),(R (R Z2970 u50 50) u57 57),Z4572⟩,⟨⟨(R Z1037 u83 83),(R (R Z7367 u75 75) u99 99),(R Z1037 u83 83),(R Z1037 u83 83)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3158,Z5197⟩⟩,⟨⟨⟨Z161,(R Z6571 u99 99),Z161,Z161⟩,⟨(R u32 Z1425 32),(R Z7631 u83 83),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2349 48),Z3557⟩,⟨⟨Z471,(R Z6967 u83 83),Z471,Z471⟩,(R u32 Z1627 32),(R (R Z2675 u114 114) u115 115),Z3848⟩,⟨⟨Z737,(R Z7241 u89 89),Z737,Z737⟩,Z1924,Z3018,Z4932⟩,⟨⟨(R u85 Z1129 85),(R Z7421 u83 83),(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2170,Z3234,Z5263⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),(R Z6771 u75 75),(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1485,(R Z7772 u99 99),Z1485,Z1485⟩,(R u112 Z2389 112),Z3639⟩,⟨⟨(R u3 Z529 3),(R Z7058 u75 75),(R u3 Z529 3),(R u3 Z529 3)⟩,(R u96 Z1653 96),Z2787,Z3877⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7307 u75 75) u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1989,Z3054,Z5072⟩,⟨⟨Z1194,(R Z7514 u89 89),Z1194,Z1194⟩,Z2189,(R u48 (R u32 Z3284 32) 48),Z5537⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z6816 u83 83),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u32 Z1532 32),(R u112 Z2435 112),Z3704⟩,⟨⟨Z628,(R Z7125 u89 89),Z628,Z628⟩,(R u3 Z1772 3),(R u118 Z2869 118),Z4212⟩,⟨⟨Z989,(R (R Z7329 u75 75) u83 83),Z989,Z989⟩,(R u48 Z2041 48),Z3115,Z5140⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7586 u83 83) u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 Z2269 112),Z3395,Z5875⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R (R Z6258 u75 75) u99 99),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1359,(R Z7610 u83 83),Z1359,Z1359⟩,Z2332,Z3496⟩,⟨⟨Z380,(R Z6933 u83 83),Z380,Z380⟩,(R u32 Z1580 32),(R u112 Z2485 112),Z3797⟩,⟨⟨Z702,Z7208,Z702,Z702⟩,Z1871,Z2979,Z4704⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R Z7381 u75 75),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,Z2133,Z3181,Z5224⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z6710,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1444 96),(R (R Z7699 u89 89) u99 99),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2360 48),Z3564⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z6983 u89 89) u99 99),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R u32 Z1633 32),(R u49 Z2692 49),Z3855⟩,⟨⟨Z749,(R Z7262 u99 99),Z749,Z749⟩,Z1951,Z3028,Z5059⟩,⟨⟨(R u118 Z1137 118),(R Z7460 u99 99),(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z2177,Z3250,Z5267⟩⟩,⟨⟨⟨Z261,(R Z6793 u83 83),Z261,Z261⟩,⟨Z1502,(R Z7779 u99 99),Z1502,Z1502⟩,(R u48 Z2404 48),Z3658⟩,⟨⟨Z588,(R Z7082 u83 83),Z588,Z588⟩,(R u113 (R u65 Z1704 65) 113),Z2822,Z3881⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7312 u75 75),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1997,Z3087,Z5097⟩,⟨⟨(R u32 Z1218 32),(R Z7535 u99 99),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2209,(R u112 (R u96 Z3310 96) 112),Z5632⟩⟩,⟨⟨⟨Z309,Z6844,Z309,Z309⟩,(R u96 Z1546 96),(R u48 Z2457 48),Z3735⟩,⟨⟨Z648,(R Z7139 u99 99),Z648,Z648⟩,Z1818,(R u113 Z2921 113),Z4268⟩,⟨⟨Z993,(R (R Z7345 u75 75) u89 89),Z993,Z993⟩,(R u112 Z2058 112),Z3132,Z5145⟩,⟨⟨Z1315,(R Z7591 u83 83),Z1315,Z1315⟩,(R u112 Z2279 112),Z3420,Z5954⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R Z6286 u75 75),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1375,(R Z7615 u83 83),Z1375,Z1375⟩,Z2339,Z3514⟩,⟨⟨Z403,Z6952,Z403,Z403⟩,(R u96 Z1600 96),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z3823⟩,⟨⟨Z714,(R Z7219 u83 83),Z714,Z714⟩,(R (R Z1896 u5 5) u33 33),Z2988,Z4773⟩,⟨⟨Z1095,(R Z7393 u75 75),Z1095,Z1095⟩,Z2144,Z3190,Z5247⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6735 u83 83),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1451 96),(R (R Z7704 u89 89) u99 99),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2364 48),Z3615⟩,⟨⟨(R Z509 u66 66),(R Z7005 u99 99),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u32 Z1642 32),(R u118 Z2774 118),Z3866⟩,⟨⟨(R Z772 u75 75),(R (R Z7294 u75 75) u83 83),(R Z772 u75 75),(R Z772 u75 75)⟩,(R u118 Z1958 118),Z3035,Z5063⟩,⟨⟨Z1148,(R Z7493 u83 83),Z1148,Z1148⟩,Z2181,Z3254,Z5293⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z6807 u83 83) u89 89),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u85 Z1512 85),(R Z7785 u99 99),(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R u48 Z2411 48),Z3668⟩,⟨⟨Z606,(R (R Z7098 u83 83) u99 99),Z606,Z606⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z2835 u115 115) u117 117),Z4100⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7318 u75 75),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z2018,Z3094,Z5116⟩,⟨⟨(R u96 Z1235 96),Z7550,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R (R Z2239 u75 75) u99 99),Z3335,Z5712⟩⟩,⟨⟨⟨Z346,Z6865,Z346,Z346⟩,(R u96 Z1556 96),(R u48 Z2466 48),Z3760⟩,⟨⟨Z667,(R Z7173 u75 75),Z667,Z667⟩,Z1843,(R u113 Z2933 113),Z4444⟩,⟨⟨Z1015,(R (R Z7353 u75 75) u99 99),Z1015,Z1015⟩,(R u112 Z2067 112),Z3144,Z5160⟩,⟨⟨Z1327,(R Z7596 u83 83),Z1327,Z1327⟩,(R u112 Z2287 112),Z3439,Z6022⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z6416 u83 83) u99 99),Z141,Z141⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z7621 u83 83),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,Z2343,Z3533⟩,⟨⟨(R u65 Z441 65),(R (R Z6962 u83 83) u99 99),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u96 Z1604 96),Z2671,Z3831⟩,⟨⟨Z721,(R Z7224 u83 83),Z721,Z721⟩,(R Z1918 u117 117),(R Z2996 u114 114),Z4904⟩,⟨⟨(R u85 Z1124 85),(R (R Z7414 u83 83) u99 99),(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z2159,Z3207,Z5259⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6766 u75 75) u83 83),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1458 96),(R Z7737 u99 99),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2378 112),Z3619⟩,⟨⟨Z518,(R Z7042 u89 89),Z518,Z518⟩,(R u96 Z1648 96),(R u118 (R (R Z2781 u114 114) u117 117) 118),Z3873⟩,⟨⟨Z777,(R Z7301 u75 75),Z777,Z777⟩,(R u118 Z1967 118),(R Z3047 u115 115),Z5068⟩,⟨⟨Z1184,(R Z7498 u83 83),Z1184,Z1184⟩,Z2185,Z3262,Z5305⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z6811 u83 83),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1522 32),(R Z7796 u99 99),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2431 112),Z3677⟩,⟨⟨(R Z616 u75 75),(R Z7104 u83 83),(R Z616 u75 75),(R Z616 u75 75)⟩,(R Z1759 u114 114),(R Z2864 u54 54),Z4164⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z7324 u75 75) u83 83),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R Z2025 u99 99),Z3104,Z5127⟩,⟨⟨(R u96 Z1242 96),(R (R Z7581 u83 83) u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2249 48),Z3380,Z5743⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z6892 u99 99),(R Z351 u67 67),(R Z351 u67 67)⟩,(R u96 Z1560 96),(R u112 Z2473 112),Z3764⟩,⟨⟨Z671,(R (R Z7179 u75 75) u99 99),Z671,Z671⟩,Z1858,Z2959,Z4468⟩,⟨⟨Z1030,(R (R Z7362 u75 75) u99 99),Z1030,Z1030⟩,(R u112 Z2074 112),(R Z3153 u117 117),Z5183⟩,⟨⟨Z1350,(R (R Z7601 u83 83) u99 99),Z1350,Z1350⟩,Z2313,Z3454,Z6098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R Z6234 u75 75),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R Z1356 u89 89),(R Z7606 u83 83),(R Z1356 u89 89),(R Z1356 u89 89)⟩,Z2329,Z3488⟩,⟨⟨Z377,Z6914,Z377,Z377⟩,(R u32 Z1576 32),(R u112 Z2480 112),Z3773⟩,⟨⟨Z680,(R Z7186 u75 75),Z680,Z680⟩,(R Z1866 u99 99),(R (R Z2971 u50 50) u57 57),Z4652⟩,⟨⟨(R Z1040 u83 83),(R (R Z7368 u75 75) u99 99),(R Z1040 u83 83),(R Z1040 u83 83)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3164,Z5203⟩⟩,⟨⟨⟨Z184,(R Z6578 u99 99),Z184,Z184⟩,⟨(R u32 Z1430 32),(R (R Z7688 u89 89) u99 99),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2350 48),Z3559⟩,⟨⟨Z472,(R Z6968 u83 83),Z472,Z472⟩,(R u32 Z1628 32),(R (R Z2676 u114 114) u115 115),Z3849⟩,⟨⟨Z738,(R Z7248 u99 99),Z738,Z738⟩,Z1931,(R (R Z3023 u51 51) u57 57),Z5007⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),(R Z7422 u83 83),(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,Z2171,Z3235,Z5264⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6772 u75 75),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1490 u21 21),(R Z7774 u99 99),(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u112 Z2390 112),Z3641⟩,⟨⟨(R u3 Z530 3),(R (R Z7059 u75 75) u99 99),(R u3 Z530 3),(R u3 Z530 3)⟩,(R u96 Z1655 96),(R Z2810 u51 51),Z3878⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7309 u75 75) u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1992,Z3078,Z5077⟩,⟨⟨(R Z1199 u83 83),Z7525,(R Z1199 u83 83),(R Z1199 u83 83)⟩,Z2203,(R u112 (R u96 Z3300 96) 112),Z5601⟩⟩,⟨⟨⟨Z300,(R Z6817 u83 83),Z300,Z300⟩,(R u32 Z1533 32),(R u112 Z2436 112),Z3706⟩,⟨⟨Z634,(R Z7128 u99 99),Z634,Z634⟩,(R u3 Z1774 3),(R u118 Z2870 118),Z4228⟩,⟨⟨Z990,(R (R Z7330 u75 75) u83 83),Z990,Z990⟩,(R u48 Z2045 48),Z3121,Z5141⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7587 u83 83) u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 Z2273 112),Z3397,Z5879⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R (R Z6260 u75 75) u99 99),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1362,(R Z7611 u83 83),Z1362,Z1362⟩,Z2335,Z3498⟩,⟨⟨Z382,(R Z6946 u83 83),Z382,Z382⟩,(R u32 Z1581 32),(R u112 Z2487 112),Z3801⟩,⟨⟨Z704,(R (R Z7216 u83 83) u89 89),Z704,Z704⟩,Z1879,Z2982,Z4751⟩,⟨⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),(R Z7384 u75 75),(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,Z2134,(R Z3182 u54 54),Z5230⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6718 u83 83),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1445 96),(R (R Z7701 u89 89) u99 99),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2361 48),Z3589⟩,⟨⟨Z504,(R Z6986 u89 89),Z504,Z504⟩,(R u32 Z1636 32),(R u49 Z2693 49),Z3859⟩,⟨⟨Z764,Z7274,Z764,Z764⟩,(R u118 Z1953 118),Z3029,Z5060⟩,⟨⟨(R u118 Z1139 118),(R (R Z7490 u83 83) u89 89),(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z2178,Z3251,Z5272⟩⟩,⟨⟨⟨Z262,Z6796,Z262,Z262⟩,⟨(R u85 Z1506 85),(R Z7781 u99 99),(R u85 Z1506 85),(R u85 Z1506 85)⟩,(R u48 Z2405 48),Z3661⟩,⟨⟨Z590,(R Z7086 u99 99),Z590,Z590⟩,(R u113 (R u65 Z1705 65) 113),Z2823,Z3886⟩,⟨⟨Z883,(R Z7313 u75 75),Z883,Z883⟩,Z2006,Z3088,Z5100⟩,⟨⟨(R u32 Z1221 32),(R Z7536 u99 99),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R Z2236 u99 99),Z3318,Z5633⟩⟩,⟨⟨⟨Z310,(R Z6852 u99 99),Z310,Z310⟩,(R u96 Z1547 96),(R u48 Z2458 48),Z3756⟩,⟨⟨Z660,(R Z7142 u99 99),Z660,Z660⟩,Z1821,(R u113 Z2924 113),Z4296⟩,⟨⟨Z999,(R (R Z7346 u75 75) u89 89),Z999,Z999⟩,(R u112 Z2061 112),Z3135,Z5146⟩,⟨⟨Z1316,(R Z7593 u83 83),Z1316,Z1316⟩,(R u112 Z2280 112),Z3433,(R Z5966 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R Z6290 u75 75),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1376,(R Z7616 u83 83),Z1376,Z1376⟩,Z2340,Z3515⟩,⟨⟨Z404,Z6956,Z404,Z404⟩,(R u96 Z1601 96),Z2628,Z3827⟩,⟨⟨Z718,(R Z7220 u83 83),Z718,Z718⟩,(R (R Z1897 u5 5) u33 33),Z2991,Z4779⟩,⟨⟨(R (R Z1119 u21 21) u54 54),(R Z7394 u75 75),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,Z2145,(R u118 Z3192 118),Z5252⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6739 u99 99),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1452 96),(R Z7708 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2375 112),Z3616⟩,⟨⟨(R Z510 u66 66),(R Z7006 u99 99),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u96 Z1644 96),(R u118 Z2775 118),Z3868⟩,⟨⟨(R Z773 u75 75),(R (R Z7296 u75 75) u89 89),(R Z773 u75 75),(R Z773 u75 75)⟩,(R u118 Z1960 118),Z3037,Z5064⟩,⟨⟨Z1167,(R Z7494 u83 83),Z1167,Z1167⟩,Z2182,Z3255,Z5298⟩⟩,⟨⟨⟨Z287,(R Z6808 u83 83),Z287,Z287⟩,⟨(R Z1515 u89 89),(R Z7791 u99 99),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u112 Z2428 112),Z3670⟩,⟨⟨Z607,(R Z7099 u83 83),Z607,Z607⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z2836 u115 115) u117 117),Z4104⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z7321 u75 75) u83 83) u89 89),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z2019,Z3099,Z5120⟩,⟨⟨(R u96 Z1236 96),(R (R Z7578 u83 83) u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R (R Z2240 u75 75) u99 99),Z3337,Z5720⟩⟩,⟨⟨⟨(R Z347 u67 67),Z6866,(R Z347 u67 67),(R Z347 u67 67)⟩,(R u96 Z1557 96),(R u48 Z2468 48),Z3761⟩,⟨⟨Z668,(R Z7174 u75 75),Z668,Z668⟩,Z1844,(R u113 Z2936 113),Z4452⟩,⟨⟨Z1027,(R Z7355 u75 75),Z1027,Z1027⟩,(R u112 Z2070 112),Z3147,Z5167⟩,⟨⟨Z1330,(R (R Z7597 u83 83) u99 99),Z1330,Z1330⟩,Z2295,Z3445,Z6026⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),(R Z6533 u99 99),(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),(R Z7627 u83 83),(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,Z2344,Z3534⟩,⟨⟨(R u65 Z450 65),(R Z6963 u83 83),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1605 96),Z2672,Z3832⟩,⟨⟨Z723,(R Z7225 u83 83),Z723,Z723⟩,(R Z1920 u117 117),(R Z2997 u114 114),Z4910⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),(R Z7415 u83 83),(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,Z2164,Z3211,Z5260⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z6768 u75 75) u89 89),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1466,(R Z7738 u99 99),Z1466,Z1466⟩,(R u112 Z2385 112),Z3620⟩,⟨⟨Z519,Z7050,Z519,Z519⟩,(R u96 Z1649 96),(R u118 (R (R Z2782 u114 114) u117 117) 118),Z3874⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7303 u75 75),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u118 Z1969 118),(R Z3049 u115 115),Z5069⟩,⟨⟨(R u85 Z1188 85),(R Z7499 u83 83),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2186,(R u48 (R u32 Z3274 32) 48),Z5306⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z6812 u83 83),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1523 32),Z7821,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2432 112),Z3697⟩,⟨⟨Z618,(R Z7105 u83 83),Z618,Z618⟩,(R (R Z1761 u66 66) u114 114),Z2865,Z4168⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z7325 u75 75) u83 83),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,Z2027,Z3105,Z5133⟩,⟨⟨(R u96 Z1244 96),(R (R Z7582 u83 83) u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2255 48),Z3392,Z5744⟩⟩,⟨⟨⟨(R Z352 u67 67),Z6903,(R Z352 u67 67),(R Z352 u67 67)⟩,(R u96 Z1561 96),(R u112 Z2474 112),Z3765⟩,⟨⟨Z676,(R Z7181 u75 75),Z676,Z676⟩,Z1860,Z2965,Z4488⟩,⟨⟨Z1031,(R (R Z7363 u75 75) u99 99),Z1031,Z1031⟩,(R u112 Z2076 112),(R Z3155 u117 117),Z5184⟩,⟨⟨Z1351,(R (R Z7602 u83 83) u99 99),Z1351,Z1351⟩,Z2314,Z3455,Z6158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18711 ok18711)
