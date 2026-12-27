import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s41870 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3195179) (lf 675618013994729486) (lf 1138823)) (node (lf 1351717) (lf 7527091320773662916632) (lf 1351717) (lf 1351717)) (node (lf 2105533) (lf 1135001672554086444) (lf 2105533) (lf 2105533)) (node (lf 729169) (lf 90170758299668) (lf 729169) (lf 729169))) (node (node (lf 42333143965709) (lf 3514795) (lf 1125993373518610452) (lf 42333143965709)) (node (lf 129205167055019) (lf 7600842270470639566876) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634004080183119200394) (lf 900822187572265018) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 1125988427864424474) (lf 15906726059) (lf 15906726059))) (node (node (lf 1269907) (lf 1135043458626453624) (lf 765702101170208804) (lf 1269907)) (node (lf 12550856851) (lf 8043591150937750011934) (lf 12550856851) (lf 12550856851)) (node (lf 14027432081) (lf 8043744299713359953998) (lf 14027432081) (lf 14027432081)) (node (lf 138555109966036) (lf 130852689133636) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 102814874558603) (lf 981863892060422160) (lf 1126010965704917060) (lf 102814874558603)) (node (lf 138001394393259) (lf 7822320299542938452008) (lf 138001394393259) (lf 138001394393259)) (node (lf 50033349713947) (lf 1157555955245629448) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056889) (lf 747672309497905160) (lf 1056889) (lf 1056889)))) (node (node (node (lf 565285) (lf 3408193) (lf 1125977980356034574) (lf 565285)) (node (lf 161631296618535) (lf 7896107267041817853976) (lf 161631296618535) (lf 161631296618535)) (node (lf 179226167279687) (lf 7896125293534955274286) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105553) (lf 141301337702420) (lf 2105553) (lf 2105553))) (node (node (lf 918828892453732493) (lf 3441009) (lf 1126010965704917012) (lf 918828892453732493)) (node (lf 103915460059301) (lf 837755301054070812) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960629901) (lf 963872583295090746) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429788193594314162220) (lf 1157552658589745188) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 1252047977422454807) (lf 6346391609265000529936) (lf 7748524313849688014884) (lf 1252047977422454807)) (node (lf 1499191) (lf 900806795349000222) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 9298140915524447191126) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070709319761976) (lf 1062960573539254346) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 33537051025429) (lf 6715326495137909162008) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107771) (lf 9150548923247225389096) (lf 8389107771) (lf 8389107771)) (node (lf 8191345281055680184474) (lf 765700456734605324) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3211535) (lf 76970377510924) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4899151881) (lf 3375433) (lf 738675003700232212) (lf 4899151881)) (node (lf 31338833174565) (lf 927825094578389016) (lf 31338833174565) (lf 31338833174565)) (node (lf 40136939708425) (lf 981880384734838830) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 141297311055894) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911371) (lf 3391869) (lf 7748380190965030502422) (lf 96217938911371)) (node (lf 25841409253391) (lf 85770363600924) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300615) (lf 8043708267617806041160) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856700463) (lf 1044926383820439590) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7896026205551489900690) (lf 7822194185559232315408) (lf 9224434976534976888868) (lf 7896026205551489900690)) (node (lf 12282290327) (lf 86869875228702) (lf 12282290327) (lf 12282290327)) (node (lf 14564384967) (lf 10805583892) (lf 14564384967) (lf 14564384967)) (node (lf 69827243499579) (lf 1157562559026380908) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 17044242358287) (lf 6862945483724127797272) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564735) (lf 783720900679024684) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 1157562552583929868) (lf 14832853205) (lf 14832853205)) (node (lf 3408153) (lf 8707601870102859120652) (lf 3408153) (lf 3408153)))) (node (node (node (lf 900812294652502150) (lf 3277139) (lf 945846087204503572) (lf 900812294652502150)) (node (lf 828755251310133384) (lf 8043492070646436053020) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1044953874766045320) (lf 900819989488533558) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1621361844068098088) (lf 765700457674129434) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 44531361898505) (lf 927848735823216664) (lf 7748380193164053757978) (lf 44531361898505)) (node (lf 855780147877691534) (lf 7527046288075924013086) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191291231262545068174) (lf 9298276015816687157320) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722695761) (lf 1157552658992398378) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 972878685320454280) (lf 7527109330774125920272) (lf 1062942977796112426) (lf 972878685320454280)) (node (lf 16711622837) (lf 783718702595293224) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 747686057956655112) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025499227422780) (lf 945830694041583624) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 122606218076303) (lf 6862972505321892069400) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819226783) (lf 8043699245025388494892) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 1157533965415399438) (lf 6376054815) (lf 6376054815)) (node (lf 3359007) (lf 1125976880844406796) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597579) (lf 3326251) (lf 738668408778031118) (lf 1597579)) (node (lf 99517413531813) (lf 8043600154838469885976) (lf 99517413531813) (lf 99517413531813)) (node (lf 1153025970829459616) (lf 7600896323561772761134) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 1827037) (lf 141298384551956) (lf 1827037) (lf 1827037))) (node (node (lf 112709673787531) (lf 3309929) (lf 127550328700948) (lf 112709673787531)) (node (lf 1053944578930204810) (lf 783712105525526556) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 59928551710789) (lf 918836586081779770) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250187) (lf 765702107411333156) (lf 16846250187) (lf 16846250187))) (node (node (lf 29139004497941) (lf 6862873421732043227152) (lf 8560054952304818077732) (lf 29139004497941)) (node (lf 12483739794) (lf 819742002056183838) (lf 12483739794) (lf 12483739794)) (node (lf 5839167571) (lf 9150566958536455831630) (lf 5839167571) (lf 5839167571)) (node (lf 138553767657652) (lf 1157536168196784198) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 102815008776331) (lf 5829873772398985314328) (lf 1126015363751493700) (lf 102815008776331)) (node (lf 16845889723) (lf 9150485872852442087464) (lf 16845889723) (lf 16845889723)) (node (lf 104576584825608357357961242) (lf 1157503178955145228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3187075) (lf 891787497708224520) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 693636807732150292) (lf 13355786375)) (node (lf 96218610196615) (lf 9298059816646293913624) (lf 96218610196615) (lf 96218610196615)) (node (lf 113812943986823) (lf 7896134300734210031662) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925349) (lf 141303082745876) (lf 1925349) (lf 1925349))) (node (node (lf 43433863553039) (lf 3359091) (lf 1126015363751493652) (lf 43433863553039)) (node (lf 130303739125901) (lf 900805695837372444) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472298815628) (lf 981886981804605498) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 130307900154029) (lf 1125990077601628196) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615582834835) (lf 7600770206279531741200) (lf 9224263839749136498724) (lf 100615582834835)) (node (lf 1396149973103861782) (lf 9298077834343338311710) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 12544200349672429617172) (lf 1117010363788755030) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2039993) (lf 1157562556744679498) (lf 2039993) (lf 2039993))) (node (node (lf 51129237020685) (lf 7600770210677578252312) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094009373) (lf 9298140890235679752232) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956382669815962) (lf 141296639967244) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3408145) (lf 1044912086343385100) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40134926082057) (lf 3195211) (lf 891797393312530452) (lf 40134926082057)) (node (lf 57727112241161) (lf 963853891597418520) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877828) (lf 9298276001523035996206) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1958119) (lf 1157536164975558678) (lf 1958119) (lf 1958119))) (node (node (lf 113811198697607) (lf 3506557) (lf 909809593067536406) (lf 113811198697607)) (node (lf 61027123585063) (lf 6420223629252828135454) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912858267791) (lf 927851482857455688) (lf 114912858267791) (lf 114912858267791)) (node (lf 1648386740299874350) (lf 1157555957258895398) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1253401) (lf 6862972500923845558288) (lf 909818389160558630) (lf 1253401)) (node (lf 8120639543) (lf 7527046293573482151976) (lf 8120639543) (lf 8120639543)) (node (lf 118211661586583) (lf 141303216980001) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067032763) (lf 6051162634893771505672) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 52228882915343) (lf 7822176175558769311768) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341883) (lf 7527109346167288709164) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 1157507577135939598) (lf 14832804045) (lf 14832804045)) (node (lf 3162395) (lf 7305658327697637818380) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11476770955) (lf 3539285) (lf 1125990074983677972) (lf 11476770955)) (node (lf 1400875) (lf 711654511487467548) (lf 1400875) (lf 1400875)) (node (lf 181424653697099) (lf 8043744286519220420662) (lf 181424653697099) (lf 181424653697099)) (node (lf 136904835899561) (lf 891801247240732698) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 82209907429036952849072140) (lf 878304192522305566) (lf 909811792090791962) (lf 82209907429036952849072140)) (node (lf 1071961176664227982) (lf 6641611579735509680158) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092016033906830) (lf 927853680941187148) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991730552880) (lf 1157555957527330858) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 50031738724379) (lf 837748703984304144) (lf 7748524317148222898218) (lf 50031738724379)) (node (lf 1531963) (lf 819747498674798632) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 88519813398536) (lf 14564384969) (lf 14564384969)) (node (lf 16980599005) (lf 6051207670890045292552) (lf 16980599005) (lf 16980599005))) (node (node (lf 8191210140627843104918) (lf 7822203197156533583896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 499769) (lf 918828890439909420) (lf 499769) (lf 499769)) (node (lf 14967070935) (lf 1157540562485264398) (lf 14967070935) (lf 14967070935)) (node (lf 3178789) (lf 747675606019375118) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 172041) (lf 3506477) (lf 8560027918612425900046) (lf 172041)) (node (lf 98967590600869) (lf 7527109335172172431384) (lf 98967590600869) (lf 98967590600869)) (node (lf 46734412161093) (lf 9297996778346138517550) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826977) (lf 10805084180) (lf 1826977) (lf 1826977))) (node (node (lf 95118293082253) (lf 3342701) (lf 909835981346619412) (lf 95118293082253)) (node (lf 59926403964965) (lf 819740902544556060) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 927843785336537146) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 891802896977936420) (lf 1941613) (lf 1941613))) (node (node (lf 46732801155093) (lf 6346382602065745772560) (lf 891802890871013412) (lf 46732801155093)) (node (lf 11363464596172608667668) (lf 8043618172535514284062) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 118211795902611) (lf 1135020364117442638) (lf 118211795902611) (lf 118211795902611)) (node (lf 16644882646) (lf 1157554859894734918) (lf 16644882646) (lf 16644882646))) (node (node (lf 6862900449933387776138) (lf 7379400274593406222360) (lf 1126029657402867780) (lf 6862900449933387776138)) (node (lf 16845856939) (lf 9298077839840896450600) (lf 16845856939) (lf 16845856939)) (node (lf 138003542139083) (lf 725162012774154252) (lf 138003542139083) (lf 138003542139083)) (node (lf 3318163) (lf 1062924286098440200) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 82467935666196) (lf 11208417415)) (node (lf 100617059360903) (lf 9298077831044803428376) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466157489772093634) (lf 9298086850338686091310) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925315) (lf 725164212468531222) (lf 1925315) (lf 1925315))) (node (node (lf 1216014783430770703) (lf 3424633) (lf 1126030756914511892) (lf 1216014783430770703)) (node (lf 1062952877763674276) (lf 8043708243428550230044) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 52232104534087) (lf 9298276008120105762874) (lf 52232104534087) (lf 52232104534087)) (node (lf 1135037413930598604) (lf 91270270189606) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 118207768879239) (lf 7379454313390888255504) (lf 8781559996377811468324) (lf 118207768879239)) (node (lf 12416639143) (lf 927828393113272350) (lf 12416639143) (lf 12416639143)) (node (lf 1761367) (lf 119855224062042) (lf 1761367) (lf 1761367)) (node (lf 8523849851) (lf 1157555960211685458) (lf 8523849851) (lf 8523849851))) (node (node (lf 85837127663781805736280076) (lf 711652311524687896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107373) (lf 92367433367592) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 1157536164304470028) (lf 8389369947) (lf 8389369947)) (node (lf 3522833) (lf 675616914483101708) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110512261111943) (lf 3342667) (lf 1062934181702746132) (lf 110512261111943)) (node (lf 101716168335525) (lf 1134990677437808664) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906183) (lf 8043618184630142189620) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892519) (lf 1071945232067444758) (lf 1892519) (lf 1892519))) (node (node (lf 7600842263877932630150) (lf 3408255) (lf 1071939182068793366) (lf 7600842263877932630150)) (node (lf 131403384971431) (lf 7379454321087469649950) (lf 131403384971431) (lf 131403384971431)) (node (lf 113813078204559) (lf 9298122893429356281928) (lf 113813078204559) (lf 113813078204559)) (node (lf 131407344877742) (lf 141298653233194) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84628054252200188107210760) (lf 7895990169053459496976) (lf 1125991174495567910) (lf 84628054252200188107210760)) (node (lf 8120639529) (lf 6862972514117985091624) (lf 8120639529) (lf 8120639529)) (node (lf 8191327264458147414166) (lf 1157503178686709768) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138555311210682) (lf 6051171642093026263048) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 52231030431767) (lf 9150341748868272947224) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228243487) (lf 837764097147093036) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 1157515273717448718) (lf 16980353181) (lf 16980353181)) (node (lf 3293467) (lf 7305676342096147333132) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13624270987) (lf 3490139) (lf 945847186716147732) (lf 13624270987)) (node (lf 163830319906859) (lf 756690507761254428) (lf 163830319906859) (lf 163830319906859)) (node (lf 129206509478091) (lf 981884782781349942) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117020816129425576) (lf 945844442769276954) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 114908697059465) (lf 107214598553654) (lf 6272640672762163413028) (lf 114908697059465)) (node (lf 3288702993) (lf 7895990176750040891422) (lf 3288702993) (lf 3288702993)) (node (lf 5436448841) (lf 9150566957436944203852) (lf 5436448841) (lf 5436448841)) (node (lf 16980582613) (lf 141300532297796) (lf 16980582613) (lf 16980582613))) (node (node (lf 1270064576834273307) (lf 8043699229632225706000) (lf 909835981346619460) (lf 1270064576834273307)) (node (lf 67623924883483) (lf 7600896320263237877800) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711885013) (lf 909815644542287880) (lf 16711885013) (lf 16711885013)) (node (lf 14093889002893577404510) (lf 6272631650169745866760) (lf 14093889002893577404510) (lf 14093889002893577404510))) (node (node (lf 270367) (lf 9297942723055982067736) (lf 270367) (lf 270367)) (node (lf 1056825) (lf 927836089694666796) (lf 1056825) (lf 1056825)) (node (lf 14967038111) (lf 1157554856136638478) (lf 14967038111) (lf 14967038111)) (node (lf 3227943) (lf 909805195020632078) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 303117) (lf 3359035) (lf 7748398200965493506062) (lf 303117)) (node (lf 1368103) (lf 837753101091291160) (lf 1368103) (lf 1368103)) (node (lf 1459212463857270853) (lf 900815590502498350) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810593) (lf 141300532297748) (lf 1810593) (lf 1810593))) (node (node (lf 774704907479523466) (lf 3309935) (lf 945866977925742612) (lf 774704907479523466)) (node (lf 59926403915789) (lf 8043618171436002656284) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 8043735281518988918842) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 1157536165915082788) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47830836387863) (lf 7526974222785304559632) (lf 1062939679261229092) (lf 47830836387863)) (node (lf 1548469) (lf 837756400565698590) (lf 1548469) (lf 1548469)) (node (lf 981901281160872082) (lf 1135020364251758670) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136354878636214) (lf 1157562556476244038) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 8043618171440365453450) (lf 6198817661073102192664) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548349) (lf 9150512894450206359592) (lf 1548349) (lf 1548349)) (node (lf 120410684874907) (lf 738678858970333196) (lf 120410684874907) (lf 120410684874907)) (node (lf 3482023) (lf 639588117464072204) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 3227975) (lf 1044917583901540372) (lf 1122313)) (node (lf 1035927981128999046) (lf 8043708241229526974488) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1646665) (lf 9298122879135705120814) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 1157516373765963798) (lf 15638241445) (lf 15638241445))) (node (node (lf 96216999387271) (lf 3539321) (lf 7453223278585886048278) (lf 96216999387271)) (node (lf 26941189349415) (lf 9150566931048665137180) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197556239) (lf 918844282663174216) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135037413527748780) (lf 909818394999078950) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118209782210711) (lf 6641602564839673528336) (lf 8781596025174830497828) (lf 118209782210711)) (node (lf 12282290327) (lf 9150566932148176764958) (lf 12282290327) (lf 12282290327)) (node (lf 52232641470487) (lf 1135043453861691504) (lf 52232641470487) (lf 52232641470487)) (node (lf 8389615675) (lf 1126027460996972648) (lf 8389615675) (lf 8389615675))) (node (node (lf 990895282853224602) (lf 6346436649659320827928) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16980091061) (lf 6862972516317008347180) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 1157554856002420748) (lf 6241820701) (lf 6241820701)) (node (lf 3277079) (lf 7305649320498383061004) (lf 3277079) (lf 3277079)))) (node (node (node (lf 110512261243017) (lf 3490125) (lf 765702099425329172) (lf 110512261243017)) (node (lf 128104447402121) (lf 6862900449926877265948) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906121) (lf 1135006070600597556) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642281) (lf 738678859909857306) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187857) (lf 878294296514854936) (lf 7748371185964799000602) (lf 1187857)) (node (lf 105015105872015) (lf 756691606333358110) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439662223) (lf 981894678385999944) (lf 122609439662223) (lf 122609439662223)) (node (lf 1076488969238724782) (lf 1157536166317735978) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 828750302635278472) (lf 6862999522521609830416) (lf 9224317884044176670758) (lf 828750302635278472)) (node (lf 12416639129) (lf 8043564134837543878696) (lf 12416639129) (lf 12416639129)) (node (lf 5973401625) (lf 1157507576733286408) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 765686706262409224) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798350) (lf 7527046284777389129752) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325103) (lf 9150485875051465343020) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 1157518572252381198) (lf 8523604059) (lf 8523604059)) (node (lf 3440925) (lf 945832893065232396) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7453250302387237781643) (lf 3408225) (lf 909820588183601172) (lf 7453250302387237781643)) (node (lf 96218878664843) (lf 9297933718055750565916) (lf 96218878664843) (lf 96218878664843)) (node (lf 129206375243915) (lf 1135007170112225334) (lf 129206375243915) (lf 129206375243915)) (node (lf 1117020815994978472) (lf 1062938033081122842) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 936836693155217544) (lf 112163273293900) (lf 7748380198661611896868) (lf 936836693155217544)) (node (lf 7583703057) (lf 9297942726354516951070) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 112158642667596) (lf 7583965201) (lf 7583965201)) (node (lf 16980418773) (lf 141301337702468) (lf 16980418773) (lf 16980418773))) (node (node (lf 102815008792731) (lf 8043735258429244735504) (lf 945866977925742660) (lf 102815008792731)) (node (lf 94905178124558541550600218) (lf 9297996775047603634216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711884953) (lf 1044923633363648520) (lf 16711884953) (lf 16711884953)) (node (lf 14093889002892771967038) (lf 7748371176069194350600) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 1319071) (lf 7600869289869380583448) (lf 1319071) (lf 1319071)) (node (lf 1564833) (lf 1116987273641852972) (lf 1564833) (lf 1564833)) (node (lf 1056863) (lf 1157562552718147598) (lf 1056863) (lf 1056863)) (node (lf 3424553) (lf 1071934784021889038) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 1204359) (lf 3244331) (lf 693632412504244238) (lf 1204359)) (node (lf 29140078370853) (lf 7600878297068635340824) (lf 29140078370853) (lf 29140078370853)) (node (lf 1515681) (lf 7379517380278345973806) (lf 1515681) (lf 1515681)) (node (lf 1056857) (lf 90168610816020) (lf 1056857) (lf 1056857))) (node (node (lf 42334217707533) (lf 3539297) (lf 108856349327380) (lf 42334217707533)) (node (lf 837765199746654346) (lf 8043564128240474112028) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8634058123378647646346) (lf 9150485882748046737466) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846282987) (lf 1157562553523453978) (lf 16846282987) (lf 16846282987))) (node (node (lf 14161240211) (lf 138551552360572) (lf 7305676355290286866468) (lf 14161240211)) (node (lf 12483739828) (lf 6863008537417445982238) (lf 12483739828) (lf 12483739828)) (node (lf 14027399313) (lf 9298122896727891165262) (lf 14027399313) (lf 14027399313)) (node (lf 138555109966004) (lf 141303216980036) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 120407060603019) (lf 79173293834256) (lf 1044950569250865220) (lf 120407060603019)) (node (lf 138001394393243) (lf 7896107275837910876200) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072694811) (lf 1125988426656464904) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056881) (lf 7305658325498614562824) (lf 1056881) (lf 1056881)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 8560235084195285319694) (lf 9597689991)) (node (lf 161631833489447) (lf 8043681219631762702360) (lf 161631833489447) (lf 161631833489447)) (node (lf 179226167328839) (lf 918829989012013102) (lf 179226167328839) (lf 179226167328839)) (node (lf 1712289) (lf 127554154201108) (lf 1712289) (lf 1712289))) (node (node (lf 1171471) (lf 3457393) (lf 1044950569250865172) (lf 1171471)) (node (lf 95119232770189) (lf 7600959364060951412764) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472298815690) (lf 981886980865081402) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1639378441399271468) (lf 1157554857613033508) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 1252047979033067543) (lf 6862900443329807499280) (lf 8560181053094384680996) (lf 1252047979033067543)) (node (lf 31339772698647) (lf 7600977379558972555294) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762089264516544363790356) (lf 981902374967394390) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13872528070709319761976) (lf 1157554860163170378) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 51129237069845) (lf 6862900447727854010392) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094074925) (lf 9298122875837170237480) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029675162) (lf 1157518572118163468) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244303) (lf 891789696731086860) (lf 3244303) (lf 3244303)))) (node (node (node (lf 22541666230281) (lf 3457353) (lf 747682203089190932) (lf 22541666230281)) (node (lf 22542605918217) (lf 7896161310237346398232) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 1116988373153480750) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908967) (lf 891801246972297238) (lf 1908967) (lf 1908967))) (node (node (lf 113810124955787) (lf 3416479) (lf 9224119716864478986262) (lf 113810124955787)) (node (lf 61026049810471) (lf 1116978477951549468) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967755) (lf 927851481917931592) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438094895) (lf 1157552658723962918) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7896026202252887867526) (lf 8043555114444149587984) (lf 9224443983734231646244) (lf 7896026202252887867526)) (node (lf 1515577) (lf 1134993975972691998) (lf 1515577) (lf 1515577)) (node (lf 14967038163) (lf 88521021857818) (lf 14967038163) (lf 14967038163)) (node (lf 8255135803) (lf 1126030759531855982) (lf 8255135803) (lf 8255135803))) (node (node (lf 34636696870935) (lf 7379454317788934766616) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341815) (lf 9297942734051098345516) (lf 4228341815) (lf 4228341815)) (node (lf 14832853197) (lf 88520215658510) (lf 14832853197) (lf 14832853197)) (node (lf 3424537) (lf 8781388846397831544844) (lf 3424537) (lf 3424537)))) (node (node (node (lf 900812294652559497) (lf 3293523) (lf 1044925280483049492) (lf 900812294652559497)) (node (lf 1044936279962468516) (lf 711654510547943452) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663051) (lf 918834387998048310) (lf 1663051) (lf 1663051)) (node (lf 1621357445551554600) (lf 1157518573057687578) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 44531361882121) (lf 878288799225069596) (lf 9224119719063502241818) (lf 44531361882121)) (node (lf 1071961176664260774) (lf 8043555122140730982430) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8781587041621250719886) (lf 1117002667207360584) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129722695729) (lf 1062942981353209898) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269787) (lf 7600896307069098344464) (lf 1071950177185071146) (lf 1269787)) (node (lf 12416524441) (lf 7379508369780556333096) (lf 12416524441) (lf 12416524441)) (node (lf 5973286937) (lf 1157516372826439688) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672121417788) (lf 1044909887320129544) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 122606218043535) (lf 7379481339386699038744) (lf 122606218043535) (lf 122606218043535)) (node (lf 516157) (lf 918828889500385324) (lf 516157) (lf 516157)) (node (lf 8523604047) (lf 909815644944941070) (lf 8523604047) (lf 8523604047)) (node (lf 3408159) (lf 8781541968785162420236) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597587) (lf 3391789) (lf 7305649321597894688782) (lf 1597587)) (node (lf 125905692598437) (lf 9150404799263056248856) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 8043618181331607306286) (lf 1630403) (lf 1630403)) (node (lf 1827033) (lf 93469293232148) (lf 1827033) (lf 1827033))) (node (node (lf 95118293049483) (lf 3178861) (lf 129749620391956) (lf 95118293049483)) (node (lf 1053944579064422538) (lf 6862999529118679597084) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 42336231399437) (lf 9298077849736501100602) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250155) (lf 1157518573728776228) (lf 16846250155) (lf 16846250155))) (node (node (lf 46731190542357) (lf 7600743184681767469072) (lf 8707628904894762926116) (lf 46731190542357)) (node (lf 1482805) (lf 7527109338470707314718) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 9298140911126400680014) (lf 6107603027) (lf 6107603027)) (node (lf 16711999671) (lf 1157540566243360838) (lf 16711999671) (lf 16711999671))) (node (node (lf 120407194820747) (lf 6198808653873847435288) (lf 1062977062656868420) (lf 120407194820747)) (node (lf 138001528610987) (lf 9298059825442386935848) (lf 138001528610987) (lf 138001528610987)) (node (lf 104576584825608357357895706) (lf 88520081440780) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3219847) (lf 909801896486141960) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 738672804676943892) (lf 10134610055)) (node (lf 127005338443943) (lf 900803496814116888) (lf 127005338443943) (lf 127005338443943)) (node (lf 118210990497927) (lf 8043708253324154880046) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876163) (lf 130852689133588) (lf 1876163) (lf 1876163))) (node (node (lf 43433863667727) (lf 3252619) (lf 1126027458379579412) (lf 43433863667727)) (node (lf 103915460010125) (lf 8043699236229295472668) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 1116994970223247418) (lf 1695823) (lf 1695823)) (node (lf 139104127590605) (lf 1157562554194542628) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118207768879251) (lf 8043492064049366286352) (lf 7748542328248197529636) (lf 118207768879251)) (node (lf 12416639143) (lf 918821193858514974) (lf 12416639143) (lf 12416639143)) (node (lf 14564368595) (lf 1135024762298269782) (lf 14564368595) (lf 14564368595)) (node (lf 16712016057) (lf 1157552661676752978) (lf 16712016057) (lf 16712016057))) (node (node (lf 85835946946058649289785356) (lf 7822131139562495524888) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107757) (lf 981877086199955496) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 891801246301208588) (lf 1810525) (lf 1810525)) (node (lf 3440913) (lf 1062926485121302540) (lf 3440913) (lf 3440913)))) (node (node (node (lf 92918464454791) (lf 3244363) (lf 909811792090447892) (lf 92918464454791)) (node (lf 57727112224777) (lf 981868290106933272) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 1116988373556199470) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 1157552657650221078) (lf 16040911047) (lf 16040911047))) (node (node (lf 113811198828687) (lf 3539325) (lf 945838390623371286) (lf 113811198828687)) (node (lf 61026049777679) (lf 6641584558137745408030) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967695) (lf 8043744296414825070664) (lf 131405666967695) (lf 131405666967695)) (node (lf 131407411798191) (lf 1125991177113255974) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 13745439023113) (lf 7379481334988652527632) (lf 945847186716393510) (lf 13745439023113)) (node (lf 3825639449) (lf 8043555127638289121320) (lf 3825639449) (lf 3825639449)) (node (lf 14430134423) (lf 725156514947497992) (lf 14430134423) (lf 14430134423)) (node (lf 138004481663163) (lf 630578719186059272) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 52231030431771) (lf 7895963151853741735960) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228309039) (lf 8043618180232095678508) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 725164211931660302) (lf 16980353237) (lf 16980353237)) (node (lf 3195163) (lf 7748380185467472363532) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13624254603) (lf 3359063) (lf 765703198936973332) (lf 13624254603)) (node (lf 32438747504683) (lf 6862945485923151052828) (lf 32438747504683) (lf 32438747504683)) (node (lf 181425459003467) (lf 963870384271835190) (lf 181425459003467) (lf 181425459003467)) (node (lf 128108474212521) (lf 1157533966220705818) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 82209907429036952849072136) (lf 981891931754414110) (lf 945840589646626842) (lf 82209907429036952849072136)) (node (lf 3288719377) (lf 6862972508620426952734) (lf 3288719377) (lf 3288719377)) (node (lf 5436465225) (lf 9298086866831360507980) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279994892218925104) (lf 1125993376136511530) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 50031738740763) (lf 7600959357463881646096) (lf 8707755008982864412714) (lf 50031738740763)) (node (lf 33539064422427) (lf 9150404808059149271080) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885015) (lf 141296371531784) (lf 16711885015) (lf 16711885015)) (node (lf 16980598973) (lf 675614715459846152) (lf 16980598973) (lf 16980598973))) (node (node (lf 8191210140627843104910) (lf 7895990173451506008088) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 499761) (lf 8043708252224643252268) (lf 499761) (lf 499761)) (node (lf 14967070927) (lf 1044923633766301710) (lf 14967070927) (lf 14967070927)) (node (lf 3195173) (lf 765690004797292558) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 303113) (lf 3391797) (lf 9224110705267177717774) (lf 303113)) (node (lf 125355869667493) (lf 7600896311467144855576) (lf 125355869667493) (lf 125355869667493)) (node (lf 5167980613) (lf 837765196658720814) (lf 5167980613) (lf 5167980613)) (node (lf 1810649) (lf 8657600532) (lf 1810649) (lf 1810649))) (node (node (lf 112710479126669) (lf 3211631) (lf 945864778902454292) (lf 112710479126669)) (node (lf 59926403964941) (lf 7379535384781250838556) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344237589254090412032012) (lf 9150512904345811009594) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930637) (lf 1157533966891794468) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3557007381) (lf 6420169578360718196752) (lf 909817289648930852) (lf 3557007381)) (node (lf 12416622757) (lf 837756399626174494) (lf 12416622757) (lf 12416622757)) (node (lf 120410819158163) (lf 113258154295374) (lf 120410819158163) (lf 120410819158163)) (node (lf 16644882614) (lf 1071965573770756166) (lf 16644882614) (lf 16644882614))) (node (node (lf 8043492070650799079562) (lf 7526974227183351070744) (lf 1126030756914511940) (lf 8043492070650799079562)) (node (lf 16845856923) (lf 918826691416653864) (lf 16845856923) (lf 16845856923)) (node (lf 122610245066955) (lf 1157507577001721868) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 1071931485487398920) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 891795194289242132) (lf 13355901063)) (node (lf 127005875298439) (lf 918817895323631640) (lf 127005875298439) (lf 127005875298439)) (node (lf 8486430125394151096454) (lf 927837189206294574) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128658297356482) (lf 1157509776696098838) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 96216999387275) (lf 3449251) (lf 6125057705276382412822) (lf 96216999387275)) (node (lf 1062952877763674252) (lf 927827292662120476) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028197556295) (lf 1116994970625966138) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135037413930598572) (lf 141298384797734) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 118209782161559) (lf 7527028265980833103888) (lf 9224281854147646013476) (lf 118209782161559)) (node (lf 12819292327) (lf 8043735266125826129950) (lf 12819292327) (lf 12819292327)) (node (lf 48934106587207) (lf 9298276025712291807322) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827377979483) (lf 1157562557281550418) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 85837127663781805736230924) (lf 9150296712871999160344) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107357) (lf 9298275998224501112872) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 945844441829752844) (lf 6241869853) (lf 6241869853)) (node (lf 3162391) (lf 6051225687487578062860) (lf 3162391) (lf 3162391)))) (node (node (node (lf 92919001391241) (lf 3375437) (lf 1071941381091704852) (lf 92919001391241)) (node (lf 92919941079177) (lf 6346391615862070296604) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125705) (lf 918833288486420532) (lf 119310502125705) (lf 119310502125705)) (node (lf 15503777959) (lf 1157555956185153558) (lf 15503777959) (lf 15503777959))) (node (node (lf 7600842271574581174410) (lf 3506559) (lf 1125982378402545686) (lf 7600842271574581174410)) (node (lf 105015105904783) (lf 7527028273677414498334) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439694991) (lf 963880279876485192) (lf 122609439694991) (lf 122609439694991)) (node (lf 1076488969238724782) (lf 891806195512819754) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 84628054252200188107194376) (lf 8043564121643404345360) (lf 7748542329347709157414) (lf 84628054252200188107194376)) (node (lf 8120639513) (lf 7379481348182792060968) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 88519813005320) (lf 1777753) (lf 1777753)) (node (lf 1135045110511911098) (lf 639585918440816648) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 86440483642843358226989070) (lf 9297915701458217795608) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8523341871) (lf 7527172396562072010796) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 747686058359308302) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 7748398199865981878284) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11476885643) (lf 3539291) (lf 1125991174495322132) (lf 11476885643)) (node (lf 163831125213227) (lf 6862963500321660567580) (lf 163831125213227) (lf 163831125213227)) (node (lf 113813212455051) (lf 1116992771199991862) (lf 113813212455051) (lf 113813212455051)) (node (lf 1049465172316979368) (lf 1157540563290570778) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114908697043081) (lf 981891933633462330) (lf 747687702660694052) (lf 114908697043081)) (node (lf 7583703085) (lf 8043564129339985739806) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 9298140910026889052236) (lf 7583965261) (lf 7583965261)) (node (lf 16980582581) (lf 111061479538756) (lf 16980582581) (lf 16980582581))) (node (node (lf 1270064576834289691) (lf 9298077826646756917264) (lf 945864778902454340) (lf 1270064576834289691)) (node (lf 11584834534455803985946) (lf 8043618178033072422952) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14564368537) (lf 1157536164036034568) (lf 14564368537) (lf 14564368537)) (node (lf 14093889002893577404478) (lf 738665110243147784) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 270365) (lf 783709906502271000) (lf 270365) (lf 270365)) (node (lf 96718788214909369626001440) (lf 981879284283686956) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14966972575) (lf 1071945231530573838) (lf 14966972575) (lf 14966972575)) (node (lf 3260711) (lf 945833992576466958) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 565261) (lf 3391803) (lf 909805195021025294) (lf 565261)) (node (lf 30239724216359) (lf 7527172385566955733016) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 9150485876150976970798) (lf 1630279) (lf 1630279)) (node (lf 1777873) (lf 111061479538708) (lf 1777873) (lf 1777873))) (node (node (lf 918820095555379338) (lf 3342703) (lf 1044946171204288532) (lf 918820095555379338)) (node (lf 90671650296583557193433100) (lf 837755300114546716) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121509793849485) (lf 8043744288718243676218) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639378441600868428) (lf 945846092506480676) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 47832447000599) (lf 7600761199080276983824) (lf 1071946878650187812) (lf 47832447000599)) (node (lf 1482917) (lf 7527172388865490616350) (lf 1482917) (lf 1482917)) (node (lf 981902380672499858) (lf 116556689178708) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 15436791990) (lf 1157540566511796298) (lf 15436791990) (lf 15436791990))) (node (node (lf 8043618172539877081226) (lf 6346391613663047041048) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094124085) (lf 9298086847040151207976) (lf 4094124085) (lf 4094124085)) (node (lf 138003407855771) (lf 1157515273583230988) (lf 138003407855771) (lf 138003407855771)) (node (lf 3514795) (lf 8781289767206029213708) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1677860873) (lf 3260743) (lf 1062931982679457812) (lf 1677860873)) (node (lf 1035927981531652230) (lf 927825093638864920) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120453701) (lf 963865986225324078) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941733) (lf 765700457405693974) (lf 1941733) (lf 1941733))) (node (node (lf 113809185431687) (lf 3187075) (lf 7748371183765775745046) (lf 113809185431687)) (node (lf 26941189349391) (lf 9298140883638609985564) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028197523471) (lf 9150503904843137646664) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 1157536166049300518) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145159) (lf 6862963493724590800912) (lf 9224317882944665042980) (lf 118209782145159)) (node (lf 1499303) (lf 9298140884738121613342) (lf 1499303) (lf 1499303)) (node (lf 47834326425623) (lf 136347898544240) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727731871803) (lf 1157562558757945448) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8117414157133615939724) (lf 6420223625954293252120) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12684992669) (lf 7527055302971760164908) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 1071945231396356108) (lf 8389369933) (lf 8389369933)) (node (lf 3293463) (lf 7453223273088327909388) (lf 3293463) (lf 3293463)))) (node (node (node (lf 756688309946753158) (lf 3539279) (lf 90164517175316) (lf 756688309946753158)) (node (lf 101716168319113) (lf 7526983236581629083676) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044953874766045382) (lf 8043618185729653817398) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 62129453998121) (lf 1157515274522755098) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9346855575561) (lf 878297595049787416) (lf 8560027925209495666714) (lf 9346855575561)) (node (lf 131404458746023) (lf 9150341752166807830558) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532684431) (lf 1117002666804641864) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 945849391041364010) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 972865490711134344) (lf 8043591143241168617488) (lf 891806189405896746) (lf 972865490711134344)) (node (lf 16711622839) (lf 783718701655769128) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 725164211529007112) (lf 5973385289) (lf 5973385289)) (node (lf 68727732019261) (lf 74771354255368) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 86441664369572614550765582) (lf 7600833261072361553944) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325087) (lf 9298059827641410191404) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 88520216051726) (lf 6376087583) (lf 6376087583)) (node (lf 3473693) (lf 1044912086343778316) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1155085) (lf 3440993) (lf 945849385739436052) (lf 1155085)) (node (lf 102815948431499) (lf 774704906270769180) (lf 102815948431499) (lf 102815948431499)) (node (lf 129207314800843) (lf 7527172404258653405242) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040960235) (lf 1157554856941944858) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403111059) (lf 119859854688346) (lf 8560036937906308562980) (lf 10403111059)) (node (lf 12550856885) (lf 783713205037154334) (lf 12550856885) (lf 12550856885)) (node (lf 14027448525) (lf 9298276018015710412876) (lf 14027448525) (lf 14027448525)) (node (lf 16980418741) (lf 127554154201156) (lf 16980418741) (lf 16980418741))) (node (node (lf 120407194837147) (lf 8043744265628499492880) (lf 1044946171204288580) (lf 120407194837147)) (node (lf 12685107371) (lf 837761898123837480) (lf 12685107371) (lf 12685107371)) (node (lf 1794139) (lf 1157552656710696968) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 8560027915313891016712) (lf 2105473) (lf 2105473))) (node (node (lf 1319069) (lf 7896017195049270280216) (lf 1319069) (lf 1319069)) (node (lf 2105535) (lf 1135001672419770412) (lf 2105535) (lf 2105535)) (node (lf 761945) (lf 88520752545812) (lf 761945) (lf 761945)) (node (lf 3457321) (lf 1125977980355641358) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 1597575) (lf 3260715) (lf 6125057700878335901710) (lf 1597575)) (node (lf 3020234789) (lf 7822239225953552613400) (lf 3020234789) (lf 3020234789)) (node (lf 2105529) (lf 7379535394676855488558) (lf 2105529) (lf 2105529)) (node (lf 729121) (lf 141298250317844) (lf 729121) (lf 729121))) (node (node (lf 42334217805837) (lf 3178857) (lf 111055641018388) (lf 42334217805837)) (node (lf 1053944579064430763) (lf 783712104586002460) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8634058124478159274122) (lf 900822188511789114) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 747687708901818404) (lf 16040943819) (lf 16040943819))) (node (node (lf 1728659) (lf 6346364587667236257808) (lf 7453250307880231714852) (lf 1728659)) (node (lf 12215287954) (lf 7379517371482252951582) (lf 12215287954) (lf 12215287954)) (node (lf 1728595) (lf 963883578411368526) (lf 1728595) (lf 1728595)) (node (lf 138555109834932) (lf 141304022384708) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 120409073885339) (lf 9298275985030361579536) (lf 1062964968028782660) (lf 120409073885339)) (node (lf 12819325099) (lf 8043681228427855724584) (lf 12819325099) (lf 12819325099)) (node (lf 67626072629275) (lf 1157562552315494408) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105597) (lf 765686708007419912) (lf 2105597) (lf 2105597)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 8707809036785230168078) (lf 10134560903)) (node (lf 161631833538599) (lf 900803495874592792) (lf 161631833538599) (lf 161631833538599)) (node (lf 118211393167559) (lf 9298077843139431333934) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445732885817342951584) (lf 141302814277652) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 25840603766799) (lf 3482023) (lf 1062964968028782612) (lf 25840603766799)) (node (lf 130303739125925) (lf 8043681221830785957916) (lf 130303739125925) (lf 130303739125925)) (node (lf 990906280989769868) (lf 9150566947541339553850) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139104127639757) (lf 1071946882073083940) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1252047979033116695) (lf 7379409277394614468624) (lf 8707755005684329529380) (lf 1252047979033116695)) (node (lf 34638307581975) (lf 8043699237328807100446) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544200349672429731860) (lf 1117010363386036310) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2040041) (lf 1071967772794011722) (lf 2040041) (lf 2040041))) (node (node (lf 33537051025421) (lf 7379409281792660979736) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094074909) (lf 981877085260431400) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956933029609626) (lf 88520081833996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293455) (lf 909804095509004300) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40133852274697) (lf 3490121) (lf 765696601867108372) (lf 40133852274697)) (node (lf 57727112241189) (lf 8043744270026546003992) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 1135002771931398190) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 1157533965952270358) (lf 15638257863) (lf 15638257863))) (node (node (lf 113811198697611) (lf 3441021) (lf 765694404588814358) (lf 113811198697611)) (node (lf 61026049810447) (lf 1134992876461064220) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858300559) (lf 9150512912042392404040) (lf 114912858300559) (lf 114912858300559)) (node (lf 1648386740367253550) (lf 1157554857747251238) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 7896026205551489900678) (lf 9297933711458680799248) (lf 765703200681836582) (lf 7896026205551489900678)) (node (lf 3825655861) (lf 6420241649148895789096) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631447) (lf 91270270689318) (lf 122609976631447) (lf 122609976631447)) (node (lf 139105067163867) (lf 1157562559160598638) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 52228882915351) (lf 7527028270378879615000) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341807) (lf 783720901618548780) (lf 4228341807) (lf 4228341807)) (node (lf 16980353243) (lf 141296773791758) (lf 16980353243) (lf 16980353243)) (node (lf 3490073) (lf 9224110704167666089996) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9597722763) (lf 3391829) (lf 1062939679260966932) (lf 9597722763)) (node (lf 1044936279962468488) (lf 9150296715071022415900) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 50033081294923) (lf 927841587252805686) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361843598065704) (lf 88521021358106) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 82208726765350394861289480) (lf 981891931620196380) (lf 765696603612069914) (lf 82208726765350394861289480)) (node (lf 1071952929991475342) (lf 774706004842872862) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8781650092566125297806) (lf 1135017065716875336) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991999184944) (lf 1157554858015686698) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 32437673631771) (lf 8043618164838932889616) (lf 1125993373518823466) (lf 32437673631771)) (node (lf 16711622825) (lf 7379517376979811090472) (lf 16711622825) (lf 16711622825)) (node (lf 8120901657) (lf 765700456466169864) (lf 8120901657) (lf 8120901657)) (node (lf 14020102025498287898684) (lf 1062924286098046984) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 7010483411371519295630) (lf 7527055291976643887128) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 516153) (lf 9150503889449974857772) (lf 516153) (lf 516153)) (node (lf 6375989279) (lf 1157536164438687758) (lf 6375989279) (lf 6375989279)) (node (lf 3473695) (lf 8560235083095773691916) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 106662426919046) (lf 3440941) (lf 7453223274187839537166) (lf 106662426919046)) (node (lf 125906229469349) (lf 819738703521300504) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663171) (lf 837765195719196718) (lf 1663171) (lf 1663171)) (node (lf 1827025) (lf 141298653020180) (lf 1827025) (lf 1827025))) (node (node (lf 112710479093899) (lf 3195245) (lf 130849266237460) (lf 112710479093899)) (node (lf 1417261) (lf 8043591149838238384156) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 918836587021303866) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 90170758561828) (lf 15772246187) (lf 15772246187))) (node (node (lf 3556974613) (lf 8043465042451602014224) (lf 8781415881189735350308) (lf 3556974613)) (node (lf 11363464596172608667668) (lf 7822257243650597011486) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1522266157846528083) (lf 981897976920883278) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16711868599) (lf 1044943976006484038) (lf 16711868599) (lf 16711868599))) (node (node (lf 120409073901723) (lf 6420169582758764707864) (lf 1071984262045827140) (lf 120409073901723)) (node (lf 138001528610971) (lf 900812292907139112) (lf 138001528610971) (lf 138001528610971)) (node (lf 121510733439179) (lf 76974471151628) (lf 121510733439179) (lf 121510733439179)) (node (lf 3252619) (lf 945830694041976840) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 747680004065902612) (lf 11208351879)) (node (lf 100616656707719) (lf 7600977376260437671960) (lf 100616656707719) (lf 100616656707719)) (node (lf 127007083520135) (lf 927837188266770478) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925351) (lf 141303216979988) (lf 1925351) (lf 1925351))) (node (node (lf 1215997190170869775) (lf 3375481) (lf 1071986461069115412) (lf 1215997190170869775)) (node (lf 130303739076749) (lf 9298077833243826683932) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523139655) (lf 1135009369001164858) (lf 44535523139655) (lf 44535523139655)) (node (lf 130307497500845) (lf 765703206922960934) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118208171548823) (lf 711647914417700880) (lf 8560199067492894195748) (lf 118208171548823)) (node (lf 12416639127) (lf 8043708244528061857822) (lf 12416639127) (lf 12416639127)) (node (lf 14832804051) (lf 1117012562409291866) (lf 14832804051) (lf 14832804051)) (node (lf 16711884985) (lf 1062964971585765458) (lf 16711884985) (lf 16711884985))) (node (node (lf 85837127537679366701088780) (lf 7895918115857467949080) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107741) (lf 1116985074618597416) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 1157533965281181708) (lf 6241869909) (lf 6241869909)) (node (lf 3457297) (lf 1125976880844013580) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110510650499207) (lf 3260747) (lf 945840589646282772) (lf 110510650499207)) (node (lf 89464347826477860678582280) (lf 83571340345368) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135754527527676485861384) (lf 1135002772065714222) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 1062938032812687382) (lf 16040911015) (lf 16040911015))) (node (node (lf 6420178585566483398790) (lf 3359103) (lf 1044917583901917206) (lf 6420178585566483398790)) (node (lf 105015105904807) (lf 6715371534432717832222) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609439695047) (lf 963880278936961096) (lf 122609439695047) (lf 122609439695047)) (node (lf 131407143362735) (lf 1157562554328760358) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 48929945346057) (lf 7527055287578597376016) (lf 1044926379994939430) (lf 48929945346057)) (node (lf 8120639541) (lf 774711502401011752) (lf 8120639541) (lf 8120639541)) (node (lf 14967038151) (lf 1157502079175065608) (lf 14967038151) (lf 14967038151)) (node (lf 138555311341786) (lf 7748263089678137262088) (lf 138555311341786) (lf 138555311341786))) (node (node (lf 34636696838159) (lf 8043537104443686584344) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309023) (lf 837764096207568940) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 1157509776159227918) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 9224119711366920847372) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10403045515) (lf 3359067) (lf 91264028819476) (lf 10403045515)) (node (lf 1342104577880981547) (lf 7379454319987958022172) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 181425459019851) (lf 981884781841825846) (lf 181425459019851) (lf 181425459019851)) (node (lf 136904835670185) (lf 909815645750247450) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82209907429036952849055752) (lf 878297596391964716) (lf 1062934181703090202) (lf 82209907429036952849055752)) (node (lf 7583703087) (lf 7379481342685233922078) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 927853681880711244) (lf 7583965263) (lf 7583965263)) (node (lf 1007699) (lf 1157562554597195818) (lf 1007699) (lf 1007699))) (node (node (lf 1270046982769180699) (lf 9150485859658302554128) (lf 7748542331546732412970) (lf 1270046982769180699)) (node (lf 67624059232299) (lf 819747499614322728) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564384921) (lf 891801246032773128) (lf 14564384921) (lf 14564384921)) (node (lf 16980484285) (lf 693629113969360904) (lf 16980484285) (lf 16980484285))) (node (node (lf 8191210140627843072142) (lf 8043564126041450856472) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1056829) (lf 927836088755142700) (lf 1056829) (lf 1056829)) (node (lf 14967070879) (lf 1157552657113350158) (lf 14967070879) (lf 14967070879)) (node (lf 3162407) (lf 78069889138702) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 565257) (lf 3424565) (lf 747675608032788494) (lf 565257)) (node (lf 125356406538405) (lf 7896044216647034552344) (lf 125356406538405) (lf 125356406538405)) (node (lf 5704851525) (lf 7600959373956556062766) (lf 5704851525) (lf 5704851525)) (node (lf 1810641) (lf 17247535124) (lf 1810641) (lf 1810641))) (node (node (lf 112711552868493) (lf 3244399) (lf 1071965570347876372) (lf 112711552868493)) (node (lf 59926672416805) (lf 7527109337371195686940) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947084) (lf 9298086856935755857978) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 909817295487451172) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237015) (lf 6641530507245635469328) (lf 945846087204765732) (lf 1237015)) (node (lf 1515701) (lf 9150422816960100646942) (lf 1515701) (lf 1515701)) (node (lf 120410953375891) (lf 9298276019115222040654) (lf 120410953375891) (lf 120410953375891)) (node (lf 16644751542) (lf 1157555959406379078) (lf 16644751542) (lf 16644751542))) (node (node (lf 8043618172539944263826) (lf 7600761203478323494936) (lf 7748542346939895201862) (lf 8043618172539944263826)) (node (lf 138001260044443) (lf 8043708250025619996712) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003676356811) (lf 725164211797442572) (lf 138003676356811) (lf 138003676356811)) (node (lf 3416479) (lf 1125974681821151240) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 909809593067159572) (lf 13356032135)) (node (lf 1035927981531660455) (lf 7822347312344609701912) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8486466154191170060422) (lf 963865985285799982) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 738678859641421846) (lf 15906709733) (lf 15906709733))) (node (node (lf 113809185431691) (lf 3473785) (lf 738672806824542230) (lf 113809185431691)) (node (lf 1062952877763625100) (lf 8043735265026314502172) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 43435743043599) (lf 1135009369135480890) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135037413930401964) (lf 891803996489564198) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 100615985488019) (lf 756683909751963664) (lf 8560235096289913225252) (lf 100615985488019)) (node (lf 12819292311) (lf 8043744273325080887326) (lf 12819292311) (lf 12819292311)) (node (lf 48934106587159) (lf 1117012562812010586) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827377979451) (lf 1157554862176436328) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 103914386186381) (lf 9297870665461944008728) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058221) (lf 1116985075021316136) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 1157540562351046668) (lf 6241820749) (lf 6241820749)) (node (lf 3211543) (lf 6272631652368769122316) (lf 3211543) (lf 3211543)))) (node (node (node (lf 110511187435657) (lf 3391821) (lf 1125984577425457172) (lf 110511187435657)) (node (lf 128104447402149) (lf 6420178592157042720796) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 981883683269722164) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 1125988427595989014) (lf 1908841) (lf 1908841))) (node (node (lf 7600842271574581174406) (lf 3539327) (lf 6125057707475405668378) (lf 7600842271574581174406)) (node (lf 131404458746027) (lf 7600815249972386922526) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405532717199) (lf 981894677446475848) (lf 131405532717199) (lf 131405532717199)) (node (lf 131407344681134) (lf 1157533967294447658) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 101715094462601) (lf 783705507516235792) (lf 9224281855247157641254) (lf 101715094462601)) (node (lf 12416639157) (lf 7600842277067709333544) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 141296371138568) (lf 5973401685) (lf 5973401685)) (node (lf 1135045110511911098) (lf 693629111150739464) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 86441664234464075638292494) (lf 756688308737998872) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8523341855) (lf 8043681230626878980140) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 1157516373229092878) (lf 6376087639) (lf 6376087639)) (node (lf 3375389) (lf 891789696731480076) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13624369291) (lf 3318163) (lf 93463052107796) (lf 13624369291)) (node (lf 163831125229611) (lf 7527046286976412385308) (lf 163831125229611) (lf 163831125229611)) (node (lf 129207314784459) (lf 100064014762038) (lf 129207314784459) (lf 129207314784459)) (node (lf 9150634525732254580904) (lf 1044923634571608090) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 936836693155233932) (lf 107214866989114) (lf 7305658340891777351716) (lf 936836693155233932)) (node (lf 3288670225) (lf 783713204097630238) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 981896877409255500) (lf 7583965257) (lf 7583965257)) (node (lf 16711983285) (lf 141300800766020) (lf 16711983285) (lf 16711983285))) (node (node (lf 87421711769747) (lf 918813497277120528) (lf 1071965570347876420) (lf 87421711769747)) (node (lf 11585104751533025091626) (lf 837761897184313384) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16711885001) (lf 945844441561317384) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002893577273406) (lf 7305649318299359805448) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 270361) (lf 6715425574329711493144) (lf 270361) (lf 270361)) (node (lf 1564861) (lf 9298140892434703007788) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 1157555955648282638) (lf 778333) (lf 778333)) (node (lf 3309863) (lf 1044913185855012878) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 303125) (lf 3350935) (lf 945833992576860174) (lf 303125)) (node (lf 1324087980348211239) (lf 7600959361861928157208) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 47834058006599) (lf 900815591442022446) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105561) (lf 141300800765972) (lf 2105561) (lf 2105561))) (node (node (lf 918828891648401546) (lf 3375473) (lf 1062960569982205972) (lf 918828891648401546)) (node (lf 90673421238057828838834188) (lf 9150422815860589019164) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886871693) (lf 963872582355566650) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639378441600868396) (lf 1157540563961659428) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 47832447049751) (lf 8043483056850111528976) (lf 1125990074983940132) (lf 47832447049751)) (node (lf 12416622757) (lf 7600959365160463040542) (lf 12416622757) (lf 12416622757)) (node (lf 1744981) (lf 9298276022413756923988) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 1044946175029739594) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 6420178589958019465240) (lf 1286173) (lf 1286173)) (node (lf 4094124077) (lf 8043744278822639026216) (lf 4094124077) (lf 4094124077)) (node (lf 138003407790235) (lf 747686058225090572) (lf 138003407790235) (lf 138003407790235)) (node (lf 3547567) (lf 675616911396077580) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2751602697) (lf 3293511) (lf 1071939182068416532) (lf 2751602697)) (node (lf 1384489) (lf 9150512885654113337368) (lf 1384489) (lf 1384489)) (node (lf 48933166964805) (lf 981880383795314734) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676901) (lf 1157518572789252118) (lf 15906676901) (lf 15906676901))) (node (node (lf 113810124972175) (lf 3219847) (lf 8560027923010472411158) (lf 113810124972175)) (node (lf 61026184060967) (lf 981870489130188828) (lf 61026184060967) (lf 61026184060967)) (node (lf 61029271330831) (lf 9298077857433082495048) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826572574799) (lf 945847192018108454) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6715326495144419672198) (lf 7527046280379342618640) (lf 8781695104366632828964) (lf 6715326495144419672198)) (node (lf 1499287) (lf 981871588641816606) (lf 1499287) (lf 1499287)) (node (lf 12617996333166656897094) (lf 138546921832560) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 8523833435) (lf 1157555961956515948) (lf 8523833435) (lf 8523833435))) (node (node (lf 990895282853224588) (lf 6641584554839210524696) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16980091053) (lf 7600842279266732589100) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 1157555955514064908) (lf 6241755165) (lf 6241755165)) (node (lf 3326231) (lf 7748371178268217606156) (lf 3326231) (lf 3326231)))) (node (node (node (lf 900803498022609030) (lf 3195219) (lf 891802890870751252) (lf 900803498022609030)) (node (lf 128104447385737) (lf 7600770212876601507868) (lf 128104447385737) (lf 128104447385737)) (node (lf 972891882211819656) (lf 900819988549009462) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66527500509225) (lf 747686059164614682) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 26939175854093) (lf 878300893584719896) (lf 9224110711864247484442) (lf 26939175854093)) (node (lf 131403384938639) (lf 6420241643651337650206) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491791) (lf 1135017065582559304) (lf 131406606491791) (lf 131406606491791)) (node (lf 62129856946257) (lf 1157540564364312618) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 972878685320454294) (lf 7379517363785671557136) (lf 909820588183814186) (lf 972878685320454294)) (node (lf 12416622761) (lf 9150368779262130241576) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 738678858701897736) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025499227553884) (lf 891787497707831304) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 87421577519247) (lf 6641611576436974796824) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819292335) (lf 900814491930394668) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 141296774184974) (lf 6376054863) (lf 6376054863)) (node (lf 3490077) (lf 1062926485121695756) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1946296333) (lf 3473761) (lf 1044928579017981972) (lf 1946296333)) (node (lf 129205167038635) (lf 6862972507520915324956) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410416439435) (lf 7600959380553625829434) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846266603) (lf 1071945232335880218) (lf 16846266603) (lf 16846266603))) (node (node (lf 1237139) (lf 138551552344176) (lf 8707610890496253411364) (lf 1237139)) (node (lf 12282405011) (lf 6862999530218191224862) (lf 12282405011) (lf 12282405011)) (node (lf 14027448521) (lf 1117004866230616140) (lf 14027448521) (lf 14027448521)) (node (lf 16980287669) (lf 141302814277700) (lf 16980287669) (lf 16980287669))) (node (node (lf 102814874558611) (lf 981863891120898064) (lf 1062960569982206020) (lf 102814874558611)) (node (lf 12685107355) (lf 7527172394363048755240) (lf 12685107355) (lf 12685107355)) (node (lf 67626206978075) (lf 1157554855733985288) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056895) (lf 8781388844198808289288) (lf 1056895) (lf 1056895))) (node (node (lf 1319065) (lf 8043591147639215128600) (lf 1319065) (lf 1319065)) (node (lf 1548473) (lf 94566456623148) (lf 1548473) (lf 1548473)) (node (lf 761937) (lf 88521021014036) (lf 761937) (lf 761937)) (node (lf 3506473) (lf 6051207674188580175886) (lf 3506473) (lf 3506473)))))) (node (node (node (node (node (lf 1204363) (lf 3309867) (lf 6272631653468280750094) (lf 1204363)) (node (lf 1315079681447624741) (lf 7896026202248525037592) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105505) (lf 7527109347266800336942) (lf 2105505) (lf 2105505)) (node (lf 106390194915959185433296928) (lf 91270269943828) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 95117487743115) (lf 3211625) (lf 115454224400404) (lf 95117487743115)) (node (lf 1053937981860438154) (lf 9297942725255005323292) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1679437) (lf 8043699252721969889338) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 1157516374705487908) (lf 16040943787) (lf 16040943787))) (node (node (lf 1946361877) (lf 6420151563962208682000) (lf 7748398213060121411620) (lf 1946361877)) (node (lf 12483723410) (lf 8043600158137004769310) (lf 12483723410) (lf 12483723410)) (node (lf 50033618231379) (lf 981897975981359182) (lf 50033618231379) (lf 50033618231379)) (node (lf 136354744402100) (lf 909835987185123398) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 120407194820755) (lf 1134986279391297552) (lf 1071972167417741380) (lf 120407194820755)) (node (lf 12819325083) (lf 900812291967615016) (lf 12819325083) (lf 12819325083)) (node (lf 104576584825608357357961290) (lf 725157614727577612) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105593) (lf 7748398197666958622728) (lf 2105593) (lf 2105593)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 8781596013080202592270) (lf 11208302727)) (node (lf 100617059377319) (lf 9150485864056349065240) (lf 100617059377319) (lf 100617059377319)) (node (lf 127007486189767) (lf 918829989951537198) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892581) (lf 129753177489428) (lf 1892581) (lf 1892581))) (node (node (lf 43432789811215) (lf 3506545) (lf 1071972167417741332) (lf 43432789811215)) (node (lf 103915460059277) (lf 9150485866255372320796) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898132620) (lf 9298140900131284402234) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639725) (lf 1157555957124677668) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 87421443301523) (lf 7526983229984559317008) (lf 8781541981979301953572) (lf 87421443301523)) (node (lf 11437260579666835849238) (lf 918821192918990878) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 12544200348022960848916) (lf 117656200806486) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2040025) (lf 1157555959674814538) (lf 2040025) (lf 2040025))) (node (node (lf 51129237069837) (lf 7526983234382605828120) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107765) (lf 9150566937645734903848) (lf 8389107765) (lf 8389107765)) (node (lf 9224362949183415074970) (lf 76974471544844) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375377) (lf 945832893064839180) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40134926016521) (lf 3162443) (lf 84666958954516) (lf 40134926016521)) (node (lf 57727649128487) (lf 9150548914451132366872) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 95665968250926) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 909815645481811990) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124955783) (lf 3473789) (lf 891795194289618966) (lf 113810124955783)) (node (lf 34637770711055) (lf 6346436652957855711262) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967751) (lf 9298086864632337252424) (lf 131405666967751) (lf 131405666967751)) (node (lf 1648379043718479918) (lf 1071947981584711718) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7896026205551422750854) (lf 774698309201002512) (lf 7305676356389798494246) (lf 7896026205551422750854)) (node (lf 3825655833) (lf 7379472340983537303592) (lf 3825655833) (lf 3825655833)) (node (lf 14430134471) (lf 141303082745889) (lf 14430134471) (lf 14430134471)) (node (lf 139105067163835) (lf 630578715964833800) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 34636696870927) (lf 7600815246673852039192) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341791) (lf 819749698637578284) (lf 4228341791) (lf 4228341791)) (node (lf 14832853149) (lf 725162012908371982) (lf 14832853149) (lf 14832853149)) (node (lf 3522841) (lf 747674508521160716) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10403029131) (lf 3424597) (lf 1071946878649925652) (lf 10403029131)) (node (lf 1044936279962452104) (lf 9297870667660967264284) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1486237360290627659) (lf 954863185017077814) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 128108608430249) (lf 141297579491354) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 82209907356971112272592904) (lf 878294296917508126) (lf 891797393312874522) (lf 82209907356971112272592904)) (node (lf 1071961176664260750) (lf 774706005782396958) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8781650092566125265038) (lf 8043708269816829296716) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991998988336) (lf 1071950180607967274) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 50029859676187) (lf 9297996761853464100880) (lf 7453376411968333201450) (lf 50029859676187)) (node (lf 16711622809) (lf 8043600163634562908200) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 1157518571849728008) (lf 14564384981) (lf 14564384981)) (node (lf 16980599021) (lf 1125974681820758024) (lf 16980599021) (lf 16980599021))) (node (node (lf 8191075032088930599054) (lf 7600842268271616311320) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 516145) (lf 9298077842039919706156) (lf 516145) (lf 516145)) (node (lf 8523603999) (lf 945844441963970574) (lf 8523603999) (lf 8523603999)) (node (lf 3490079) (lf 738668406630416398) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 106505) (lf 3457325) (lf 7748371179367729233934) (lf 106505)) (node (lf 125906229502117) (lf 7379535382582227583000) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 9150422825756193669166) (lf 1728707) (lf 1728707)) (node (lf 2105567) (lf 4563673108) (lf 2105567) (lf 2105567))) (node (node (lf 112711552835723) (lf 3309933) (lf 137447141310484) (lf 112711552835723)) (node (lf 24741897609229) (lf 6863008536317934354460) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 8043708259921224646714) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 141298250580004) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5704458261) (lf 5829873768000938803216) (lf 9224137738959569895460) (lf 5704458261)) (node (lf 1387141674337476628) (lf 7896044219945569435678) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 120410953392339) (lf 1117005965339525198) (lf 120410953392339) (lf 120410953392339)) (node (lf 15503909047) (lf 1157552660871446598) (lf 15503909047) (lf 15503909047))) (node (node (lf 120409073868939) (lf 6862891440528599253016) (lf 1071986461069115460) (lf 120409073868939)) (node (lf 12550758555) (lf 918826690477129768) (lf 12550758555) (lf 12550758555)) (node (lf 121510733439131) (lf 141296639574028) (lf 121510733439131) (lf 121510733439131)) (node (lf 3285391) (lf 1044909887320522760) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 765694402843820052) (lf 13355835527)) (node (lf 127004935774343) (lf 8043699234030272217112) (lf 127004935774343) (lf 127004935774343)) (node (lf 118211393151111) (lf 9150512897748741242926) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892547) (lf 137449758998548) (lf 1892547) (lf 1892547))) (node (node (lf 1216014783430656015) (lf 3408249) (lf 1126029657402867732) (lf 1216014783430656015)) (node (lf 846771849111306380) (lf 918820094346887196) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028331806795) (lf 102263038017594) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104127393965) (lf 1157518573862993958) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100615582834823) (lf 6346436645261274316816) (lf 8707773020082839044132) (lf 100615582834823)) (node (lf 1515703) (lf 927828392173748254) (lf 1515703) (lf 1515703)) (node (lf 120960776315090) (lf 1135026961187209306) (lf 120960776315090) (lf 120960776315090)) (node (lf 2056315) (lf 1157554860700041298) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280084) (lf 8043492068447412797464) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107381) (lf 1134999473396514856) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 909815644810723340) (lf 6241869901) (lf 6241869901)) (node (lf 3490065) (lf 6051207673089068548108) (lf 3490065) (lf 3490065)))) (node (node (node (lf 92919001325703) (lf 3293515) (lf 1044919782924828692) (lf 92919001325703)) (node (lf 89464347826477860678565896) (lf 1116976278928293912) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912455614601) (lf 819754096684089396) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892551) (lf 1157554856673509398) (lf 1892551) (lf 1892551))) (node (node (lf 7600770206283894702214) (lf 3383707) (lf 1062931982679834646) (lf 7600770206283894702214)) (node (lf 96218744414351) (lf 6862945487022662680606) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532717255) (lf 9150548940839411433544) (lf 131405532717255) (lf 131405532717255)) (node (lf 131407344877774) (lf 93469293445162) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 84628054252200188107210772) (lf 7600842263873569800208) (lf 1071947978161815590) (lf 84628054252200188107210772)) (node (lf 3825541145) (lf 9150359772062875484200) (lf 3825541145) (lf 3825541145)) (node (lf 14430036119) (lf 725157614459142152) (lf 14430036119) (lf 14430036119)) (node (lf 138555311341754) (lf 639585915219591176) (lf 138555311341754) (lf 138555311341754))) (node (node (lf 52228882882575) (lf 756688307798474776) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341879) (lf 9297996777246626889772) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 738678859104550926) (lf 14832738461) (lf 14832738461)) (node (lf 3277083) (lf 765688907030675468) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11476787339) (lf 3391835) (lf 909818389160312852) (lf 11476787339)) (node (lf 1342104577880981547) (lf 8043537106642709839900) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 120410416455883) (lf 9150566945342316298294) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117020816129425608) (lf 1157536165243994138) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 79724190736521) (lf 927848737299611694) (lf 1125984577425801242) (lf 79724190736521)) (node (lf 3288703017) (lf 7600842271570151194654) (lf 3288703017) (lf 3288703017)) (node (lf 5436465169) (lf 981896876469731404) (lf 5436465169) (lf 5436465169)) (node (lf 24831279186) (lf 108862456250436) (lf 24831279186) (lf 24831279186))) (node (node (lf 1270064574955225115) (lf 7600977371862391160848) (lf 9224317886243199926314) (lf 1270064574955225115)) (node (lf 67624193450027) (lf 7379535391378320605224) (lf 67624193450027) (lf 67624193450027)) (node (lf 14564368585) (lf 1157533965012746248) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513899808129212) (lf 6125057697579801018376) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1318945) (lf 9150368770466037219352) (lf 1318945) (lf 1318945)) (node (lf 466993) (lf 9298086849239174463532) (lf 466993) (lf 466993)) (node (lf 14967038159) (lf 1062938032275816462) (lf 14967038159) (lf 14967038159)) (node (lf 3211559) (lf 891790796242714638) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 172045) (lf 3359031) (lf 765690006542303246) (lf 172045)) (node (lf 125356406571173) (lf 8043618169236979400728) (lf 125356406571173) (lf 125356406571173)) (node (lf 5704884293) (lf 7896107279136445759534) (lf 5704884293) (lf 5704884293)) (node (lf 2105565) (lf 108862456250388) (lf 2105565) (lf 2105565))) (node (node (lf 112711552966797) (lf 3285391) (lf 1126008766681628692) (lf 112711552966797)) (node (lf 33538124849165) (lf 7822257242551085383708) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114897932) (lf 927843786276061242) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722466349) (lf 909817293339967524) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 30238650343447) (lf 6862891436130552741904) (lf 1044925280483311652) (lf 30238650343447)) (node (lf 12685058213) (lf 9297996769550045495326) (lf 12685058213) (lf 12685058213)) (node (lf 963886882651390098) (lf 1117005965742243918) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 136354878636214) (lf 1126008769299300422) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 8043618172539944263818) (lf 8043483061248158040088) (lf 8707809069770579001418) (lf 8043618172539944263818)) (node (lf 9224227824150619963546) (lf 927833889731887144) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003407855819) (lf 1157509776025010188) (lf 138003407855819) (lf 138003407855819)) (node (lf 3449251) (lf 6051171644292049518604) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 945838390622994452) (lf 7305658333200028598407)) (node (lf 1035923583082487942) (lf 7896134288639582126104) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466157489704943750) (lf 9150548926545760272430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908965) (lf 1157515274254319638) (lf 1908965) (lf 1908965))) (node (node (lf 87420906365063) (lf 3506553) (lf 7305649325995941199894) (lf 87420906365063)) (node (lf 1433647) (lf 981870488190664732) (lf 1433647) (lf 1433647)) (node (lf 61029271330891) (lf 8043699260418551283784) (lf 61029271330891) (lf 61029271330891)) (node (lf 9298226494919463764140) (lf 1157533967026012198) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118208171532435) (lf 6420241635954756255760) (lf 8707809048879858073636) (lf 118208171532435)) (node (lf 1564855) (lf 981871587702292510) (lf 1564855) (lf 1564855)) (node (lf 48934106488855) (lf 1135026961321525338) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615707) (lf 1157555961688080488) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572230797) (lf 711652312464211992) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685058205) (lf 1134999473530830888) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 1157552656979132428) (lf 8389369941) (lf 8389369941)) (node (lf 3227927) (lf 738667309266403340) (lf 3227927) (lf 3227927)))) (node (node (node (lf 110512261177481) (lf 3457357) (lf 747687700647411732) (lf 110512261177481)) (node (lf 101716168335497) (lf 6641539521041959993372) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035209) (lf 98964503134260) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 1157562553255018518) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600842271574514024582) (lf 878288798956634136) (lf 738675005847797786) (lf 7600842271574514024582)) (node (lf 131403384971407) (lf 8043537107742221467678) (lf 131403384971407) (lf 131403384971407)) (node (lf 131406606491847) (lf 9150566955237920948296) (lf 131406606491847) (lf 131406606491847)) (node (lf 131407076245678) (lf 909820594022334506) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 119309428007049) (lf 783705508455759888) (lf 8781596026274342125606) (lf 119309428007049)) (node (lf 12416639145) (lf 7895990182247599030312) (lf 12416639145) (lf 12416639145)) (node (lf 8120901719) (lf 725162012505718792) (lf 8120901719) (lf 8120901719)) (node (lf 138004414546106) (lf 738665108095533064) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 86441664369572614550798358) (lf 7379472332187444281368) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325111) (lf 900814490990870572) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 765700456868823054) (lf 6376087631) (lf 6376087631)) (node (lf 3391773) (lf 909804095509397516) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13624500363) (lf 3375457) (lf 891806189405683732) (lf 13624500363)) (node (lf 102816082665643) (lf 8043555121041219354652) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410282221707) (lf 1116992771602710582) (lf 120410282221707) (lf 120410282221707)) (node (lf 1117020816129196200) (lf 1157552657918656538) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 936836693155233928) (lf 109964249923656) (lf 7453232293481722200100) (lf 936836693155233928)) (node (lf 7583703081) (lf 9150368773764572102686) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 1135019264605814860) (lf 5436416017) (lf 5436416017)) (node (lf 16711852213) (lf 115459526115396) (lf 16711852213) (lf 16711852213))) (node (node (lf 87421711769739) (lf 8043708236831480463376) (lf 1126008766681628740) (lf 87421711769739)) (node (lf 11585104751533025091610) (lf 9150422822457658785832) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564270233) (lf 1157540562082611208) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186097745982) (lf 7453223270889304653832) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 270353) (lf 7379508360984463310872) (lf 270353) (lf 270353)) (node (lf 1564857) (lf 981879285223211052) (lf 1564857) (lf 1564857)) (node (lf 778329) (lf 1125988427059118094) (lf 778329) (lf 778329)) (node (lf 3326247) (lf 1062927584632930318) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 565269) (lf 3375425) (lf 1071934784022282254) (lf 565269)) (node (lf 1324087980348211239) (lf 7822320290746845429784) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 179225630408775) (lf 7600977388355065577518) (lf 179225630408775) (lf 179225630408775)) (node (lf 1777825) (lf 115459526115348) (lf 1777825) (lf 1777825))) (node (node (lf 918828892453707914) (lf 3408241) (lf 1071967769371164692) (lf 918828892453707914)) (node (lf 90673421238059478307602444) (lf 9297996768450533867548) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323533) (lf 9298122885732774887482) (lf 130306155323533) (lf 130306155323533)) (node (lf 1639371844329504812) (lf 1044925284308811812) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 1252030385236410391) (lf 702640715162943504) (lf 7453376408669798318116) (lf 1252030385236410391)) (node (lf 12685058213) (lf 8043681222930297585694) (lf 12685058213) (lf 12685058213)) (node (lf 46734814781461) (lf 1135023662786642004) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693423836756377656) (lf 1157552661139882058) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 15944730714125) (lf 6641539518842936737816) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124061) (lf 963862686750916648) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675210) (lf 1157516373094875148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3383707) (lf 738667307118788620) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4899086345) (lf 3342663) (lf 1125982378402168852) (lf 4899086345)) (node (lf 26940786663461) (lf 9298086838244058185752) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259987013) (lf 9298140893534214635566) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876133) (lf 88520752922646) (lf 1876133) (lf 1876133))) (node (node (lf 113811198713999) (lf 3375485) (lf 9224110709665224228886) (lf 113811198713999)) (node (lf 34637770743847) (lf 1134992876326748188) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465414) (lf 918844283602698312) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574767) (lf 1157540564095877158) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7895918115861830975622) (lf 7600833256674315042832) (lf 9224416962136467374116) (lf 7895918115861830975622)) (node (lf 12819292327) (lf 1134993975838375966) (lf 12819292327) (lf 12819292327)) (node (lf 14564384979) (lf 1135043453995942008) (lf 14564384979) (lf 14564384979)) (node (lf 8523833403) (lf 1126029660020228204) (lf 8523833403) (lf 8523833403))) (node (node (lf 1302559) (lf 6715371531134182948888) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 8043564137036567134252) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 1125988426924900364) (lf 8389369885) (lf 8389369885)) (node (lf 3375385) (lf 8560027917512914272268) (lf 3375385) (lf 3375385)))) (node (node (node (lf 900812294115631238) (lf 3227987) (lf 909817289648668692) (lf 900812294115631238)) (node (lf 128105521160329) (lf 7822131141761518780444) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769480) (lf 9150485880549023481910) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621361844068098120) (lf 1157516374034399258) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 26939175854089) (lf 900827138058944536) (lf 7453232287984164061210) (lf 26939175854089)) (node (lf 131404458745999) (lf 6862963501421172195358) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125297862) (lf 109959619412040) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946225) (lf 1044928582843695146) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7969822190145161576584) (lf 819734305474789392) (lf 945849385739649066) (lf 7969822190145161576584)) (node (lf 12416622745) (lf 9297942731852075089960) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 1157515273314795528) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025499227553852) (lf 909801896485748744) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 105014032031887) (lf 6715398552731947221016) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819292319) (lf 7600977387255553949740) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 891801246435426318) (lf 8523604055) (lf 8523604055)) (node (lf 3522845) (lf 1071933684510654476) (lf 3522845) (lf 3522845)))) (node (node (node (lf 24740957921293) (lf 3490145) (lf 1071950177184858132) (lf 24740957921293)) (node (lf 102816082649227) (lf 7527055294175667142684) (lf 102816082649227) (lf 102816082649227)) (node (lf 8043708269824413548682) (lf 8043681238323460374586) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726091) (lf 1157555956453589018) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161207443) (lf 13087260784) (lf 9224119724561060380708) (lf 14161207443)) (node (lf 12550840467) (lf 7600869293167915466782) (lf 12550840467) (lf 12550840467)) (node (lf 14027432137) (lf 1135019264740130892) (lf 14027432137) (lf 14027432137)) (node (lf 15369674933) (lf 141303082745924) (lf 15369674933) (lf 15369674933))) (node (node (lf 120407060603027) (lf 9298140877041540218896) (lf 1071967769371164740) (lf 120407060603027)) (node (lf 16845873339) (lf 7600959370658021179432) (lf 16845873339) (lf 16845873339)) (node (lf 67626072694859) (lf 1071945231127920648) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056893) (lf 9224110701968642834440) (lf 1056893) (lf 1056893))) (node (node (lf 1319057) (lf 7379517368183718068248) (lf 1319057) (lf 1319057)) (node (lf 1548449) (lf 9298276000423524368428) (lf 1548449) (lf 1548449)) (node (lf 1056861) (lf 141297579147284) (lf 1056861) (lf 1056861)) (node (lf 3162411) (lf 6272568603073497448462) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p41870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c3ca87991042203c1f9829f0efe1e0c6d380a1090e1a6c454c88b0f121bbe3f682208bff1e24445869a897f070401d803d058208741908323064a495409083a90026003c0fb80df051a038406c85f50bfe16cc1f9881f10421e7c3ca88a9119a202c14f82210fde1fc43c5878d0f9621243d1889502e602c41b483710eea12fc29d86eea4af04147d344bf8b6614c40ce8011001e12fc36286db24ae3e8c7d487250c9e1c5a92bc099000e0c2292ac2c1007a216e3dc878f0fe6088225fc5f50bfe16f41f9846b105212fc3ce885aa4a7204c40a87950f2e20843ec83f324a317fc0d9421d843a047c927c7f3249b225c3dc524b8f0a346435f8d10a4930b0c1658dd8a47f1e146268c470d26309a5bbc6170c1e041408085a296eb0fec342868d05c52dbe3c38b7716de195c5ba404184321e1430b860f07f60104341874d0e9e0e4491f86cf0da20b8406280c909aa1684923c40f248b041400651a5a34a107a921c875107949061608274a47f1924020523d8046033a91dc7e90fd934963c38d24a47320fc13a88098f26202291bc46d243209d291ac7930fed48ce3fb842324631e4c41f5215838205cc05887cb23af22f43d051cf8c42183c2cb80ff09c215240198146a3531e1c3378671087208f420f8221234b20f443a87f498e71e1c32d865d18e5349632d865d1a49087e455884a80831e14020874d00821e148e791a524661d3c1c8821f105b3c0c31f80211d4d087e30b860f0b4218dc31d863f08020ac4202821904c60fec1718369043e20b474792151da248c477e421f8f0e3b948eb8f351d460b0c40082450e261e2c190821e905b20b47508ee105220b0c5e291e717821af45dd846f177920b6202821904c60da43c387850db648d48d482c304ea479c62187ff0e2619743c482fb105a1c1428e8418a46b1e145ad8baf17622d343618699172e11bc5c75233a34a185c30791cf0b4210340208632a4630a4436d8b4ca34b473c31391a5241e48be74e801d1c41469602087850e9e189c2bd87870e02483c28e922d07224694706801d1d1546961b491ab10061e3442f91a4a45b3a9c00e8e2ca4571fa43ff52278f0a489a914c0250019218e43a886290c3225c4305227854a1aca912c2c304e1488e36d8245087e2e1a910c5310e21487e1658224a39f01043c285970e9e0e448e751eb887e107a8f4c3210e29476e3c587ef04451fa645d87e8a39f0da42bd82190f0a10041fd82e3239e189c8f48ee91e4e476c3588f3d23d6487690782b0a3df03bc011806501a147ae8f58273100e1e4442791eea3d7185c203840105260a446de8ea7042608f40dc809f00ca37d416091eb23fb46cc11051db9e4e189c3c2848708d6213c3c8880704e60a343598f3d241e476a8f4d1cf0c4e0da42bd878523d21ac435984870af60da48f4921d0f1a1fc48fe857b090e46ac4038791109e11ac16186210c2e190c1109217055a129290ec803109646ac2358ed8a3d3189c082920f23d1486e032920ca41f1e1c3c2831b0e0547a68f491fca40f484423651e9881e47a43219217241d47a68d588070f22213c1618401056208641fd82e308d611b425991e71e221914751920f048a3cd28f3c78523d2479a8e7c10506d2103c31991cf0c6e481a90cc807242321d442752078c7615ec908863f235246ac4038791109e485c9039214a42f3a641228f1ea40f11ac2368489240d485674782451df9484e244846aa42318ec207863f241f08641fd82e30f0a101420082b104c6483c16191ab16b62d7c5b08b45100e1af434a87911e46213c236520f880a0864131840105620fec17186210c1e3b947458ee10db62ec45a68b5b05320b2c3618da31bb22e5c03284df241b00bc006520b8f16087e3f7821ea4131e1c5da8bad0d7e2d728e7c40f0c6618ec79383690af63cf477491cf23df11ac2448f02a39f213c3c888070c7e476a020c7850cfa1a2434591cf0ea2010430b860f0b4215ec31691ef1dca3cf4161920708da21243c587ef020a47b68f68308a40f12cc8fb8f10a3df47bc8fe52058966480e2369201884647fe8e48848a3fb383400f8ed0a3f722ec41651ef808208641fd82e323de47e6716801f1e0547de3c385470e2147d60828308a3df15ec316878723de1c4a8f9c28d04e147c62878700a3df0b0c8f5878b0fde47b61908224a3d72004424827108d647a63c286970d323112020c6170c1e168431687871cde3b647938f2305861c44389854b0a8e14c428a83211c923c2411287ef0fe61fd43c5878f0f2220043dc883d04e2048c0928421052607040208db11bca47846b951e797861a4c5e051cf8c5a1e1c8e78712a3cb03f48f1c02b0019478631891df80ca4776011800ca3b746ac13991d985223a9a8ebcee523563cf28eac0650019474e11291b504e947463c387850e05473e31491cd8f0a1e1c8e5c2fb0e05472645e8836a38f22ac40151c59cfe3c9c2c08f30a3870a4c2468be0a383343435f8d06a37f1c448dec33d0aa146ee34b86991a5d46e68d591b7844a46d640091b3917a1fba8d8c4b3084546be72982c31c7946b616886d0a3570b0c13a51a99dc2091474551a79dc20b0c79b51a5a34614c428651a38f0e1e1438a871105f6189c38151a18676467e3288712a33b3cc41618ebea33710141138262a333188430e842508b5) (ReplayFast.packedGroup 6 0x20041399100a4f30c241d89113093a0ac2937c64d046938760ce80d901320a340b481c102c6045401f803b007a028c008801500721e84190811f0f6a1e2c400827320e92b4e19984088f430c24182927104120c4c56889991c2249e229bc169033a036400880150a6e001c005810501320a343d08581210d1e862bd81c10022005483a9085211e09b43448801090a1e2c25587a1016114de0b481c10076004400a85370642047c3da878b100209d483a45379c3a160429b8009000205a42bd821d033a07040b18115007603640518011002a004c184830524e22b4c0508487163641d413a926f100212ac25c84b50f161ed409085310a3643e489c91210c9a10da58dc31b06092b4e01f803b007a004400a8039051a023c569846501621e843c5880104da41d2569cad3134e2c6c1ae927b83fa49e62bb815e9c430c4c71082090a32146c4cc85671d2f07f40af4e1d8a6e14f60358011002a421229bc5b302d208740ce81c1007603840fb80d9002200540098099051a14f413688010f161e843da80b10242047c1908537081610342078e1d0b0212d48b94e1d9c3a444a29bc5310bae12ac2bd800d1d2e14dc2c084b50a360c241828e2121f200d48904e2187620c4c8548e1f1c4249e274bc4850d12423a29bc5371c3b0c2470e83048a6f43dc74b80350a6e447a70ec3b10626428470e8e1b24f30e24204527183f20f6c0f2526f816249ae23492518f4222f442451fd8c5e19443278037001945ae0589167864620e28b0c6830f11456e8d988489b4f192c31948a988da1ecc42483690f160c243da8321023d14e61d69274843b087429c485b8d0e1e2632486328a73004400a84bf801e3e821bac0b1064b1fc4191c8ab0f450b1e206868d0909087601d81c1097e067401f80df01c207dc06c80a3043a0adc16582c701520c8c1928375033a004400987b308da0da4424878b0f6a047c190927886eb00ec0fb837508d914d629c85350c0d0dd6008800f109221343c5878f0f6a1f3c1ba4325802200542bd85810b0a0c940349074864b086408a80d90022004c01c8099064a14f2377c41f0d4320dc3c5884908d117e6324871a864b0a8c43585bd2276103c0068325006d16f634585f88a7b004400a9074864b151c28d4323856e06740088015002645841928da70132026c14684870646107c29e85bd0546444488d91130c9e1a1426786d28b7b41e48ad847508de193c42d43238022003c41a883710761e243c5878f11161f2c3dc8173023e0e7c19185bd24ea1e0c350453d81321bbc8ad840b0a7a41e242dc6d922c50dd60b9811f073e0dd49288793919e2062192c57b0432067408a8011002a004c01c83250b06369c04c8793083600dc42d82a310d60034206911290d70414830485b90b610348ae485b9b4e0034082915e8f2702643c986ef8546444420591130d1a1bba3c9d15b0816457429ed1630a7a1a1424243258b6615ec0ce8011002a003c0098325083e20fc3c987bd0242047c2ea853b0a6e161c1f6886d119e4942192cda701320c94151885b0d1a444420586ef8dde121242dd13122661a1c2fcc39105150c966d3915b0816457419285f88fe71a0c31946ef899e446a29ed15d064b133c8b1421d807a070493d803d0076070410e8321097e067406c801500260c948b084b504421fcc3c787b9024214c429e80690bba456a29ec0990a7a0a8c15485dd224914f629e85dd8c9e1c6a29ed103055a45aa192c03d11520c941d683ed23fa004c007801103ee037c25f803d0076070410e92710a7a1194351453d8b66004c007801103ee037c01e803b043a49c40ce8221095600ec07081f701b2005400787f30f1e1ee409085310bba14f493745f9890a1a248b2453d80020024034806b22ce193c21b4325a3fa16cc009800f002207dc06f84bf007a00ec0e0821d24e20c94191819d24ea49440d9879f0fae1f6c43587950f32208442b926b007a070493d87830c0617e401e803b0382038406c8015001e004c93e86ef0f12222c35091610a7a216c090453d896a160429e527d88ca124a93dc0b10f461e343f88220a2c3369c04c809b22c20a8c1549118a3fb00f40e0927b073e47f2218c40b086149ee25f803d038247f4007801103ee037c01e803b043a49443cf8819064a0c840ce80d900260da493c83748ef31df42f18778a4f31bb41848007020a026483d82a320c147f68fe8172a4ef1df43bc52518faa207c92852758efe16fc1f981b31042230c3eb527387e6228c4528824a4e30ea414d880b101e1e543cc88210fb64946928926aa2c34584156849d2209369e034806b22b91f2615682168f6705cc3e7878f109a11b22dec011001e49ac40f88210f3e1e5440c886b0fae06cc2fa85fb0b6616f42df9271083e1ecc1ba81731b4e1f223d9c6ed0a7a1eca938cda7106914de29d85370b0e181c43688cf10ed49be937809a8bbb177425a85370c0e21e43ca885509261a8a8fed1fd0f9549be24386a2a4db01a415180988f671a8c090888b11761eca935c323064a0fca934c31b1f3d499e31f8632a4cb1ffc931c8bb1115498690c846aa4bf0da418444bf897e00f492ec2c124b747f492cc80104e1495613887ff1b4f1e2444586a2897f00f401d81c1058208741928323033a037c0fb80d9002200540078013051a0ea425f81b30fae)) (q (ReplayFast.packedGroup 6 0x70410e9293022a0fb41cd89a302da0f643e589b70a6e1e2c05487b5024215542ef860710ee21e43cf8795119a21543ba84930b0a1eca957c3c107ba26844db92a38efa2b3242cc1c1007600e4009800f002a038406f803d02c6087494981e5131207ec4cc92a3076e06e42e785d12552269c4da899b07562162408c5b50d2e2042406c429006d0a7e3c28787136a26cc4d885b70756157434a8529053e219c459880ca5530edc1048e8ea54700e40098015002207dc06f803b0382087494981e51312267c95192a9255b0eec94bd29720b54aae2a985750ade26cc4d5834d0b6e0cca42cc5bb0d32204614f84971022220442c52a983f61022953c81f254b233c46652a38022004c3bd87850f0e26dc4da89b3074e0d3418888130f2a20841f983c9079e05b408f92a18f964a2e45e87b4a50f1dec3c28787136e26d44d983d324b30e9c1a687cc83cb00e401d8163043a4a4c08a80a303f207940f383e107ea18242f981b90fb1494e4f180a91439380e333866d0e312b361cd83450f992b2e4f980a914812b264ef80a914052656132803508bd20564ee80a913f11f664c680a913291f3618883f31026230c41043338f0214a4432830d8f2a22bc38f421d8382058c08a803b007a037c0fb80a30022003c009821d0e5e0ccc1a183f707fa49e43e6899906ba0d5c4cf89a1074a4a2470e839704d20c3440a92530f2e0f2c406899d053609dc4cd47cd87fa0fdc1a1835f06c60d649458acf159a2b2c1cb83a504d20c3440a92530f2e0f2c4068ac9053609dc56343338022005400783331f4114e645587cc866700e401d811524b2070401f8013001e005400881f7007a087494989a51332037c95083c1250e0c6c13082671c0619543368333136626841a487d90a7226ac37e89b4a50f00e4009800f002207dc06f803b007a266401f89a50782267c1d292a304ce19b44d9834d250d4a8e01d899f074a0f040ce80df03ee03640088015001e004c936907506e2268c1eb89a1068a4a1a3ecc55d0b7214a443288670f2a1e5c45787d90e460fa40d952a1807200ec92c819d01b2004400a801325464a8482d4e8f9d1e3a3420452a1833a49b418b92a0a54700ec01f89a501b2004400a80130072416c93692a305564a82951c0a10132085c27f806b0c724a043098460a5431cbc0b18e0d072e0dc44d1529f87120ccc181529d8ca618ca10ec00f002a004410e8fa0a53719f435b52998ca218ca0acc11502b14a5e31f82169b330ed41048d9b1b32102294ac3b504120aba949c11524fd4a261d29288a5233aa47558408a51f07f474b861d08114a364598814a4fb1a2c319525982c6028c0fc81e502c649640b4927ca5170e7c1a1835f06c60d645658acd25130f0c943d25306194a1631a8632a5070ed420452818c7a128a93fc1fd02b149f61fc80a303ce0f8430585ed0be63a5c4f680a9147149e60fc81e4a4bf19f4319525987f2028c0f383db07c2182c2f98e972433284c05489e09c3b2b3c1b189a29c131f741f9879b104d381e7038e09081122a64e9927b17151e3e7568eaf081114f63418da68a6f2bb493d899c843b067406c821d00d2026415188a8843b08740ce80d90a6e14f400180070016026404d878f1153004400a801320b51e3e24381c1007622a42358849109a1e2c3c787b50f9e047c0b98ad786420da447348a9851a070400880150026387483a88a906d2239c190811f0f6a2b4e3c5925891cf0c6c18148a982e609b4402c7cf112e201229ec537043a06740e0803b0a7a239c454803b01b2004c90c8321023e1ed43c587cb100221240b98369060e2b5c1aa828d076a09c48788e891d162b4a90cc0d906120da40b987cf0f1e20144268ad706d20044009828d04da4162473c53d0a6e08740ce81c10076028c47388a9815222a2835c84908d9239e08a803b01b200444738321023e1ed43c587cb100221240b98369060e0d5418b8ad7051a09c483583331c19239e0b1803d01b20044184830506d249c418981730f9e1e3c402884d11ce2b5e050848708d5239e1d78369051a08241368ac907b2383229ec015002614f4473806b2225239e29e8537043a06740e08163022a00ec01e80d901460054009809901360a3488091131d1a43cc206800d11ce09c40549279066608b40f28ad708de2b52473c801100a1e2c3c787b50f9e047c0b987a18642497a29ec537043a06740e080a30a7a058c08a803f007600f406c8011002a00e404c82ab0f420c8408f87b50f161f2c0b98369060e0d5470a906d1c222b4a29bc21d033a03640088015002605a429b80a911ce000c003800b020a026404d828d090e38742c08e2120f5387682d82b7210a41d4847906d058a1a24846864d0c66082c11b48e780220054009905b038206740b485370152387401d80d9002200544738321023e1ed43c58801109241d41398469051a121c0504e0d9c16383420448e78146058c0e0819d043a15ec0b48537015238742c092190012000408a803b007a036400880150072239c050848720ea0adc162846910921e2c3da81210a62146c83890a70c9a08ea90cc0d90022005404c809b051a121c83a8e2188d2486413948e786120c14938820911ce388270ec011002a387403590849c3b05a40ce81c10076036400a80130132026c1468e1d24f20c8408f87b50f16) (q (ReplayFast.packedGroup 6 0x14d4701817702da00ec06f8011002a003c01c92af0fb20f6495a81908fb34ad406c80a303261f6427e92d50bd64b2c27047d98fb21df456552af9c0605dc06c8011002a003c95a8191255e4aee1d88e151c221022702ce051c021022959c4ff25aa17ac23784e0a54f0f641ee92baa4df1a1c3685219935202944f34e0382da004400a9046963b20841f94aed87b20f7496b92ba95930f641ee830893bf1b6c3634815823a280a3ecc3c103ee1f6440a83a503561f5c3ca882107e60d141a68ac9259219b419f8264901f0ea40d587d50fb61e7c3cc88cd101e0a6c13482e70d7649dc5154853858208823dac9a1014a277a29ac115007249fa216c3dd0e2906b60d680a9014e2bb20d6cb1d014a30520bdc26104ce191c11d417782da045401f803b007a037c07081f70146004400a800f002600e40fc87b502f60d0c1fb927903da174c2f685f10be606b40bc817502ee10b44ea89cd13821df41e487410a6a0d544de839b0e331dd42c4d2a707e514d64ea877d137e0f0c4de83610e2910b61fb81f701460d741ab83652576293c29a8589085a00322c4c60d0c16102c22e442d845200dc17482e1085a15c634386ce8a6b07dc40a8ac9078648620d6c115014607e41fb81ed0be217b42e981f70ae2262c4ea89cd13961df42d98507035a27243ea87d70f3e1e5443688790c0e14d42ab8589257a27422b8c115014607e41fb81ed0be208be1ab83650e2905ee3da81f9022a00fc01d803d014600e495983df07c21c640bd89c311b226ec05489c70be613f40f3817502ee4b5400684e724de00da0bdc71925660f841ef83db07f60f043da81f9022a00fc01d80df01c207dc0518011002a003c00980391c0617cc0f3817502ee05ec1178a2b141e278c4ff92bb14461df43a085d924a6214c31285530ae2289c1a48775119a1e7c456871e8ae315c42b58a1f0a0e2882429c5d90efa13ec5128a1b0d7e16bc3bb88cd0f3e214c44e84970dd21a5c32a89d7257f08241335253836e3e82117c4fd25aa1384273840d0d0a0034406822f0da1380e95983e107be1ed401f803b0072494c701860b0c1a17c495f4e0380761ed495983e1002600440fb80df07b648641ef8ac915961df41e18815007e494c01c871903f2045405181e702ea05dc0bd92cd0146380c8fed1fd0e25380e33682650dee194411d871b000a10ac28c85508e334acc1f083df07b60fec1e087b503f205b401f803b007a037c0fb8011001e1c644e1898b13aa27044df89bb0efa0e7c05481ab138e1f543eb85f309fa1e7c3ca881910420fcc1a489d106ee15d43a087350c4a27342e289d28e334acc1f083df07b60fec1e087b503f205b408a803f0076037c0fb80a30022003c01c8e0325ae4b442f9871903cd4b461f083df07b60f0496852d7932228ac50789ff0efa0e7c0d587d50fae1e7c3ca881910420fcc1a48a2706ee1cd43798a288e331c64966c56925ad1c6627e80d90022005400780390c4a1c649668003259e199c33687128e3313f40008075259e1384333866d084a1c62968c1f71592494c56592190fb21df41cf81ab0fae1e5441083f306924b24336831b04cd4b2651e80a913dd380e95983e107be0f6c1fd87b503f2045401f803b01be07dc06c80a300220054007801325924aec2f984fd1c06079c2b484250aa2189408192d0a5774aec5154e03822a07e40f38e0325af15d438a52cb88de4b2a96ac40b08520032701c4fd01b2004400a800f0072189496880031c064b3a969c4e109ce1a1436852cf89fa4b3c22f52d1a56a4b32967c42704760992966c1990b864b2e04d8fa0a59307dc56492190fb22054944c34525114ace0fc8115014649e40f6860f256605d40bc8307076e1022963d1fd0e214b163368460a5871a3c31952bfa57e1c52960c06701314afe33685dd08bd4ace08a80a324f204049594a4f8efa1e0452752b78f3a220a959c00f002a004406c80a3022a49e40fc81ed0c1e4acc2f692b6a57b1ccc37889d2a5771df495cc9ff13ee0f0c50752b783324ad60338fa0a56707e40c492af07621022957c0991f411ed60fc8115014600e43da83f703da182c0ad52938aae0fb2704c721159b1e5c4584813835a181c3eb88c310f11ed60fc81588a0f16b4283421d9c1206aa0f2c3f305362084461880a82db045401f803b007a037c07081f70146004400a801302c6070410e81e507ee0ff42019279102626244cc835d06ae0d944cf89a113661e041e1816d0f961e2c3da8121037216ae2d585c70b9a26bc4d585078baa141a1e1c3c31599216613b822905c1204e201811500720d8c293cad10a4715dc0ad43ed8f020c44186881283cb08740e08163007600f406f80e100220054007801300724a4c0f28989133207ec42c83f507da06e42e685cf0ba226ac4d389b520b608244cd83ab102226c2249c1fb0b9e025c0dd43ed90b20fd40e0803b0072003c00a801103ee038406f8163043a4a4c0f2898903f6267c0dc85ab0b8e17342e785d1135e26ac4d389b507da1dfc957873b0ec2231446387970f32219c42b85270b02124a283c5550a0e181c29192b190f221964618864a55f0f044d1816d07ae1f2c4d089b70f160d143be87b507e6048441385550bbe21fe3cd887f0c0d1ece1ec92af13450fb62da88590782079401c800f002a07dc070803b007e) (ReplayFast.packedGroup 6 0x1dec3c289f10b6e114630392b10a510f0627e839913da141c3bf878113e21bcc4f7429f83ee028c46b829f13164b3446b898b078226a44dc84508783235c4c589a107821dec3c28787136e26d44d989b10bc60f3c1a486bd24ee23343cf881f113a0fcc37483ab0caa4afc4cd43c191ae262c1db81fb08120f041ec89b71346178c40788dd136626344d5855d0f9a26444d785c725ad26463be85ad0e82177630385dd0ee926361db81fb0b9a06e40de8067020247f246ec77d0dee1bcc4d589b510270e8439a85b71319203e46b898b0b561c523e6c5e30efa13fc4d389b10b6a1af430392770bbb4a9443b45ab8cda0994115871a853f235c0fb80a30fb20a7c30586130ad215d42b789ad136626ac3c08507135e14dc38a821d8bba060c23e821c8a6f0edc0bfc1fb02fe06e214fc4fd11ae0f2c4d685370b5626cc3c087b31356141c4d7839907f60a7c954899a8f670edc0fd85cd037206f403382fd0bbb4b54006822d006d16ae27e87870dee0e6437989ab135e26d43bf85068a6f0f2c228c9910e290e660fd8812868b00e400980150022038406f803b007e05dc0cb815902da07dc0518537039a029c3d985ab0aa618742b485750ade177440a8345131614d40058306868b07ec2288a07148e0d143c083c307da28541cc880e88a307ec08e8a0b140a1e041a687cd0a0e10241998a090b6a1144500481591c228dc4c588148bbb23744e745ab822a27742d585dd13721c544c5800900164b1a4dcc5ef084a26e420785509027171c56547cd869a1e041cc87cc8b5707ec470898b14060d144f085ab147a1e041e18a13076610243c28813147d27861ec8a412546284a4eec8dd13f226e44e7c9fb023a27d44c5c3dd131526e627e85ef084a117c27386430cd64b422eec4fd0cda16ac1e5845f07ba17723d9c0a5022a07dc05187d913ba13f43d985530c2615a42ba856f13d627bc4f48781069a141c19989ed0b6e16d44f889e508de1294251808d012e1aac95982170f6f05fc86b47b389fa02940e781cd03ee26444f78781069a0f2c4f5811d0f6a1edc3d9878513e2204e1d387cc8f6707ec3d986248f6f171c2e689ed0a0e27a23d9c5eb13da27cc2c4853513c11e8e36d87208b130d343c088128a6f00e400980150022038406f803b007e05dc0cb815903ee028c46b899f0a6e0adc3d9898b134216242d589b28b13065c0fd81770076037c0fb801100261e041a683c30b12268c05883b30f4610243c687850f6e26d409083a72525262e11382e105d209943208687256916261a6878103f60f0c4d183b308121e144db89b513620f3c1d386bd0b121de22d5c1fb0f0e19b420482670c7e0eec10b4537933e07ec08a81f701461f6429b85ab0aa6184c2b485750ade4aac4d689b3135626d43c0834d0a0e0efc19989af037216d40bf81832566269a2d5c99f250e13f40fd83cb135a262c4c889b30f0216aa4c8c4fd258926363ba8761119a233c45f498b87961c5427e866d08be10a496745d38926269a2d5c5d30b5618922e9c34d0f02174c2f589af136e0f4c29a89a310270e6c3a087188a6b07ec1d983d708110f2e27e853482b307ec0ac421d8a2e16820cbc17702da00fc01d803d01be07dc008800f032e0d0c10e83cb13862b44536835f06ce07345b1881317110f2e1a1835d06c60d944fb89a51322273c513421d832e0fdc1a1817702da045401d803d01be07dc0518011001e00e41e5898d1332262c05281cd13762bb410e839f074a0ea44e089bd13720d541b0827705c20b9c32682390002000c8fe4aed8efa27524c6c4030a47045429143cb832e0d0c0bb816d0076037c0088015001e004c1ae835706c60d941e58fa101b2028c4c6926d20b526361fb82e104a2416a1e5c1f70f6a263405283cb1312267c40989b2931b26744c689dd13de273e0e68813874a1e0410e41ab8152029c4ce419782ee05b408a803f007600f407081f70022003c01c81970356270c5688a6d1d2e073c2a985730af22e045c485b90f02204a0d5c19702ee05b408a803b007a037c0fb80d90146004400a800f007249ec4cc80a5039a073c05389bb03563e82407c3d9081106ae00a80110072045493d8999138e411c27e88d900ce026c0d589bd101e0fe41fd83d907ba06544df85eb0b86047431285691395203e96083b50022004c702926d041e0b9c36692d08357262c008800f00260e940d587d50f3e233440783d907ba270494489be901f4b04033809b138e4abc0ca81910bd6170c23781030b3e1cbc4e789d50f061dd229ac42508b9065e0bb816d007e00ec06f81f701b2028c008800f002614d47018197134a264405281cd039e278c96e8d8f1b1a3e7c6c58aed101e366420489d705420ec4170822725714b7646f810125b936664078d9913ad4b7603392c1001a064442cc3d910b1065e70181770022005400781971f42019c1c392db82020642565c5eb0c491f665659218832f1f6470180d9002200540078013032d4b661608221236a49020cbd2d925823e820cac197000e065296cc209076a381296bc5e90c494b463658632a59708a41304da99b4a36a420452c98c1e184420452bd8b92129295dc667256b19ac31944518bd613f41fd83f90b8611bc31284e509c2114416d82648fb31f640808e02a55f004400a92ba959702a405385368fb3)))) (q (q (ReplayFast.packedGroup 6 0x1acc3e386910f0e31dc63a8c790ef6185c203840110062db41a882f70d561c8c45788b10f2a1e5c46088a10dd617f427c876512be0eb404a87b48d571fec10087850f461ac4359878718ee23c42ab855d0aca31ac6338a0d0a221744006808f061209ec35547fb98ea200c5b682f70f0e31dc1a887c70d221dec30e8407080a1fec39186010aca1bac50688a102c21e5c01c87f9049d203e3108407101d1fee63a82f70f0e31dc1a887850f461ac435987c70d221dec3108407116222d43cb879911421fec375824f09f200e44af880f812a03e2401c7850f461acc3e388f10f0e1c0c31982090c861f66750801d1c491f3643a88328f8f1e8c3c38c7718ea23c43c286210c3a195432c865716da318431d86b30f66116a3dbc79d0f8d1ed60de8a908f671e1c3c284050c661c0c329820904c51e8e3c3862d0e251b5e0b4873b1d051b5608083968d571e14310861708020abc35986b90cfe12922f1cee51b720a3c75145d38dae18b436a45d18c3a101c202815d004a05822c4c617080e10040de434587260d122bac245176115be7728f3d05863b122aacf1909663d122a9c63f241d149e401884b04e21a6423545238f0e33c43498d2c8a0f01b40cd44378f0a19ec358442d8c921b3a213c39303210ff6325816c87db19645a443cb8f0a1d342cd804087871fdc9188420877f0fec01a802f05c10d6e081834380da0032199c6ed1e610a7e31d822f8f0a1a04358421d8b8e060c0dd418987b606240f54211841209820cbc7810aae1754303417787e61c84566882282db102c21b415b89fe11720acc60f25a503861fd860f03d500f601f803b007a037c07081f70146004400a8013007205b40bb819702b20d0c202815b043a26644e180a5039a073c05389bb138e2bb427e822f13920efc2a986130ad215d44e589d1023a141c4df89cd06aa0ccc2da89c508de129404b808d04221edc959422f89fa236420281fb022a17342b78625073217bc4e689d5139604744df835b06aa27444de85891382178c1d183c2843b056c1a1811503ee028c1ae835706ca08741e580a7045e237c4ff8a1d13ee289c08e878114424ae42aa83a30786287c2ae83ed074e28a42e8829e8787173414f43a3830205f4006429f87fa0f02117c115053e0e8c117856913710e8e1b2835706ba0ff41fb834311c227e45018a3d146a1e042ae83c307da284c1d1842713b50a7e1b28357022a15bc14f89b90e290a7e1b2835706ba0ff447089f9140628f43c083c3053e284a1e5c0a306ca0d5c1ae83fd07ee0d0c0fb88d7133e26844d98781078638741e589ab0aba0fb41d1899b084f216413b82e104a20abc045800d02fa435a1e5c8d701460d741fe829f8b9a07ec0dc818102fa003442c9296843b0d5c0ad81ab0f6a486410e80a5023a278c4f58569079508760ad81ab24320d5c3da836506ba10141fe834303ee26944cf89b30f020f0c70e821d135615741f683a313360a7c2b489ad0a0e0ccc4d785b5030a174a14fc4fd07960e644d68507135d08760d5921906ae0d942b783cb0e29056e0fd811506c60d6410e829f16ca04745c1856d02b50a7e0fd8522843b0d8c0fd81150a4d05660cb8177007e00ec01e80df01c207dc0518011002a004c01c821d02b226644e180a5039a029c4dd89c7053e38541db81fb15da10b41df8569084d178e118880c885b0edc27e81fb0b9a15bc31285ef084f272c08e89bf07ba102214fc115137a0a7c3bd87850f0e22a492c89d0853f26f44e184fd11b22bb414f89c9077e154c30586130ad215d44e589d10a0e0d344e683330b6e16d44e989c508de138427284a3084e1b2c3558632877f272427e83990796273428389ca853f270c2b789c309fa07ec2e686250bde272c08e89bf07ba4ab4204421d832e07ec0bb816d022a00fc01d80df01c207dc06c80a30022005400780130072056410e88df134a02940e681cf014e278c50e829f076e385420483bf07b20f742a986131456283c4ff811d1442159c50f8991144614dc2168183001a15562178229006d10b630983b7078307ec0dc43bf876e07ec20483d907ba28ac50789ff023a28842f7842d144e0f0450f855d1322288c1df839887830edc0fd85cd0c4a06e40de84fb00ce0f0404e442d941e07ec37b8a1f208e494c31283bf89f6289450d83bf13ae0f06104905a877f0e74408434582020c2214fc1fb13ee4a9c14f84090ef61e143c38a2924b2289a14fd2a707660eec1df8a290efe4ae4113830705c20ba400386cb0511087601c8013001e005400880e101be00ec01f8177032e05640fd8115068a0edc14f83c10c16184c30e85690aea15bc10e842d08110876052811503ee028c3ec88db13d627bc4f4811d0f021ed428389ed0a6e08721e0c0a7039e07340fb80a3078238541db81fb022a10241ec83dd0aaa293c2f189b91482284c5018a3d0692263451a855d132228e42e385e90c4a13fc5168a3b0b6a181c43b887910f61e7c3ca8797119a215445892770f46125a2f1c3b703f6102408a83d907ba1554527881509fa0e642f187b3148e292450a8a43148a15744c847b3823a28142838a088bc70edc0fd85cd037206f403385ab8202066a2aac6f70b561bcc4dc8a3f1482284c51a877f10250f060e780a5022a07dc05187d911b60f2c4f5811d0f6a1ecc4f485550782) (q (ReplayFast.packedGroup 6 0x154c21b878719fa1e1467f8cf9080a2fa434a8f350cae196465f8b9304ce00e402b897510862abc2c48cf912ea13e421b878519fe2fa434a8d4707560bcc3bd807b013a03b4034806b00ce1ea443b879511821d7a4cac6430ce1263631f82149317188420380a1013e019407b495f87e6208c478c79711621c7a470c6872359237e310861d080a01444ca48dd806a099246dc621080e015c07c48d98e9e0e5402048d78c721e1c32382550ce11ed62ab8722886f1e1420086b5086e18ec11786018aa60aba21bc07b0f0a1ad4300803905521a4467c877b0c42185c307840708020fec31d86b1086e19f433f87b5155e02444ba81b903ee0be427c810101da47843d782e709ca1e6c6138ced114e1b0437348cd8fae230c3e046018f0a1ad41568405119a099c3008b92919b1e1435a82a900f61a4467c877b0c42183c1fd86550c6a1ac421b867d0cfe1ed4557809112ea07dc17c84f90dd6229c3cd87af01d2028c17384e51153309c0548cec8f6b1e1467f877b0c2e183c20083fb03e616fc1d6876511921e6c3ee81b102c60e5c2d28c8d02d233d2300c7850d6a1a443c38cfd19fe33e43bd835105ee19644548091155e16fc1d687b50eca180446386eb11471e6445148a98f0e33f467c865905ee0d44348877b0c3a101c202897509f21bac450879711621c8c2b281611465227601680f690ef1cbc3c28cff0c2e183c20083fb072e169435ccc8d0e7633d235ac6b90c521ad214fc29f055d2156310840708020034425820900be021c07a806f0565212e20082b500d20ac2421c19d051a1a5403f80a11b7120ce3c3867100b219ba33cc6790c4e19da409cd6f1ad610fc6bd45378e46113445a8495914a210a1f7c40523ba09920e8cc750f0e31dc0e88c610cae158427a878518f223c43bd861d0c2e101c2028401102618dc38183ef178e0bcc34a83ab0dd6227c45087950f2e230445887650e4616fc2d88353152231c450681b90a6e05840ae818324510fbe40986370f0e1e140e8866f0e06191c33c83ef11e210142008211041200e415882b500d2125440a8a0c892b01ec63a878718ee074463086570ac213d43bd83530e4622c43cb849503ea1eac548809112be0be4076449580f631d43c38c7703a2318432b85610f0a31e43bd87b5092a1a4c4af809518c5205630e8407080a05742e880fd0019204e63a878718ee074463086570ac20fbc3c28c790c42185c79a86950d262f1c63184a900f6025404b895f152212541a8834d16da313c10487d88bfb03f491441d18f0e1e14310861d03a200e42fe883308c120463608f3c8bfb074401c861d0c4211744088c750f0a31e42fe8c630d260fbc30b8407080a38a40b0852f141a052c72780ff0a92050a408cc750f0a31e42fe8c630d26074401c83ef0c1e101c202840107f600bc019842b03da4a3c7278c6b16120464506480f8c6e19c23fcc6370f0e1e1438045fd87de17f40e880151dfd17f60e8803907de31d43c28c790c42187430b8695113a2f1c407895f0952118403d80970caa2a4424a81d100721e1c63b861d080e10142b28876892b1e1463c83ad0b7e31d427c82f903ee1e1c63b877b080e1c8c45788b10f2a1e5c3eb87ab10f606c4074860702c6072405180e116110746310861d0bfa19542308c750f0e31dc2fe865916da19543c28c790ef6205402c8057141a257c0fa856509f2074463185bb0d261fe403d80ed0f521eb43d787950f321e6c42a887d114e125430386e7096e31948cc87148ff331d43c28c790d260fbc6dc80810b122a420e8cc750f0e31dc2fe865916da015c4af8059141a0144425881507de188430b84a918ea13e43c38c770aca07d44788617080e100403d80ed0f521eac3d687950f2e1e643eb87c3104a21f40a881d1152202340dc86e5820200320e8c1150f0a31e43bd860f080e0fec2df83ad0c0e06c41f981d102c607a458445fd87de1e1c63b8c750f0a31e447886210c3a185c20384050dca1a543498bc718c622743fc84a3095201ac03d8095012e257c54881f705f216fc1d685fd0f521e543eb81b10366204429785570aca31ac5068511102648a40ae489d8f0e31dc30e8407080a0d4c425887782c228323fcc7870f0a1fe46bd88338c6e1c023fcc78718ee319c2ae878518f21dec39188b10f2e1eac63a86e50d26318c34a8bc707de188430b8815095217f603d809512be07dc2fe46e58f0e31dc1f78d7d10963cd422a8c75102a1b9445087970ff23bfc4198565141a01645b68021049d212e1a8835316da0164506483387de35f479a845518ea205437288a10f2e22c43c38c770ef61c8a372c3ef18ea1dec31086170c1e1bac37284f309da13e435d8c6318ca257c25480ef09cd205617b82f916da015c4af48138c3a101c20281609023058c1f7878718ee31d43c28c790ef6188430b8407080206e454887230f6a067c45886950d261e5c5e38c630f5612a404a895f10070be42fec4f901d90fbe31d878718ee187430b85fd07de15742978c668ff7161478d47c785f213e437543ef8f0a1e8c35886b30c2e101c20083ef1522025c0de43ef8f8e1a443c38c7718ea1e1463c877b0c3a101c20285bf075a1d943da88c107de0d441a9879516da283444f81610dd6016427a8c608f6b0eb42df87230eca22bc355c8c3118117f63c287a30d62) (ReplayFast.packedGroup 6 0xa6c076880b11861ea2509c62102b2174a505c12f130604a452681d71416337c0228a13142a204c3c384050c8219bc314863925961b4250acd511ade188430784e71b0212ec6894a138006000447f8787080a00b41f782610c72283e321866e941b38243d54a0b825229344c1812f03ae203e30e862108b915c61fd822905c215c417441d7800600043c3860f080e10141fd8033005e00d40f6826504c22d04322863903ae19bc69392d50232344c0538dc8825f260c0018001025229340fa807b1762010c17a880f11f228243cb87ab01da039427780a31a264b540974a0980861e1c69d83530aca07d43bd86210c3a1f0c4588151022a281c502845e940f000c000860f080e0fec96a802f1a2635440f680a71681203e4c18bb105ea04a452680430f0e34ec1a9856503ea01ec3bd80230052018c40788f191e203b2407c7870c42187430784ef1a26139c22d8641101d281632a8720940707d40a980ed14031f0c45987aa93f7188430e840504ca117c47c43278c76128a0ebc621080e10bc014842b1a2603dc66f8983008a029c6a8412f8c42101c07b89830c3a13dc22e8cde82531e1c4fc8129025e04c438a412993f2075c3c3812b02521c520ebc9f9022a01ec47f87870f0a185c3078407080a10041fd800d00d20194033806b13f603845608b41064e07440998d270bc2075c0b381651a6232bc2d282fb00821d2c19c870305c237543c78627188e1b444ffc2c51d91075e3c28d3d075a16fc0f9877b08020fec0d887d50fba1e7c3cd87e11192075c3b083c70e5e0e5c65743278f0a34f41d685bf03e61dec30b860f079a0c9c0d887d50fba1e7c3cd87e11192075c3b085db0e5e16946984327879a1e1c69d83490f0a34f41d685bf0ef6185c30781671a62169439780410ec20c9c45f8817919e205a4fdc617080e100403381b893f31874203840502b927de348876493eb1a4425449f18a76349a4f7c8810f8927964f289ed087e469c76149ed9d6e3b541618f1493d30b0c6b349e59da23c0c1618eb29373196c4dc49e38c9a0b7436849e19e1e3c7c2598f3693bb3074619841d187525d63c38d3b19c6345c6948c4b083a1b0478a434186821c4a0d9c3ad0365204e4ba88131de2111477e49d18cde014433849bd8f0e27424ddc9bb0cae26f24ddc9bb19bd268632c89a093b71e144ebc63b0d6527563c387850c6a19bc31686b293a7188420380bb01e91eb630387c3116621ea3ccc7990f5927463c2863b0e01273e46787e0939b054c46681b2938b1e1c4e249cb86760c124e4c06701c127162a787109363100415a884b013525d6409844712e921de3c28877136234f24e0c0f9130526fe425800c937b19745d849bb8cb22e324dcc0471af526de3c287871a7e34f4310861d08c2339432b80451af526d62a88710887b1e1430783fb080e07b45a187871a7e1dec310861d08b637b477e8f0f1c9633940e7843d1367181c3918acd10f526c634b8c00935331343608d18934f18fc381489d8f0a1e1c69f8d3d0c421874203889d01ee2edc01780b90176196422e8c4d0ba6346433c86c11e6d0a7e3c28401053e1ad24bac4411e1d23e63c386791a7629345d88cdf0cba01246bd48a98aa21c5243bc6930d322ff221bc7870c421874202826108ba191c337404f809e162403d88770caa154c3c38cfd19f21dec310860f080a10dc2e88a3303ea159439188b10f2e1eac45089a9113a25d417c84f901da03a4374803901461aec13080350452139c45444378aa610dc67c878519fe269c34a8be9109623e400688770c6e1e1c4d6c61d0c2e04144d5c52f0e01013e2a9843719f21e1467f89a70d2a2fa442588f90f0e33f41a8834d06922e4c62981d1009e0bf4006489d8c42101c202804b113a0982027c78719fa18742028353069228cc0e8804f025e3a5a4d4c8770f0e18dc4ca49a7886e26962a9899b9d46007471449998f0e191c12c86708f63143c0cd45898aa610dc67c878519fe100415a8be90f6225d44218589155d1ec62a9843719f21e1467f8401056a2fa434a85e311f2188420380f901ea01bc011800d0b122abc21b8cf90f0a33fc2008553056a2fa434a8db91c52067c0808e7a8f3b1e743d848778f0e33f467c899917261964712899b0aa63a8421b8877109623e400688151466269c72589a50296008c6bd49a7804a00c46bd82431d8526963c28cff080210dc2a9887705621e1c67e8cf913322e4c32c899b109623e400689a51cee0e3c64683a1102a28cc2b2835104d21dec307840707f607b459583c70e460dcc3c988ac934b154c3c38cfd19f226645c986591d42183c20383fb02c6269c76182431af6009401189a4934f1e1c67e8cf913322e4c32c8e770c1e101c1fd8031005a269672581e91bda070459549a1808635ea4cdc78719fa33e44cc8b930cb2154c21b88771096100415a88f90c2e183c20383fb020203f440a8e25037239dc72581e91466026c0a58b2b134235ea4ccc553086e21dc4258401056a23e43c38cfd19f2183c203840507f6099c1318027001a266465f8657133639dc07e88151c9607a402e8b2b134303bc4cfc1c11bd9266e2a98877080a099c1318027086e212c47c86e4933310dc2008553056a01ec01c878719fa33e43bd805700b225d451981f705f213e4076856506a623c647887aa90ef))) (q (ReplayFast.packedGroup 6 0x58406f81db1306014c07a82b90cf2028c7128db7033e074a0edc0b711fe0bd417882eb17622ff4623929504f2003206fc05500b2260c17a8bb081bb20843f187c10f0a34f41d681f3016e1e1c69d877b0c42101c1a6829d149a0bbc2fb85570ac2349c66f89f9025a04cc5a081d1079a0fcc0ed80a301ea260c06f861d080a0f9c17a80dd1762076c02c8b41025a3a5a06fc7871a760bbc2b08cdf0aae349c2fb87c1053a29341a688210fc61e1469e83ad03e602dc3bd8d93025a04cc5a081d1079a0fcc0ed82f501be2ec402c8d4c85df1e1c69d834d115e0af63bd871e8573014c02a89ba853b0d340f985650212053a05bc0b705371e1c8d0429583ea2732123c7870e250796033800c82ef22cc3e1412f8c1e101c1fd80fd020207a2094c82307e5039e20380651391039630b8407080205d40dc40b7816e23fc3c380e501ce00340948b41026a04dc38a4129825229343c38d3b06a615943bd830d0f0a34f420080e5016e23fc073800d01f6185c20381b915820eb42df8129149a03fc0fa807b0ef6183c3eb88c103621d840b3872f0b4634c2073c785080e0fec034806500ce04bc17080e1188e2d0405289830112021c02786b510ee3b940bb8ec481cb04a40728a4d01ce04bc05b88ff001a07943c387850c3a185c38281050a5d0796307840707f60bf408081d103d2045c5a0412f8f0a34f430b860f08020fec034806500ce01ac6ea8041072e16946fc8caf0e7634c2073c0e5016e04a452688ff0c1e101c1fd80a303da2d0408b81c103a2039c006806900ce398c0bb8e5e81cf185c203840105fa040462b81b91bfe042456040e591fe0fec07382b903ca0394174864b0d0e0a5409782c9048d0a560f283fb01ca0ba407380b705721a1c32586cf099e39242558dc90c1e101c0f68b41056e01a43c38d3b025229341a9856503ea23fc3bd803902a200343e087c30f2a1e5c405882305360a7415e83f3052a0aa40e642bd8f0a34f41d383a118ae0bfc657429d838e0404719429597fa38dc20282f1052a0bbc4c18e4f1762015c4ea8262853709a403d87851a7a08041518bfd07560a6c14e82f110ee49ac05740e5816e039c15c87871a7604a452683530aca07d403d840501460af401c80ef02a2260c02d805d0f8611543cb82630f560a8c07282f117f90af607382b911fe04bc15e82470c8a0b22123cd591c7210147258265048d0b2631c8632857b1a3434081cc83cb039c15c82691c721e1c69d8129149a0d4c0fa807b0f0a34f43bd8c470886394c16582c9057a37241b9812f04020a8c5fe83ab03c9110e325926e857338e471e81771b920ae462391af07a3136c2e942b99c7238f40bb8dc907f60b8c26d864b0d9e19ec5ba81cc848f09245d841cd9c92393c31086171c82128c244804e82ef0fec05182c105c2311a073ce3907f6039c6e4817705c2282c71e41778f0e34ec0948a4d06a615940fa877b02ee00e40a887c50f3622dc50287871a7604a452683530aca07d40bb803902a21f0c3cb887b0f821e5440587d70c1e0fec20380e703da2d046e48e451c72101472581cd04c615d471b41cd84d21e1c69d8129149a15940fa807b0f0a34f43bd820105462ff41d5829b053a0bc4123887713062ec402780570126337c56084430b7e06c40e4860682ef01a430783fb080e039c0f68b411b92391471c81290c4203dc4fd812f039a260c31c82b705d2029c32091a881cf38e4722812902ee0adc07389fb025e0ae431c82a305ae084c729823d04421fc43c688950d89039e05180b70f0e34ec0948a4d06a615940fa807b007203bc0a8898300b601743e1823d08721e5c11087ab0fea039c3c884ef107a107a15cc3fb05c638f415b8e391c8a1e1469e878713f604bc32086390ce246a411e84ab04421b3c3f787f10cf62dd4341878b0f1a393c7248e571002149c39d827482ef019471c87871a7604a452683530aca07d43c28d3d0ef6311c1b989fb039a195471e91af057e0ae432086d10cf61a0c7278e570eb605da1b9c0a30f0e34ec0948a4d06a615940fa807b007203bc0a889830f860bac3cb87ab01c9073605b812911fe27ec09786390546003410b82ff050504be6ac8e39080a098471b8243176102de0948a4d11fe000409781cd005e00ac01680b90176311c68985d3016e391471c8e53235e12cc724868d050e025424040b7825e04a452681cd016e2d0405d8d130bca02e462383d1005e008c01689fb0caa028c3c38d3b06a615940fa807b0f0a34f43bd8617080e100408b81d10e4222b4457879f0f2a1f843eb81d902c606e456085bf02ca06cc657810905f6315a0e6c7871a760d4c2b2877b0c42183c20383fb01ee0094013804d009607b44dd86791682392c6f68ec3039a070473b8721115a1e7c40c837305c23b84505c2c1188d0dce3c28d3d04d20e3c65783a106e504be3c383fb130604bc50580390046009c0288cdf09ee285432a8a0d188e0ba432086370cdd28363c38d3b025229341a9856503ea01ec3bd82eb141a03b250ac983025e282c0288cdf09ee183c01183fb080e00940f68b41004e00e42028263142a0b8462380a51436375492486491be9286e505802707f6008c4c18039025e014466f84f7080a098c50a82e1188e00a450989e4942b08040948a4d03ea01ec3c28d3d04d20a8c5fe83ab05e2) (q (ReplayFast.packedGroup 6 0x21dc2ab8db903ae247a2abce7b1b72067c71445278f0a18ec34086b289d749cc37543738c42185c1b980770aa612941d5448f958619645384443816e1e1c659865916f50f9e0b4816516790f3605b86db0d8239ec7a08f230b0a34321d5c401053e0ad21b9c4010c010c361868a88869b3b3472f8eaf06930dc4139430f8c961b3a186c785189a310436b8c12825b05a474140dd8c42185c2038401025a01b403980f5037a037402782ef0aa60a7a177c4011b720acc15ec1d7123e02144a341d78102020c53d40dd80ea188495e80dc8317193c31940dd8c2e188406e40df8cfa1d4a06ec9bd094d02de20080b70c2e101c06e81bd1581037605b8621080e101420083fb01ba04540c580f9251e260c52680df009e02046a6814b1b1d074635a88771b71037e31080b701be185c17784a68317037c3c28d3d075a16fc05b87871a761dec310861706e629342b283530316162415e84a6831707cc3c28d3d0b7e0eb401c818b1a3607440eb81b1016e10040428bfd05de0bc62a982b485df1e1469e85bf075a0dcc52687871a7615941a9877b057b1a44177876483af1f5c3ca88af06e629343c38d3b0aca0d4c15e41d39cde12346cb41d181ba045430e860f080e10141fd816303d22d040b383491a61062e06f80dd022a1e1469e83ad0b7e1e1c69d877b0c3a185c3078407080a0fec2ae818b02c607a45a081671a6216942d0872f0a0a1d84462879710ce1494085830c83171e1c69d87851a7a037408a83ad0b7e1874203840503a5037e06e81150f0a34f41d685bf0f0e34ec30e8407080a037c0b181d10072062c68d81d3861a15740f983530216054c46681ae8317037c0c58d310b32187430b852e83a3037c0c58d310b3a2ddc1fd8401080a037408a928f149a188420380b701f2260c06f818b1a62166403a88ff0c3a183c00681d105e2010c5d888df03ae199c2a881d31a4e04645a042f18c42101c05b80f91306037408a861d1a9a281c040815b0b1107461fd8401080a04549478a4d0c42101c05b80f9130618743078cdf11f201140eb8d770aa227c46b7418b81be01d406e811511fe1874307840707f6062c2eb85db0baa344c5a08d2703da031c2688551020600320d9c109061d062e3c28d3d031632bc39d81b2831715ec06f816301ba045430e8407080a04040ae818b149a042462b82fb0f4607420e9c60f022a0fec20381ed0f0e187401789b483a3183c06e811507f6101c06f8075033a064c0f688ff090a031c006418b81ba045405b861d080e10140ae8d8f031629320d9c0df02c6118c3c28d3d075a16fc3bd858b10da1e7c45f876081bf037408a80b70f0a183c20383fb03d22d0406f8d3102ce176c6cb8373149a045c0e8818b0212315c0d98e830d121d320d9c7851a7a1cec17d8cae83171e1c69d83530aca1e1469e83ad0b7e07cc05b877b0c42101c0d787d70f2a1f0443c81530c0e00e407189c081bf037408a861d080e101418680df05e2346c0858dfe81bf0fec30780dd022a101c0f48b4111fe10040e28165195e074c0c5834d1a360dcc526810b03661cbc1cb807701bd0dce06e811513f10d3606e8115080e1874202834985e20c360ae8a4c81bf037c00642f187f6183c06e8115080e07a45a087851a7a1e1c69d877b0c2e15941a981191a4e143c2d1872f075a16fc178418b87f6183c06e8115080e07a45a08165031632ba178c76105df0c3446041b38f0a34f41d685bf03e602dc3c38d3b0ef61884203855d0ec2230446288c90f2a1e5c3cd87c110f2219c3ee86070a5206cc247858908de344c27784eb1306337c07c88db00aa00e45d88a4d06a2054a175c63b0951062e08a861d080e101418081d102ba062a15cc401055e1e1402786b510ee178a0e9c40107f61a34344839681bf0fec30780dd022a101c0f48b41038202dc47f840508020ae40e9804f0902274c4c180811b12008c016928f1a9a098406f8a4c857303740e080b7057236240cf8dc48573045447f840508020fec011802f005a4a3c4fd8639053b190c31941d387f6183c06e8115080e07a45a081c1016e1884202840103a623143cb829d004600b407c928f04c2260c5268bb1141223e214ec0b71b1200646e841d3816e188430b89f50f0a074a0c5c117149903763c28d3d075a16fc3bd80dd0f2a23044fb818b016e076e31086170951074e69e83ad0b7e1dec3b2418b8aa602dc200804f03160ad45fe8877032f02146dc418b8aa602dc14f4131804604c2099c077001904c6037800c825b1a443108617080201cc03a82b3094e21dc02741278a960cf438a40df80862ec206ec1f3016e1e1c69d877b0c42187420387c1115e0374526856506a6054401c80f91306011466f8a0508c1037630e8407080a057445780b70f0e34ec3bd8621080e037c693855701ba260c07c82b900a62ec41a8872081bb1e1c69d80df1a4e037462b812d02620d440938bb08263037c69388af0f0e34ec2ab82bc824f101c202861d02c200e42e887871a76155c43c87a90f0a34f42df81f311fe1dec02c8cdf09ee181c0cb80eb0bc234c40518b41024e03840c5800c825b02dc47f82f505e20bac5d88bfd188e4a5413c881481bf20843c28d3d075a07cc3c38d3b0ef604b4095813302622d040e88349079a0fcc06e8c570fc607cc05b87871a76188430e8407080a) (ReplayFast.packedGroup 6 0x1945a1899f1ced021e04387850f0e34fc1d5856506a600e456281f30ef61c8c45b88810f8a054408a82f31dfa389448186210c3a03742fb8db708b63c3c08181a919ca10ec21e806d23420fba043c7850f0e34fc1d583530aca1dec39188b1116622841798efd029202dc310861d0c2e2edc17b8105010e03746db845b1e1e339421d86eb0d2212442548cfe810f1e14481805b001a021c0448c010d6a17921d5c0390f0a2b140f987871a7e02dc3bd84070c4218742028a5102ba0eac22d805500b203744c38bb700f60be427c865906a203b417987af0a92220469588b70f690eae3c287871a7e02dc672865706e7389400f8efc85e71e1430e86170a5e16ec68f420389ea195c2b08536839b1e1448187870c4e18a431f863b0c6e157417981cd0dfe31641018c0110960dcc56283ab137e144438843ab8f0a1e1c69f80b70c4218742e88a510212389432b865919ca2edc028846086e71e1448184070c2e100404880970372261c081800d0756166424142038f0a073437f8c590c7e18dc179855d0f0e34fc48184070c42187430b84050802180410181b900ce040c0068029004e116c13183728c031e143c38d3f0c421874202826708c20dce5db89bb0c01080e179863f0c6e0a3431d86210c2e1794251806b01321e1456281cd0dfe31643c38d3f016e1b1467286571d4238941018109176e014c52841cd8f0a347c1b981cc8d8b18fc31b87850f0e34fc05b804d00ae07345db86ff0cb23164300c2031d41179614687850f0e34fc05b8cff1316028434b8f350cae19646728057176d0bce3c284070c2e10042f282f3037a300467f818b010a2b121b9c6370c7e1e14300802906e622744c346018f0a1e1c69f85d114a20d4c0fa8637016e188430e845b19ca204c27a8657004a008c7128efd0a4210f20e6c55d0c7e1e143c381050c6e18ec69f8903016e188430e89bf001a30040e6845b19ca195c7508f3505320a446db80691dc107362ae8785120610143c38705020a145c28c863b0c52101c30e86170c1e03742a4806b01ce019c0ae81cd1686169452881170e9e0bec63c455d8c6e1e143c38d3f016e188430e86170a5e347c2dd86570cb233945db845b08c2016402b803914a2261c02882f9016e13e43c287871a7e0d4c2ae8903080e185c20080dd00f6280c0858ac50372178603386e48b77389477e851f1e55155e31b829c89e71e1c310860f09ca138432084290cdd0eae3c287871a7e02dc20386210c1e10141fd83730756009c012802304c613840f68bb71a322d0c32c80a71bd90eae05b87850c421874202826708be2edc4dc8ce486e71e143c38d3f016e101c30e8405006a00cc014826302be2edc4d08a5083a30a44750418b8f0a074402740dd8316037420586e485e7188430b84a5095219fc4ed42978b7e0eb43b281af1192076e44087dc83af1a34319418b81ba102c3c3878508020fec0c581db072e154c0eb86270e060bfc00641d78c2e100420381bb016e1e1c3c2877b06e6178435a804f09e621dc2ab8db91d462b0c5628a7b03ae0a5c2dd82f3123e1b143b241db8c42185c1d581db0c021a2433e84a68c03188430b89db0951123e3c286270c5a194c322864b0d661d4a0edc3ab0082102c0ed867d0c02194c322848f1d8518062f28632891f195405b80410756076c33e87870bca180430b8401080e06ec205840507f6194c3d98d9f1c0e067c24747539d923b0c36bc6db1d890eae39786d70aa60eaa36bc0b7009e13cc30b8401080e06ec3c387850ef61ad443b85571b722b0c5628a7b03ae16ec3ae82f3123e1b164608795113e1bac32c865714e2236c55446019b2e154c00c8e5a8bc3188430b83730a4e12a21b9c5e504fb09f431942f185e22af4550816b14d10bc61f38b1902ce32a2175ce7f0db639da0c5c3730bc20bac30b8401080e06ec310818b0d021a34253804f05e221dc73d85571e823c8c2c28abc85e30dcc0c5868108020bc20c5c37301ba102c144818b0bcb100431f863b056917863c2868b0e9d0bae1b980dd0c42185c30785a50d1a0a2414585e105d6185c30780dd0b46102c3c387850bca1c022fbcdb71cee067c71245e188160fec1d584810c7e134426786330ca60ba21b9c3730c2e037420587870f0a183c2f0874f0c521a2438085a10bcb144c00645e196ee00321b9c6170802101c0dd80dd08160dcc2a985e10bca32a455081670bee2c622f2c4010aa6185c20381bb01ba102c2f28abd07ce17de097800c8bcb10041578785080a0fec0b48ac514f61cec7768dc1051e4a422f0c401055e1e146cb8e631d06396c1478c0117ee1cec5e843738f0a1d4206ec40101ba01bc30083728bab05ac74140df8f0a037a2c4c7850c2e183c2d285758cfa1d3a1b9c0dd00e2185c3c2862106e611e625286b486e701c43108617094e013c43b8f23061f36e42458efe81bb185c200840701ba06ec3c2862107f603d41b9857500ee0bbc23b847308f20c3c17385d513ae16222eac6170802101c0dd80b70f0a1754562869514f5175620380e10c4203d405b87850baa1a544c38c4d1a3201fc0548d888bab02dc5f88bc515ce2fdc36081671cfd16261fd82e70c42101c07a8ee51b7237c479e82c512ae2a2403f8bc485df1e1402786b510ee0bba2bac621080e03d430b8401037601e429384a7009e))))) (q (q (q (ReplayFast.packedGroup 6 0x376420380e11dc23b4431686210c3a0fec2ae8ee905ce15b475786531daa116c21f8571835a25aa2b6c40701c210041fd924900822bbc540839702ca30222aec3fb0ba61b3c32682e08a9307cc085834f02a514de37c86328a431b1c2348513a4222262288d1b504dd13d6207819b0a3617c40f644ed89fe170c31244978f061ba20dec1fb037911e6082851a887b0eb43b14429882213c424b43e7805603321e1c06b08fd0bde2b6815c852b3cdc1618ec2849f188430b84010566129c177424d8786088a101c2cf0515037e2c480de839f0abc23c41cd80d200320dcc681035318f4913418b8c9e47da0adc06b013502ee08181e48173042c2dc8294810f02a46fa4059914e014e44087ae809b1e143c38d3f016e1dec043865500a6174452881f506a6159439188b111661eac450805900f602e4025898705f213e437480ed0d7601140218ce5176e199c0268d190ae206a2026c6210c1e10a4273404b8f0e101c31080f7009a012c33c40b980b201ec3c287871a7e014c2e88a5106a6021c32a877b0aca1c8c45888b311421eac0fa80b70146039c4c380b90176313468c82ed09da1b0437440e785f213e407440598f0a1e1c69f80530ba229441a980870caa1dec2b28723116222cc3d581f5016e101c30e8617080206f45628055130e0be427c805901ce028c01780e901d602040228cff02b63392073c0b70f0a014c02a898705f21dec3c38d3f0ba229441a980870caa159439188b11166228427c86e90d76188430783fb01ce062c019803109ce0ba44d441a98d8231320c5c18b01b637140a58dc88317363c0a58d9281cf1e140298055130e016405b84f90802185c20381bd158a1e1c69f85d114a20d4c04386550ef6159439188b711021f1445888b310f607d430783fb1aa235346aa81510352045430381ed039e2d0a02cc0b705f21dec3c287871a7e014c2e88a5106a6021c32a85650e4622c445988a109f21ba435d87ab03ea101c310860f07f600e40148027004a008c07581ed09ce0ba45a18d190156313202ac4070c4203e401180f480a7021c32a81cd0f0a1e1c69f877b080e185c20081b900a6039c0de8ac500aa29441a985650e4622c445987ab1142016446d899480b307cc01c8655016e1e143bd8401130e016c17c84f90f8e097410180ec80ab1e142008617080e039c0de8ac503e6021c0dc8053007219540e687871a7e240c310861d080a057402a8059130e2edc38083510a5e03fc006818b00fe02046008cff257a01dc90782ae831702dc27c82f90ef6188430b840101da1ebc44087fd114e093c3e382010d220ad4254818a81cf021c0dc8053039a266401c86550f0a1e1c69f8903016e1dec203861d0c2e10141fd807b01ce29440ae805500b2261c5db870103ee0be427c83510a5e03b407f87af001a220403480650ffa229c170824d0dd2492462640e780f606e401c80870caa1e143c38d3f016e1dec0fa83530aca1c8c45888b30f56039c401898681cf1e1c0dc808700a6073402b899480a7073404381b9133219543c287871a7e02dc3bd86210c1e0fec67286790cde13d42b086450c820bdc0298a5100ba0d4c077872309ce0ba44588d19189a22cc36082ed11421ba2029c785120602dc310860f07f62054029806b00d2039c032898709be0b845a18d19189a02943608df485ef1004202808703721e1c33c825d039a1e1433787030c82191448180b7080e188430e86170c1e0fec0de8ac505ee29440ae881500a603f44c3843d10aa0abc03b806f00e609ec13c84df03d632d42c48c4d1a320f9c3608e7e887b1e1431086171802275403f818b1b72366c253829100ee368a17bc08703721e1c33c825d039a1e1438187f91206101c310861d0c2e052402e80f50a5e0414006806f00e24a5425282b91801080e03f8691056a30020dcc2030f0a1e1c69f8407080a18740b08a5106a6021c32a877b0aca1c8c45888b310f607d40e68903016e185c20082f701ba10f42128d1909da1c04297850f0a2234dc00685d700ce181c0dc85b3158910f604382f70c8a10ee3c3871085ef203c10142f38f0e190c38842038f0e021c0e68a0e810f080c2008617080e021c0de81b900ce07343c287871206187400681031355080e2008617080e021c0de81b900ce07343c287871a7e02dc3bd860f07f6000c2e88a5103ea0d4c17b80390052009401181ed168610ec67284f50cae080c7128e4b0232045c8e8843d05e634ac63c85211a3e0bec3d8443b85ee00a41d540899c9614ec795408781121e143c38d3f010e1744528800300022b1405b84070c1e0fec0148025004607b45a183ab19ca195c7128e4b1bda042c08c81c105e6347c6958e770a1e064a1d5c6210c3a116a044c7850112021a17bc785011317445288785080e188430e8461136e33944c38813005e03da043c7850f0e34fc48180b7080e188430e8405010e05842308a5119ca26dc32b8813130e38941798d7b01ba03dc0a580651c9603fc00640878f0a2b140f987871a7e02dc3bd86210c3a00e41d583530aca021c32b865919ca2edc22d805701ba261c03d82f909f223c2043c7850f0e34fc1d5856506a600e456281f312061dec203860f07f638941798723021622dc68f88810f8a054408a808701120034081851303d239dc69b8167168502263c280e700ce) (ReplayFast.packedGroup 6 0x11cc23e80f51b1206ec6e686b10e9a0acc6f88df9072e0bbc14980c386e21f0c3998bce816b12ac13c856d0c5a189c3c286210c2e183c23180c100ca01b405a80c3018a1e7c26f865301be1acc253875300823acc6cf8ec5091e122c1498be281bf09e42b684630c5a189c3c28401051a0acc358848708d2213c43a880704e609c41b480df0f511e7e13c856d0c5a189c3c2864d0f3e1acc3a980410e9e1d346cf8ec506d215ec24682930f651d4e23186170802101c0dd824f0c42129c3c2860f07f60e5c2d287b50ea61f1c3e28961152a32244218c8a8f8b118c3e285850f151f1e3c287c68ea71ed431084630c2e129c3c2826b0ea6309439a87d68f6b118c30b860f0b4a1e143da87c50f1616143e147b588c6185c30785a50c42129c3ee87d68ea7118c3e283710f150306310860f0bee1392059c0b3018201b403886490ea601043288eba8ea701c4793806d0c2e10042038065037609e42b683fb072e09fc360c65105c509fe7378f2906e2185c30785a50f0a09fc3288ebb05860ae66058733182109fe05b830d0d82325a060c0b31bca01ac6c4801b1bb902ce13c856d0c5a189c3c286210c2e118c3da86b304fe019403684a70fc202cc020874f0e9a0da42bd80c1009e11ac4278875100e09cc13a81970d861afc67441979b7a0a4c79e40c18c2e100420381bb0c4e18b43c286b304f215b41fd872301820adc17192370ca612cc6d6848d1e210306313862d0f0a1acc391846304f215b406082b9032e48dc8f386bd1b72021454241978d861afc9258ab30d32065a15cc6270c5a1e1435986210c2e129c13c8407049e21dc15c80f91d8a094c10940c184e6201c43a884f08da030435e86c317811c8e6de848d1e79030605b887710222f12059c7e10c2e1004203806500da06ec313862d0f0a1acc3108463094e09e42b6860f07f60e5c2d287f90ffa1eac391812d016603043a947238c4e18b43c286b30c42118c30b84a7009e1c8c3c647fd809e33bc6438ce70d7a1e8a3fcc4630c2e183c2d28401080e06ec3c587c506e216146478ca3153232a45e586bd010a36f23f0c06d00ca189c31687850d6609e42b6864d0ba60adc05980c10ea601043a7874d1b3e3b141b4857b091a498413a475388c6185c20084070376093c31084a70f0a183c1fd83970b4a1d4c3eb87dd0fc21ccc3a08c8a8fc31e146778aab19e6210c4b847dd97921d045f047d788c6185c30785a50c42129c6e08e831e82470c1498bc902d62b823a9c4630c2e183c2d28401080e06ec31084a70f0a1e2c3a987c506e216143e3cca31532329c42189648f8b074c73d475388c6185c30785a50f0a1f0c23287528f872f2c39a8bf48f1737042468f4084ff189c31687850f6a1acc23182790ada0fec2fb82e71bea37c43c5806704fe01046ea86470ca637b46f086db09662fb414885531ba109fe13c856d0f6a118c2fb83fb05ce37d43c580671b9a185c307840104fd1e2e313862d0f0a1acc6f884630c42185c3c584a71b120b0c149848d17751ed613c862d0c4e1e14200879f011e1ac490e427f872e16946fc827f06e21614647479f84f210043cf82ae8f67498413947b188c6185c30785a508d611a43d5812d825a1ebe36186c1016d04b618686bd181a2a143a0812c8f5739fc2c28f448f530d3416187a39cfe0dc47a2479f8c4e483a3cdc94d12de02ac49342798c5a1e1413c879787221d3a3c5c6210c2e189c31687850d66129c3078d891bca37546f8864d0ca612342728df51bc212cc30042798c9201dc30b80730c1e1694203806f01c2100403481bb0c4203d41fd84e504f239bc6f28f270f161944174478b8f16194475d82cb12aa253c35e89568f171e2c05380a915ea1af457d427980ee185c039860f0b4a101c03780e100d2188407a83fb04f209fc25c84b51cfe3d1478a85850ca60ba43cac791125602ac4a94791814e02a4579427f9bea12cc3278de084f301dc307806f0c42139430b80730b4a101c070840100d206ec07a878504f239fc6de8df51e8a16146858ab11a1a25dc596873500fe02946478beb04ee30aa13cc0770c2e01cc30785a5080e01bc070840100d206ec31080f504fe37e4741878d04f209ec3ad878b12c6059448d478d9b8218b431387850c42185c35984a71e821234300478b8eb60294540816718551d6e5988b2f0d7e2bba13fc06900ee01cc13f87538b0a365c3c286210c2e1294733848b009e1c8e3998cea84ff1e146838d0b1a1a1afc39a8c2b04fe323a37cc6ed1db91ba631687850e9e063c3a646c58cae3422333ccf319de1a545f04601809e1e1467486bd17be1a5467545f78c5a188430786008adb18b4310860f0ada01ac03285f70c03157432584e08bef15b40328dd900d63b643218ee11da2188430e860f07f63ba427282e70972193c76a845b087e179660a8cc90d7e330a2b6c6431da218b431387850c42185c2008da30ada3b64252848b0d623b94159864f1dc23b443c286210c3a3b5422d843f197a2f4c34a8cb88ba3194c171456d8c8618b420386210c2e1004038807501ea37640dd85d10aba15b477484bb0c9e3b522e8c40100ea18840388da30c863b84768862d0c4e1e1430e83fb08e611f4358874d1dca3bb41cb84910ba2133c76a845b087e32dc65e873b18f51746310860f0b77193c273456d9cc6)) (q (ReplayFast.packedGroup 6 0xfec1cb87850c9204bc7948e6f06e206ec15c808a83770fec360412f8c9210041fd83970c5a189c3c281bb025e1ac4359848709260a34138880710ea213c234846b0f621eac2c282e30966194c735412f8c9e06ec32486170c1e169420083fb072e188426f812f046509e679e84b31e2108ce1fd865105c6302c39e8c12825f1e8c1b88e7b1cd612cc097864305d506ee324840107f60e5c31686270f0a06ec7a086b10d66121c249828d04e2201c43a884f08d21ec42e88554837719243278f450c42183c26f8555025e1b6c3218f3a825f1e1436385211a22224c34c8ad28187185c30785a508020fec1cb80c31dda3b6473185850c923ba43d7812f025a323a097c6210c1e1d4a096c7af24961cd468640c3856e185c20083fb072e01e4317862d0c4e1e1c3c2861d0c9204b406186b10d66121c249828d0f62213c43a880704e61e8c161834d0e0214bc082800d04660c22096c6170c1e16947948e6f1e4e0dc416187af1d761e7c0c440c38c92185c30785a508020fec1cb8621025a030c09781bb05861ebc0c484df0f3e123c72f8585194506ee3c28f3d0f562f2c6518695194d06263c28c8f192e1ccc64a412f8f4609ac1b882c31cf6397c32386530f3e0bac73584b317d904b620085530561030e32482b700f218bc6fc8f4505863b34016879f0183003409780d6816b1cc465340b38f0a013c6458733190d02362448e6680f318b43138785080e188430b860f08020fec13c856d0166028c2ae82e700f21d3c3a686e903120234035847d08ee03d40dd86b105660bbc2ea80790dd201042ae87c2811b01e437480410c5a1e143a783690166028c1fd82790aba0b9c05a856d0f0e03047938ebb058a191c32982751e3e3c2440084bb117a30b461788370cae107a03cc0b301460fec13c855d05ce02d42b6862d0c4e1e14310861700f2019c03a8db101823c9c162808d0d66129c791923f052609fa046c2790ada02d42ae807900ea3c9c05982c5051a09c440088bd106e02cc13c856d016a157479382c5014603041fd82e70f0e190c3278f1f1e1212ec20f8c2d0cae30ba045c04d18821cec60940798166028c1fd82790aba0b9c2b6862d0c4e1e1420386210c2e183c200839701161acc03c806b01ea06ec09684e708e611f432982ef011a030c16287c5016609e42b6855d0c1e1884051808b0c4e18b43c286b300f204b4273865300d60fec173847308fa10041cb840701ea185c0dd82ef0186087404682c50956001c18483210f1a487a096c6170802101c03581bb0146188407a83fb072e038417387850f6a11dc3e382c5025a0c3413f894f150230243ee807f1b811f1e30b8401080e06ec73f87a3032e29cc56f816717951ed630b8401080e06ec051862101ea0fec1cb80e105ce1e14177808d0bab0b1413f85d5185a30c44a788431501175635e8955014e2bd213fcbc10d7a2ef2046c6170802101c0dd87a31b7a065c5e48a73010224ea03cc6270c5a1e1404586b3080209e41fd83970166028c2ae82e7016a15b473780c11e4e3ca403c8f23058a09fc1b891e7011a301a045c0b3014609e431686270f0a100404580c100d611cc3da408b8f8e100413c83fb072e101c05980a301c21574173856d0f0a185c045806b03761f5c18687e1025a1d6c6188c2b0baa30223f0c7851e8a1e8c15c412d861a04b435e8c3c8faf09e42ae80b30ada0b1416087c28117100413c83fb072e02cc051855d05ce02d42b68f2700f2022c13f47c784f218b431387850c2e183c20085a508ee01ac3dac6b10565157605980a304f215b431686270f0a101c310861708020fec32685f70aba1b34035807508e611f407a81bb0d621d34159839705de030c10e82c10f6a1f166068a7d1822210c4a447b5816609e42b6864d014617dc03586270f0a18b42ae84730d621b3403a847d0e9a100415983fb072e101c31080f50c2e06ec17780c3043a0b04255800706120c84112878d8fea21d43d280af01621e340b587411d051e363c28c3d187e210c541421d9b3e0a4c76240c3880e028c07080c305822eec5df8add1772479c0b58e7a81871e1476680c31cbd02d605980a304f215b431686270f0a0fec23180b50bee0b9c3e280670dd208743e386b30f6a093c0cb82c50f1a30cc61887331855093e3eb8bf0843b02cc05184070c421f1403380f50dd20fec13c84630bee0b9c05a856d0c5a189c3c28401043a063c3e386b3049e1ed43eb81970f1a1f741628c088fbb09ac39a8c308faf18842318617094e2f7c5f68bbd0d7e1c8a3dac7c500ce188423186170c4e18b43c286b3094e02cc05183fb04f217dc173856d09721ed4391819705822eea3e3c61708c61f1403382790c5a189c3c2862108020acc25286b08f8b02cc051827908c617dc05a856d0c5a1e143d480410e9e1d341b4857b0f6a11b44278875100e09d416287c38ca23b223dac4b9096a3b243298f148f53028c1fd82e708c6185c3078401072e16943d487b51812323c16287aa8f6b118c30b860f0b4a101c05180e109721eac58880ab18151ea623186170c1e169420380a301c21e143d182c509721d6c6198c311856175639a85d48f3f1884307864d01bf194c26f40b381be01c431080b30c1e19243a9c64f09bd037e05980b504f215b431686270f0a101c310861708020fec6f2806b00ea) (q (ReplayFast.packedGroup 6 0x18bc3c383ef08ee2dbc449865b114f196464147799a2e30bc35f8d0e8187030c3bc86510c5a1e141fd840508021e3c02083930e9d1de6316878501861d3c3c3861d0c1e0fec32486430ca2193c1718393008237543bc88a7060203f445448a78c92190c328864f0ef218b43c2874f072601047648eb71d86229c190833d0e1e22bc45648a78c9e18bc03c87870c3a183c38a8811a3c615423bcc62d0f0a1d3c1c980411d923adc761874d0af60da403c862f0f0e18843078597020a137c75d83ef08ee12cc2ea8779246d052e25582b70ba5030e0618649029637643278eed1dd2189c3c38785080a10041fd8ed50c86194477082e30f1e204438a8321067a38f44538edd0a7622b4459c2fd0e0522b603c862f08ee0fbc20e85d50d7e1f82453c0790c5e10041fd8105104611dc1f783970baa224c35e86bf1159224e2ea8787091e1cd45b78cab0cba3202247c7870f0a123a408c6510c8601e4317862d0f0e1874307840107f614c438787c3072e2044080855108ee0fbc2cc85d5057e12142558423107222ac44a880b1087227445086c690171e1410d86bf175e1ccc5d2414b8ca2052a3f0cb9f1a4a33322eac787016e26ec405865b19c5052e32783fb0c920b8c2ea8101018601e4317864310860fbc23b814b06420cf438788230fc2224c19988a7083a22c63768f0a883b1fe445788ad095610744ee86bd183122be71c853b1d7d22b611287f50fee21d440e883d1136107c36386570cb648223fcc7870ff1229e3c28f0f1c963cac29d8c3b186a30e435e873505711f863f088678dda46720a5c1010c8611dc317807907de0fec171862d0f0e187430787150612204429883690aa2166424284ab1126052c44e82b91142219c62148a18cb2196c60d42b98c5a189c3c28f0f084620dc45e880104de0a3435982b8913f3b243fe8f36913b1e145b08b5f0e662d620a5c10100f218bc202840107f60a540a582c3001a008c0afcd630022381a0a5c9ed020211dc317807907de101c30e84051d92394c3fe800d0046057c6c084451c5a052c4e148938f0e3d143f08f3b104221de6218b5b10cf197460c484380f218bc31686210c1e37e427384850b321bb46f448238c5e166428d4811820200ac40848218c5a189c3c286db1e821ac424e8f05003637022eac6510ba91fe661b8b570cb230d22eac7f90caa10041fd83970c9201e431787870f0a101417185d5025e20846088c0f181a304c39986590cae302c5a88c0516ee0994028800c904319243fc864f0baa10041fd83970f8604bc3078407067a07a4387861d080a27b441182c3104238e435f8c9d162604640ae8a18904737d473f8e5310462ddc082919d0b0614ec64d48239d92195403c862f07de11dc3fe8b6e904319543c386210c3a02dc659865708b63212401c7af19221afc64b45d587f610041cb862d0c4e1e142028ecd0fc21f0c19082250fde22f44008271051a1acc7a082910ba91f0e32787870c3a183c38a87c306111fe6328840107f60e5c324878705c6190c3278f3b1e6e39dc14a8ec31e1e0dc413a830d1826303440083210d7a22f438a88370ad91f7619083088f8b189c3c3878523e11f0e07e81050aa10afe3c382bf18e6317432c8c5e861b3cec73b837123a50afe3c38b6916d6195c5b240c381860afc6ec86490ca23ba476c80790c5e1e1c310860f07f60b8c321864f1dc23b5426f84b302020fbc23b87c30fad0afe06182bf1bca19443248f2700f218bc3c383fb05c63aec16186430c9e3c7c08083ef08ee17445a98b5b0cae2d7215fc0c30c9201e431784070c421874307840507f6190c328864f05c6137c18687b5057e04041f784770fba20644f0880309663adc3e2836904ea200445e87ef044209243fc8d6e8f8b193c3c283090e1e1f1435e8c0d0e6a3112401c6430c9e11dc31780790ca20fbc78a8ec910060da413a8801117a1fbc3fe822090331e146198c31102b1cd43999236857f190c328864f061a0fec17180790c5e1e1c14a89ed0fc204041f78477057e1ebc3e1c7c30ef31afc5cb8d0f0cba330a15fc6430ca20a5476482bf00f21ed408088030ca23b24321864f08ee18bc1f787870ffa1de43f3cb971732195c5bf4779901635240b1878509621de446988810fce076440880231b0211145c58ad10e6606345c2481180f218bc006480b8f0e26ec5da48038ca23b24321864f08ee18bc03c83ef0f0a0c2438787c50ffa2dbc39a8b9b0f8e10745c547fd880e187420282491b021fe6011815d00c11f867a282c31d990c361fd82e30f0a37e46fa8ded1baa378492484b3186630c461687350db60c346f847dd9e7615543ebc787185e30b432b8c148f8f1e145d18d2519a11f164dd89748f871e1c4dd8d168f6b00ac0ee80d68f63213c43a88070f3f04bc13a478d917a224a3a9d23304491ce632b8ba08dd3348439a8d228bab483c94845d19e3e01e4317824923ba35ca2b6c531084515763c387850d321a5c247cd39175e197466e447780f218bc1a6c6210c3a477422f430d8c5a189c3c286b10d66121c1468e2085df1d0439d804c85730a343138f350522084c750412f8e7e1ce402640c38c2e183c20083fb072e1694061812f1dda3b6473185850c92193c7748ed90f0a18843078ed509be12cc119c1891a1a06ee39a8d0a825f185c30785a50802) (ReplayFast.packedGroup 6 0xfec32482e90c1e1884273864300f218b430e86170f8a0a2c1c785a3058e1ba43f0870f0aa2208423b85868fc3015432480a300f218b41fd82e911291ba63f086e91e29161e30786170b461e1c6168c2f18562d542e886591e7511de30786170b46188405184e708ee3adc7648ebf1d9a12ec2c391c088ef183c31080a309ce0b2c78a8f37238a3c9c23b84b504362e5243bc87711422d7432b8b52915323045d386571709227e3c2884f985a1a54618484390860b041658ee8908727fc757482180f218bc20285fd04c91ce602a8f0f1d86202c3a946c58f0e1ce4362480b9dc20b0476147fb88461fde8e488008fc312e425d8f088f8b18b43cbc7850f2d1ce63c387e11a4a1ce2374c4b51e4d015632880548d8b1f8466786591705015632780548ba3161c3fd8e728b0f160c2bf8e6e88ef1e1c6378c6d0cb22d9a117c787016e34d432c8baa8377196c66b40c38c2e183c2d281030b3d02463c280b71a5e1cd465140898f0a02dc3998d1080ab030c31687850f2e030c03c862f0c5a1e14310860f0f8a19243218055071e040414583ef08ee024478a8f191e1e175445488930e6a1af404484df0196161c0cd409181861f1402a838f0f861c3c19e832100f218b414582b70c86040423b862f07de19240488ecd1e763d1472b88f90a763ccc4118f290aaa252421f8f048123030c3e28055071e1f0c387832100f218b414582b70c860404324880b01223b0c11287f50fee21d440e884f113606ec41186ed1e5506ee03c862d05160adc31386210c1e137c4f08f1f037615ec2338487045e3cd420ec4891df902461c787c30e1e040404840899736196c663405581861f14321864900f218bc31387870f0a022408283ef08ee015478a8f191d6e3c3c1b9841d0b0e47c48d1458788ee18bc03c83ef1e1e175475b862d0c4e1e1445488930e6a1af436d8f110d6206a42378e93048a2e6a20ec6431e1e192478a810508ee01e43178479058e1c3c2e886e90f0e10721b9c5d51cd63c6478a87870c42185c30785a509be3c242c288c10d7a1b1466040558f8a030c3218089020a11dc317807907de141432486270f0e1e143bd84070c1e0fec02a8ecd1e763d142ea83730e1e152c3e182bf03d20f3c42184631042123c2c391f11181227621186c710e3240c41c45878b6217642c3877510e2220446948439e8a11dc317807907de189c310860f080a10041fd84df1e521554421800d04ee008c1098d8500264a421b9c6491e8a190c79d80790c5e18b43c386170c1e1c5423c83210b4a0dcc7a086db23460a24145828d056e08943fb881d1122226c34f86c7090e12ac24043738c5a101420083fb03524a440108f0480ab030c3e280890c4e1e1c3c2805523e20414321809106e522568d1828a8123190c048488b8e62123a421c9550bc9202e3e286430c923cdc048d1a3115901563218089020a11dc317807907de11e4298870f0a96015416380910dd30324006409180f218bc3168483090e0b1c25583fb0c1e101c0f486430f0e1004143849301221ba47618423107222ac44a88430f8f175435f894711811ba620080790c5e18b4241828709260b1c25587870f0a108c41c88ab112a1ba444e86c90d8e228473b87c70e6230fa3e3c733150e059c57c46e986e617462ea880b057d024614686430c923cdc2ea8423106a22ec44580911e7a1cc435140918c5a06a41548ea7003236f202ac089020a18bc23c870f0f86152c298864308ee01e41f786490c5a189c3c286210c1e137c02a82b704ee1acc04885d113c2175435e88c10e66123a2e8c785084620e445588950dd21b22048c7851e4e227c79e87ab174a2ea434a8b4a80ab1884324860f09be0fec20380890c5e11e42a581e9020a190c23b807907de18b414380d701a6255402a8091116217943e384b3113a174475d48b19e4e227c3d58b8481130224408c8b11e31022630786170b46190c03c862f0f0e22cc1f780891d9a3ccc40885310a761c5419e8e56902319247a286431e7611dc03c862f0c3a183c40888f98baa1e1c38a87e106421afc35e8752811318bc03c861d0c1e204404446e98e7a1cc4685441d913a228443b40898c8611dc317807907de192431687870e2a0c8419e841d058e12ac8d1828b0dd20adc4578089129222a444982ef0cae23e24a3c7850d7e1ccc2478b3f128e2afa3e3c7c719aa1afc66c47c78f8e17545548b21128f059c73b47c78f0a1afc3998cdc883b0fec307840703d2188426f87c7115e247c20e82b7128e08943fb881d11361fd443a884f0f0e252446f86c70cae196c5cc441d8c42183c26f89550bca27843d7841c8f8f188430784df12a625bc4f087c70baa34943998b9c92df1e146818d050e6634024aac07901ae008c40949538f0a334c665873319a122ce30786270f0e1e1430e80fd0aa222cc38a4949a34a0892374c7850dd20bbc6508733193d251e2598f1b0a7639220ddc7850d92062417781ba923f3cc429d8e52920722ac44a48ff848a2e1247cc65b174d23c6349804e91bf39dc78f88cd8b0a11b23e2c0c300f218b431086170c1e0fec6fc8de10c920ba46fa84e705160e3c6e688cd23461f142d148db8cba343a466c0790c5e18b42428de5096616148e08c2a8dd31e143748c9a91831e1c66a8d2d0cba2e9243bc78710ed22b609788a980f2)))) (q (q (ReplayFast.packedGroup 6 0x1e1c09680550e260bec30e87110c1e0cf42a881050a6206241ba878503760ae62878704837701dc3158629058e120c28c84ab090e1474211830d1e0506263c3812d00aa06ec38983210e223c3c31482190c3a183c19e8551020a0dcc183830b05720624039828905160a3410782b70fb90dce0dd83751e1e1cbc10c8405071e0eac10d8372837704b43c380550e2214c4389832106ea18a410c861d0c1e0cf42a88105037601cc1c7828b060e0adc15c8739044a27843fa8875107a108421c812f1126196c5b741bb8c3a04b43c380550e22183c389833d0aa2041429883750c42137c397862b04320eac41086e913c206ec2598de500de0fbc2ea86bd1115062631083750c1e137c397812d0c56086430b85a503121ba44f083ab114e06ee30b860f0b4a1e1c79387ab1bea01bc1f78587118219640dd48218432108c41b883d117a21d442487f511be0afc11e82b904460c8418241d7881a075a1cac04104670e543c2874e8313062417782328ffb1bb478d412d84320dd402a87870c42187430787130e220cf42a8840f020a18cc345868d09be04b47948f191e8a3cec1e6c5550e720b2c6fc806f07de116c15f412d80aa18743c387110c1e1c4c19e8551081e18cc346862106ea137c340810504320f34039838f025a3c3c1e587c30dd2208c6f047c3816e1e14410412d8f0e01543898321067a1c44298861d0c1e154420781050c660f34039838f0ffa18841ba868d09be1e143e189e10e72200c8f8812c8f871e1c02a871306420cf438885310c3a183c2a8840f020a18cc1e68073071e1ff4346862106ea137c34082190f861ba42598f231bca1b6c411c3ef08b6224a3e1c78700aa1c44298871306421f0a3fec68d0c420dd430784df04323c5479b87c30dd237d41f791dd1e6e3c54310861d08be36043fe844504991f0e3c38423107a21d43fa8223025e08f43e18c90879b18841ba860f00aa18743c387110e260cf42a8840f0c661a3426f86810d16185c2d28823079a3c3c7358f090796161468380910f5e0a0461e43cd8c2e183c2d2862109be18743c380550e2608643c284050e06154c17d845b04c60f3473b8f1f13c2161411943cd879a229e2ea86bd11250f3630b860f0b4a1ce492583cd0d7e1ccc683482380aa18743c387110c1e1c4c19e8551081e18cc34686170d161694310837509be1a040828531064208643c28f151e6e3c9c79e87ab239a024411986e91bea01bc1f7822f104622f4424846b0d261cfc6534823906e1fbc210865b044508ce3c282329043324439a8d10825b0bbc096480b80aa18ca1bac0550d0e1b4416b86210d9e183c2708375101601dc20383fb020616641c78309067a13d2408c7851021202e1ba80550f0e1874307838f020246fc18447e7887e10623eece93048a089491d82068f4b18dc319473980aa1e1c38987110cef0c84298875286eb015434386cf0da20b5c15b84ab11c21e1c389871106420cf429883751baa3adc71c8e5f084607048b543758ea637847358e4503820dd411245f790ea1e9223bc0550f0e188430e840504c2117433b430d887e20d48fd84188573101410682628437154c1314127a3b23ba2070c2090e050156328805480f33b54770843f1da1015602a8627080a190c907826280ab194432787e7024e11dc02a80a300f218bc31686210c1e0ae427380e11162183c31080550146139c1fd82e110861ba461987851862190c10d8ec281c3015415c81271086028c1fd82e101c10ae623b81050fce049c1fd805501460b8432085d30bee3b0c770880b095622bc18688230a621ce43d082b8861b3b8423b81050fc21f7418647e78c9e0fec093805501460b84324884310ee19541d541278ca2049a1e5cf150db63c42093c05501460fec093864905d10afe3f382bf0cba196466142bf8f0e343c32d8cc4824f193c093421b80aa1ba423b862d07961e1c7878f371e763c7c399846d109222f441b87ef0846487c29891e8824f18b410d807905160e3c32480e18c86183c31080550146139c20380e108ee1e1c1d588771e6e229c73b875b0382049c725421b80aa188430e821b0c92190c22d88208437190c03c862d0516189c3c387852396101c02a80a300f218b4145838f01c211dc16587870c9239fc79b87150a96394c0e083ab057e086c56d8ad90cae2b42458c599090906a6310861703520a8c25448af88ee18b4456c7850b2e1d3223bc64f08ed22ae3c38b55185e196461648a98b3a010223bc65108ed229e78784bb1e6d21de3c388769043028c1fd82e90c1e188427387871d923b0c45585e50baa1f9c35f88da8fcf1e1c3f348118b3a1d323e2c787114e2dba3e1cb710cb2324a2c3c787115111de02a861d0c1e192432184770b0e14c438785510f8620841b487c511561f841c9881091573adc25d8ec89023204402a84bb1e6222563768f448f8b015442180a307f60ba4307862109ce1e1c6168c2f16aa196415c8ee08b0f015432484771086028c1fd82e90c1e188427386430c5a1e1c3c284070e2a0c8419e81ed0b0e1f148d1874f1156225440848ab8f0e1e146168c33185e30c460487351e323cec32b8948912b12ec48f47e188020fec02083968f8b22bc75b458781461e1c2038621185230d461d8c3715e21af40538f3712a21fe432b80f700ae305a23bc0550146) (q (ReplayFast.packedGroup 6 0xc141b4832123712836259846894171d843558b1c94130d6c05d8f9a940f14c428e8516940b190431948f9851a23e245dc8bb04e502ee20780ba86b7103c1ad49ff8c9610ca4fdcdb51b6610224fcce731ce210224fbc6fd0ea927d630c862303f607fc251809a93db191c4f649f1900209ca4f6c255046d279607e90d093bb18e412e84550ce5276e21c8531086926464c8885093af1c7438049d5802a3dba4e9c8091135273621f89c9803e418a4e1c9c3002a2716008905a93873dcc00f8f569383041418349bf81360eec15849bd8eb21d324ddc57b0a62146a4dbc36304c526d600e906c9357452c160901c9353490c21149a1836a06424cfc6db0cc526660c981fb036e18924cac5f7100d2646404827093170b141384983a36a09c24bac2c1044925be8db827092ab48ac13849538042004c7c0495186d20c0a4a3c2c104e1247e3ac869a91f308f410948e1896a480423448df8eb21a8a46dc1dd07cd0e361bf830687070e0c1c6431d863a09444c6438d871a102246cc6ab0ec1233e7b480152169230e29884ab02d9225e1b48896917b0b7411b48bb851a085a459c293091a1a8a458c393115f040418346a1896a1a8421048a581fa0c2244bc30b060d221e25a842289eb040c27a4885879226423d4c2690f51220604489e483e707cc93a430d8d760c3205cc55f01710a5e0f98296835706ac90c415980aa056243ac055235101e60448078908b01d445845498abe1522214c5b5085110f63bf843c905702244f647218f021c820d8c1f3036106be0f981ae8eeb1df43ba47778efa1dda3b8c77d0ee11dce3be87728e3f1e0438f475f8efe1d7a076c1f701d903a60fb80e88dd71e0c375415383ea054a0a7c1f5029d05460fa81508ec31dfc3b047658efe1d923aec77f0eb91d8e3bf87628dcf1e0c37347df90561f7a40ec88110891f4e40e87d28f7b20743de47d190ea1f423ddc8750f75215e452885690df230c437481b9186206a436c8cf10d91f3e44b87ce910722f4443487d91762212303c8830c0d21ee43e860690f321ec303482790f2181a1f9c82707e5209641283f2914f015436741d583e207520ecc1f103b103ae0fb80ea872b1a2c1ca4479881e11e217bc1fd05ed0f0e20683c281cf07dc073483380aa20ca449c0551425222e02a89c484230d74108483d8f5e492a07cc1ff01f103de0ff80f681eb07fc07a4481881a12020f6c1f903d907a60fc81e88a2f103c28b4435881610d2219c40b0865146620785188a37103c28d4485881a12120b0c1fd02c105760fe815c88ff103423f4483881a120a0f3c1f903cd07ae0fc81ea8edf1e143b7437380d20dca123c055048d0b1e03b82c6906f022476a48298c9a2382411c7590ea920861f98607256e20a240fc3f306ee1e4c40f47ef87e620ac41447dd89b61b623e3c1dd019d1f0e32584db005e05b23dcc06501de02723dac0fb03ba141a3d5c06d0f6913a616582c5228d138e274860d09c5022604485530f2f3bc40108e92825b1a342ab408985361e1c02a8713064202241798531025a18a43378671087208f412685530eb73acc0108e86886f235c02a87870ce2266421b437583822bba096c1bb081e04b21a0c3410c1e01543c3861d13690d362068556825b022402a87a481130224096829b1d6d022609683750c42183c1a6868b0d021a3426f86170c1e0a6c7648ec31d9a3b1475d86db09661f0c044838f0b4a341a1a6c79706991b5e03782cf005a035a101c06f04050d360dd878700aa1c442a5812d06ea101c310860f07f60a6c0828ec91d9a38e41a684e705d237540f684bb0eb6070472f849380e610ee1c7828a869b06ec02a812d06ea3b24761840f0c6601bc1f7834d0baa1cc4247863b0dad0f3602a843a87971a2c3cb43ab8f0e02dc68b865719910dce34082a905110c3637484b31bc90ae68ff846c83130b3c016823a825b1e14096862903120ae446c8f1885730624096862906ea01543c3840508020fec3898711064214c41ca8f451e760dcc45e87eb03760414186807705720c1c144830b041e0a349488245040d0ae61868077025a18a43c380550e221c4c0dd862b0f0a0bec1d5873909560ae424243ab861a01dc0c4812d0c520e543c380550e221c4c190853106ea3d140dd854b1cae08640828f3b0c56188430e87af0596108c6fc883b107a0fbc44b88750f721fd40918223029209246c2802308b60182186c219025a0624314839506ea3d140dd81051e7618ac310861d0c1e137c1e68f2883771e1c02a87110e26187430791bc83131e1c096805503761c4c388818900ee18ac314821906ea1874307840507f60cf42a88105061a098c1f7820b05d20a1a186cf0f0c42187431d83cb08b6222c05b41bb831201dc096862b0c5208641ba80550f0e187430783fb0e261c44190833d0a62154408281bb05160adc17482250fea21d441e842123ba204a0ddc61d025a1e1c02a87110c1e1c4c19e855103121e1417d81bb05720c321b9c8370fde108c3d78224861b01dc3158629058e120c25587391dfa0adc14381a900423a820ddc78700aa1c4c17d838f0c3a1c44307833d0aa21e140dd83ab05720fec3c3812d00aa1c4c19e860f080e07a430e87110aa204140c480770c5618a410c83750c42100416384830956139c39c83ef056e1f1c24982868377) (ReplayFast.packedGroup 6 0x6ea51ece3d0672473a4c8c40f1479149e3a7874d07261682117c99108d10246048822e8887014402a83fb05c60b8433d84db0d9d08be22182ef045d09de13b852681231e1c3c2809105de1ccc6568cb10cb22de2048c78501222b6c32c8ba90e6a2dca56dc7870f0a34cc39a8ca48dab10041fd86d495b31a043194ad380aa0fec17182e109aa1b3a565c49d055d2b160e080b09587015426786ce95830fec017803505d1014631d8050957f0a6c3c74ab385363afa045c24504450146045867f00a2102c4054aaf85960882045c051081601540458aa98d022882550c18b0b4122ae25c88aa950f19f4510408b811619f4028840b147b0154510c63b0c6527ce2128710826b04d40f4408b8116219e782855306670084755408b8116288419980508b134844235433383160cca045c72f00a228843c286210c2e183c0458589005e00d42728a4f147a1cbc3c286170c1e30c40c587330b3e30aa2c4c58910ce27cc14d8a4e93e70144045860f0e5e1e1430b89f3147b1af4622873312ae30f24f9c0510c422884307858910ce1394397840b1479255e0c5859e8b13022c397878508020fec1cb858912ae0bbc3998cad0d7e30424abc78501221afc5438c0a90cf0144205834382020d0a37cc40b0c4203d407b806701bb00a4006408b8e5e0fec200808b072e014451080550f0e188430e860f080a03740178033005200d427281ed1d2e03dc527871118662bec4f989570856029c2f280451aa10376080805101ba102c0f2408b80aa1e1c38986f914421cbc02886170c1e062c19d859f10ce022a37cc05103161be2543c6bf150d287e90388068ef3287c3c387789523287c3c386210c1e13945278c2e8ffb1ff47944a8985de09ca543c735187d2a16604880f901e304a0bdc05514321e1c202826302f611543374a4f880a10041fd92490f2e1e3a407c6bd18190eae01089c2839f00d41304051945a0eac02881ce85e7108429882f280a301445108a2d075618d478a8a4f1d9229ec6fa878700aa19bc310860f09be47bc4074a7b81121ba453d4051875628b402881ce946f12e42598de0861b0224202840107f60c3451b8dd90f1e29ee4218874946f1e5c40c88751d991e5e16282c31ba90c3641b882b10323c620e7c78700aa18d4338866f0112188430e845d04ba073a028c78700aa0eac31a86710cde28b43108a210c1e137c044880f04ba47bc0289249061a1e5a028c3ab0c6a01543c3866f149e203c3108a210c1e28b426f91ef00a20224202840107f63adc3c784b31baa0b1440c8a371d99293e1d58635086d293611687128f533bb43d48df880a30eac3108a210c1e28b426f808908023b645268e9900a20abc52782c51bca47bc0098d72949f10040448a2d0756293402882af1e1218d43108a210c1e137c18684371d751ace3fb8270861b1e1c02a8671080a086443a826123de0c32028ca2d0756293474c80891db23c243c380550c6a19c433786211442183c26f87850c3a1acc318867d1e5229041478db1086e117475d91ef00a20b0c1868a3c949b1e1c02a8635149319c451fc66f0c42187412e845c8f8b3cdc7748055046e3b2451380410fc22e1c3d187c4946b094c51a4a3d8f0a30c4619840107f61cd43998c0918560e5c061818f001928de3c2867d0d621acc243828d150a09c250fc7af0f0e310c35e8c4a87571884510860f145a137c30e845b149217941d587d6910319f493347d79e3e3c2421f8ef4875729243c283ab090e28f425987d71dfa28dc79d867d143d1f5e30e862108b628843078a2d09be29242f28813011228cc3eb8881149a29ea51ec61d0c42116c510860f145a137c52485e510263c3c7788a4f0fae122c25c8a3d23de37821d5c61d0c42116c510860f145a137c52485e500f2204c3c283ab14e219f451f91ef14f62a1413a83690e9d2a163c28807242211ac2bd874c94f71874310845b1442183c51684df1492179403c8617058a293c50a843f1bd928fe52486211442183c51684df0f0a185c2528a3f0c7a1ac2538cf191e0a10fc79d43ab8c3a188422d8a210c1e28b426f8a490bca01e44098617075628dc5278819097237848f784a5009e294635e8c22949f1874310845b1442183c51684df14923c3c51985e500f2204c04482c511023784526c253149928de30e862108b628843078a2d09be29242f2807910260224259843f10320a5451b82c504a637b4526d1ef039d0eae30e862108b63bc477e84b30fae0eac398883c949328848fc4a478e6e1cf40264a4380aa290a0e7c7850c42185c20081ce94870914125823d1d9228d46c04a3f88020224157861d0c42116c2f28079147a28fc1478a41947609fc5e24a3f880a10041fd8ea11d1e10fc7494a3d880a10041fd8db71b5a10fc6d44a3b8f5e2fb435f8bf0947319fc035849d090128de02a8813110228d60138236946721dc3d782be8bcb17943d78c190d7a3072516c63b081a19fc4054a2b800600b41f74a298c7a18ca4f4c877049227a2513cd811e6e09247644a259d0e3a847538e8b058621da511ca231af609146b14a238486092c7614a2180aa19ec3684a1f8c761ac2072c40504ce098c01380ef0136003407280cc943b19ec367417582ea07a250dc0710019286601a823a942b376c6ee86249427166c08185188ce710e43394a0f860e))) (q (ReplayFast.packedGroup 6 0x18ac03b82c70a2a0032521c629114e20b24f4c0770515200e4018a84934b31f435e8c8492db18dc40949358a960f323e2c629114e188430e8639041a116c03088130bca1f1247bc2b10131231e02886210c2e100415984a7049e227c4638dbd058a368a463c48d0526180477447798802014415984b91dd2065c49e80a917751dc60c58f308dc712d437746a18db612cc661408780a2269403c865500a21e14310861d0c2e021c251845b0d421a5c34c8cdc8d431e1465c86951979021e32a86210c3a116c04345d580a2015420082b714760ac41598a3523de1e5a043c0790f0e1e142ea808719c21b8c66e40878f0e01e404386a10dc61a4c3708cba8d430144310861709463bc42448cb88bab01e404487870f0a1c0c2ea80870c42183c35086e319ba1cc43b886bb0966137c661477191ee015431986e11972228424486831e051b8e03c80890f0e1e143818051080219643718bdb0a462e2a371c7870f0a1c0c044805108021a4c3708bd30a462df2370c0510c42185c25146a180a21e1c3c2840119b62f6467086e10db61b8c15987310d2601ec65d8097012a2a9c4b685bf075a1d8445f88c7254a1e643b880e90bbe1a822eac051080217542918bdc810f01e432a80868823014402a92c2810f3c24043829b1d75021e02a8787048e1c442a983210a62485c12640798822021c044807900aa1e14310860f07f624d420786330d06137c14d8b3105c61d443bc839300823b2249ac0870375149e3c286170c1e149a208cb4b010f1044043886692030c8412348a180a223f47a040878cae021a10dc2a30425021e205805524fa086c04380791dd219540288787080a10041fd829b0aa60b8c1588ea704c60a445218b4e843710e403c80870816197414d86210c1e240427286db0caa1e1c20283fb05c6310c49a88a104362eb249ac0510f0e101420083fb0f1e154c1588e8705222fe2450c23d056e00bc30e840513d20184445815c8caf015420587f2857f195442c82be87df210c6fa40878536102c03c843900aa49f40288ec50082102c32a878707f6161c1718f3d0ade021c4509209152201b408083ee8b0f01543418b610d9d021e028878707f60b8c2b78c4280f3154c2c3840b0822021c03c86568cbb015493e465780a2015493e8f4080f3021c134829b0caa1014131865d0cae01443108617094601e45c7455d87aa1dd2043c29b0caa101413185870cba195c21c80550c4215742198b51057e00bc01483bf01ee174c5ad80871269157620886570536195420282630cba100402882b1169a2d7c2c384390c42185c1fd8b6105c62d6c2b7855d09462e3a5b0c05507f6136c34182e10da12d7e028840508020fec7a0929105223bb25aec8d9104d178e2f18b5d1d160a4c6cd4b5d85220a646d14b598c42183c41482cf09c92d5e310860f0d96031427245878b0e15ec02a87870f0a2d2c3a891cb0e252d2e32a841114e1161e2c38655082229c402a87870e26161c3c281bb05362cc48e58750966310442cd8041166210fc75b48dda54a1dd22c3c6570cba104421c80550f0e1e1420586330b0e3ca493e86830e263b6446e87028b0f102c02a86550cba18cc21c86170c1e10145a5818b0b0e1e1c02a87130642102c202840107f649f43418ee916a212ac14d846d0f1e476c4244b518caa015442c8433077e28ca5a5c0550f0e062c389840b0cba195c21c86550f0a185c30784050e0618cc46e86830b0f167c2a98a2d0b0d237614d82690caa0144202840107f60b8c2a982fb0562098c5b78b4d04d62d6a42cc055080a216203cc41111fa195403c840b11b923f679484891e09237602a88dd091249f476848dd80aa49f476c4859886600a446e4411882202dc3988858811b0234737485988221cbc3c286170c1e21642cf8b4a90b3104432a8439091e1e1447e872f00a201540c580890c661a3c42c812f195921663c380550e26062c0448051080a10041fd83970daa0a6c17d826304ca085c15980bb23c221644494b4b948e34ba584c731016d104621c8655080a104439885d50aa628b614d826293230144376818b1e5d240602a8a2d0ef11046208865700a21e1c3c286210c2e2c2448089910d2e2d424c8c657082201445ab818b1e2210fc77f49018f0e1e14480865517fe26445ab872f00a20154200818b011218cc1598b4b0d1d2d5e39780510f0e1e1430b860f1e5e167c2bf8d32969701443c3878508022d2c07082b093231e1c3c280510c42185c36d899116a3128c67d4991891226447814a899512052a5a5c405054620a4131414b84e2052c23649918f0a1e1c5ff890100a2015420086330e061a1c291c2090561104632b872f0872195402880550f0e1e1431086170fae3bd4251840b088e35cc01484350a4633ec2088d1d1322291c699452380a23c8c39787870f0a1a543498be5009e1ccc29180c3132221543824b319d6601047824b218f0a2c82595c24504412c863a6874f0af60da491b4b0988721e1c3c2848f0cb6195c5d94aed88162882516cac10865110e5768212853f1bb479d4277886e3bc443a8eb283730aa42524051888601441b98a2d0372188430b84a5053d0146221827700a108ce044818b0c2e183c2cf82330b412bb61138712888701441fd84430cf62b6e14d82e29323185c307850f0b3d110e4c8829b0886) (q (ReplayFast.packedGroup 6 0x15bc6f8802d046d0d0601a823885d70144048862903163cbc37685271e81073e31480910316149a0d4c7870f0a33dc5c8865919f5024e2028029039d0246048862900aa024c56186d101120d02049c2eb01262254314878503521d3227ac53107990d0656980550f0e0d020e8c05103a23cd2175c0910c7e48ba049c09305d6145427a8695161113d63c38055012213d438987110e0a145414680930c5218dc31f869d1d3a1b6c148869b1dba121c03b82870902466c8cc848e8a2b0bac04980910a2a02dc36d86ed0d3b18dc79545158122024c17584f50e0a1cc434e86370a291c163c380550e260c84048888d23662acc31b863f1e56022c74e45158db63caa27ac6ed05d511de05b869300990bae3c2862905d61d3431f8332887714bc17e870485d7024430b860f0352168c03a80910f0e015438983210d7618a41fd8101053606ec76682eb1bf20ba490f82cb08761fc477691c704e2154c5af42eb8c5648320d4c78700aa1c4c19087110a6215ec04886290f0a187430783fb0e9e22a40d4836905d615440f483cb05362b4c72f8e3908e637542688071005e035a239c1c102e64a8409242eb80aa1e1c116c33d0e2506a63148810812701440488f2f0c521e143768f410e9a22a414d8ec48123062c028809301221aec11686210c1e139c0388eff0c5601440828015001a008c6be409780460d6a049c09101261b6c31f86370fb1024e04b81bf10aa08b431488ad08020fec0498397035211bc175812f045a18a44568855012211dc0c584ab00aa1e1c78c8711053614c476683a385862272175c0510f0a10046568c890d3225b45e641a9837e024c08285190c5222b41fd885508020e5c37f89c08127215404886bb045a18a402886210c3a185c20280750b32040c1d181930352134414d84a915a6024c06680230c6e18fc22e8261102628945118b86812f08b449a860f07f613d42398097150a21540488629115a1e1459f82eb0b322cdc399829b1dda3b34161851485d71e1459f840107f60e5c74187351625025e27a80910d76025c31b82ea812f11cc04886bf1412215431480510f0a188430b80750b32040c1d18193053612a4569809715f21a5456e4a09845a24d430783fb150911ce27a885501221aec11689350c1e0fec05b804d0d26013c237847314122a160f681e9018e0d6a504c0b7009a1a4c027869500a2100457382b10566025c31c82eb0206064a27ac855126a18a445680510c1e10041fd816303d20e5c27a80b7009a1a545738a09138113d631488ad07f621542008163072e24d430781e90122014427a8b1308ee270428a826b15ca282610782b08a2b2a1457a44f587f610040b183970c1e07a43c286db08fa13d431b8ee089eb0dc43988b1686670ccc782447d8c6e3cea203c5f7016106a631481a90745056636d8b08812308b43148091080e18a402a81590da220b20acc62915090246116809108fa18a428280550f0e13d40ac8ad30a2a08c611887128a2b18ac02a8787001a145438847a3804e00320acc0a30c52015431086d10ee2056227ac6290a0a02245618770880f022456184d11be902463148091074608b449a88ad00a210041fd848300e201ac03b82b3072e101c2678a851125101e30783fb03d2394c73f8df503821e8a1d1c0750b32120a048c22d00a2188430b846f08e60244081851b0a6212a403d81a90146134426a83a3018e28221d1c78700aa1c4c1908f150c56064c0cd83a30536008c31b8a271d92204c12641a98c4208b423781030a3611cc49a862b0c5201543c384070c1e0fec0f684f503260e8c217808902b21c4c1188ad2812308b431486210352022404880a302b22a1614d8ad294e307044cac275132a02c2048c22d035211bc416878700aa1c4c31488ad07f610040448397045a135431b80890c4205646fc8ded15a6089c04841a9926a183c1fd81e9045a11cc2378629115a18ac2008ac309a2394c73f8df5038206a43d18397050e0414560800c8f473d143c287c51dd21e8c5888b1714871ccc58c41a98c522b0c0288401035225b631f82b0835306a4916422d8c5222b4315840107f62114116839710ab062c04441a98c5206a23e2c077051108b631488a7115a01544b6822d08ee02244f48ac1150a05b223bc12f1dd908b64b689c123ea062c31488ad0c5621141348105114e1e8c49a83fb0f8a290c42a822d1026179411882e2845b1e1c31c8477045a19e242aca430c52229c3d1826900a210041fd8023004e0b9c3cb85e514e20ac442a8a4094e318e41068a7110ee0dc473b485584d2014442a4a438c52229c3d1826900a2188430e840107f6116c22e863900460ac41738a4110ab2d7c1b88e7b0522396a3e2c6210c3a1f1431b845a8f8b18ac02887c510aa269431488a700a2188430b83fb0952120403882e701ea290402f820d0bc51f161fd8629114e0144310861d0c2e10142008e97148612a4159848100e20b9c52087c50bc5290e31589a580d600324b6c9350c1e0fec314862b108a07a4453805100aa188430e86171486200c548826905c60b9c0168071019e121424084a901de003428a816d08ba25b44d24a919486200c49a860f07f618a4315884503d2229c02886210c3a185c0c58089106e0b8c1738ed1005a01c40678481095203bc22e8d67088226964d28c80950b) (ReplayFast.packedGroup 6 0x1e1c048842f0e210246046862b01ca01a4006805501121e1c3c2861d0c2e1c4c0c5843a811b027c3148055009a1b3c25586d1056e2c8431f808d045e11a43d88b5e811b027c3148055009a1b3c25586d1056e2c8404888a1013e06a4072862900aa013436882b70d9e12ac04880b3018602ec04640c38c52015402686cf09561b4415b809f016606a407280511cf602ee31585e0816716141b89236813f18fc028840105621884048861700a203940ac84a300ce06140d4862b001a02ec04f8edd1dda1b54061857f016506a63148055009a1b4436780910c42183c1df80c909c105660c280510122188430b860f08020fec0ac8e631dda16941cb8585094602ce3c2804f19e61cd4059418580a23b942448ed0813f18a43c2874d0e9e05640338185013d03963148055009a1b3c25586d1056e039459087850e9e0e4c0acc7850c521d3c1b4874d0af6015402686d1056e1b3c25580910c2e183c202840107f601042d081591cc61e3c4f181eb1bb2485451e41598f0a18a43a68091046504de3c2866681cb02dc04880510c42185c253804f080218fc15a878501ca11f431b8f351d4236dc14c873117cd039602884010c7e0ad404886210c2e129c0268787080a0fec32a8159026e3d049488dc101ca0a644148be317ca098c1f641598caa014420082b50f0a10140d48be704c620a42f14137812201443108617094e1cc402740e58c52015402686d1056e1b3c25580511e823bb46e08293045d02de202840107f602dc2468da9091202da026c63f009902de028830e809b02dc202804d0cd628b205fc339027902de026809100a2188430b80b70416128c31b80e4816f02dc0448091009a18a402a86210c1e18fc09b8093017e10ca09bc4050c6e098a05bc63f012202dc76c80511e463c9c31086171d320a440ba84a300a2024405b8f231e4e013420286371e3e099c36d87b902b204dc6d841758c42183c1fd84e505ce290209bc05101223c8c2488ef4816f18dc028863f133618fc91681370db602da09bc63f0fb102de02684050c7e098c31080910c2e014425180e5026e099c307840107f602dc0ac8489091a3a3c7688da905221ee427282e70baa09fa072c04d01220144310860f08020ac4072808909ca2162072c05108020ad442582b1080a098c31582cf01c90566026840504c6099c04880510c42183c1fd813717c6178c3dc84e505ce18043d78c22826f013404886290c42183c0448859017f13945ac806f050d013617581cf009a20b436d8699091218dc77e404d82ea04dc0ac80550f0e1e1402680bf13e633aa05fc0910dc101360ba804d105a073c35f813702b202443c387850c42183c33c83331a2a2ecc6248ce109ca2b0405f805f13722612199c175012201443c286210c2e0ccc2518cbc866720b417581cf0db605d402686bf0dba04dc0ac841b01221584199881d116e024402887850c42185c2518b9106a21c82199c0510f0a188430b860f0896128c6758c251722139405f804712e5073e0ba813702b2106c175809100a201543c387850c42185c69c8d11175e0d4438884250cf2337424785611e3e1c8445a8495039e128c67b41cf89e212242244175905a0bac0ba86db0c6e04dc34c86950d261884048861700a2128c02786bf045e3b84314878504661d343988f3a82eb05640e78699026e0564175863f016e18dc31080910c2e0144251860f0316167c0ba8efd1e7612243998cee82eb185c048860f0316167c02a87870e2202dc0ba8733066505d60ba8d068d330564048818b039e1ff228ac6ed1e5105d621288c0826f20b404880510f0a188430b84a3026e013c28a86bd19ed04de31b86210122185c02884a3105a1a5c25c84ab02b20bac31f862b00aa1874307840508020fec244848d142a3bf46d4802f0aaa01940b68461001a03bc04e80cf136204dc0ba4515905a0bac31080910c2e014425185150c7e18dc34b84b90f5e101420083fb171e308c3ec86991d1e101420083fb003e381234cc6210122185c02884a30c3a183c20082450042285475982cf05623b441488be28d2f18fc0488e9900423bd232cc87f116e1c7a2aac05508662b0451945158d7a23c2137c18b1e350566175863f00a2024441686290f0a188430e840101120ac40ac874d0e9e15ec1b485550f5e196434b829104de201c9088515096611ac2448ef08d2f022476c84b3106d196674c84b31d25155631f840100a2022415880910c42183c26f82eb0f0a185c2aa8bef1a221a5c2518cea8aab18fc200805101120ac404886210c1e137c175882d0c2e1a6431f840100a2022415880910c42183c26f82eb105a185c5f686930cb1056631f840100a2022415880910c42183c26f82eb105a0fec0ac8e991db20a4456d8a408a2b18dc22d89e10fae1b6c5eb41598c7e1004028808905620bac41687850a2a12cc2aa88371d260a440ac804d0d7a2fea0acc09105d620b431b815913c1145631f840100a2022415880910c42183c26f82eb105a185c28a8a3b107a1a6634c86598946180228ac63f0802014404482b10122188430784df05d61e1428a8b5f1dda2fbc5f68693045d1456044840508020fec523812f246e20dc39c8abe85d70144048882d0c52188430783fb1e460bac04484df04f23b9428a8b211e822b6c40c451580a23b9402a82b7058a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104036804b02be00341ad86310a4d057e03c81010081052e02680550f0e292203cc14b009a10dc02680550f0e01e40a5c04d010e0a6c761413b80a23cd420e80ba81c33cdc0288f351dc20fec6f682e7058a08ca061c683114d024e15b822e80f319c451f875a809702ec026805100aa1e1c202840107f60004049813b00f2022404388371dca1e3c770802d0ce2235c279804b1bb208a415884b51126030c46340798276024c02680550f0e101420083fb006a1e3c1e6842f085619bc76180790296038209dc04d00aa1e1c09d866f02be013402a8787027619bc21c8671047a024c0e788368277024c026813b0112021c770413b8276057e21583cc82971a1c453413b8126062c09d8ee11e560e5414f413b84320f34217802f000a013402a83fb00f218cc07085d30d0e0b82070c2bf080a00a4132802f0c1e0fec01981ed1582155443b8a271bea02ac568409384d204ec07083bf005e024c0cb85d3085e0f32049c0e1005204ec0af80e1005209a41df813b080a024c132814b09ea08720a5cd7b00223892049c093051a09c440091b3009a01543c3818481c304ec049804d010e052c15b80e0830b19c411e822081c30a341388801236601543c380e11d860236046822481c309a420080510562013402a87870f0a03820a5c04d010e04ec134840100a2024c158828d00aa1e1c3c28231030a1b44341814b1072093c78780e181c219c2137c439083d093e02a8787048f4884211414b81260a3405d91c7043e09cc0a5846905de22820c2c23101760134043818500aa1e1c3c286210c1e137c1198295105619c4337823d0872073c20f8839238e087c139846d06d215ec17787511d9908ce3c28159186108c60268087017601543c384ab0ba62784338866f047a10e41188eb71056496a118c4b3046106160288f351e22061425585d304f1061602680550f0e19bc21c80511d8a09a443a841f0ade20e43688683238e087c5448f4082b308bc3498c2c827709a4200805101260ac414680bb009a00d4013802d11ae021c7878ded1e6a12d409d82b7083a08ba09dc04d010e188430e845f0c1e13844498f3710261792049c04d00a2188430781590466024c01a808709c204ec10988d7045237b479a88930dd23cdc162889e827701340498035010e056402a878703a22934338409389ea04ec1198159009a01543c38093010e06144e881d0812709a41fd82e1006600a40498185043a065c2e9842f101a1b1210ec87708561fe20cbc2690f2e0fba09dc26904660fec1708159000202ec026805100aa1e1c3108617080a084c09d802901ee099433784f30856128c2e9809d016e065c10e82c3184104ee026821304d208cc1fd82e1017601440438893027609746f68f351e1e0a548f388e0827701543c38711046600dc09d8246846705640028001009a01543c3802d005e008c0438185042608f451584f50cde10e438983210465061602680550f0e10140e882610ce105660ac8023005e013402a8787000a00040c28213145619bc21c802d047a1c4c38883210a6208ce0af824d1ade004470c415f880a10041fd815e84633b240e7c4f5120209320d4cbc50f0a2f0c02880550da2174c34184ab045e20548f38f4082b301340c2821304d2000405d80510c42185c2028159006a0efc01480f704ca13cc25185d3148202746fa88430e462eea0c2c269009a01543c38185035205646e88035077e00a40498e871abe19c41608ea104922d120d4c04d00aa1e1c202802d005e008c04382610ce23a820c2c04d00aa1e1c310861d080a0614016802f00460984338845f1446204c5a3418584d2013402a87870c42183c1fd8159006a00cc1df8029012607b407b867114462b1c4978b45014a004c6a8415984d201543c383fb02b2224c11882e082b3188430784e1009a021c00080bb00a20fec0ba82e71bea3cdc374804b049e030e370809c81770a6c05d40c1809a195a05dc15904de03041fd80bb05c60564205804d00aa1bb406140bb82b202ec06082d70b0e06120acc0c1056e3aec02680550f0e073a060cebb009a01543c380c102b2022478480871db23c7c16186710cde3c9c11e84390ba612ac20f883f246a023411141599d7602ec1e880c11e4e0b0c76c83950309030605d81591db206a4044806f081600bc06041599d76013402a878702b2073e78480871e3e19c4337823d087208843fa924305e505660ac826901763aec026840b005e10441a1804083530564793804d00aa1e1c310860f09be06a478f89f30cdd06a60288f23009a01543c380790db627cc60c415981763aec02685d309b612ac784808710ea3c7a05dcebb1bca02ec76c82c107f60b840288f23009a015420081590aa63a641588633052223b20acc159017601441fd82e10d1e224c0c2c51504dd05666f280bb1db23aec16080511e461e140208393068a1d3c19086831e4e487c3f891c704e20a442a98e98818749f479440bb8112062c06180ba81cb329c0b28aba8187222c04440bb8c2e0f2c307859f1e5202242058de500a23c8c02680550f0a0fec0f68e4901760e3c73785d103822cdc59d869504fa2b8a05dc6170796183c2cf8f290f0a027c73785d103822cf459d87351621027e03985aa809b013434b4091872e1b540f2408d86421c4a026c62900aa013404680890d9e) (ReplayFast.packedGroup 6 0x1041cc4093808214d2048c0410c4901460208408809b04ac17b404180820144344840d009a202a046c0c3036102261618c12810f121c255848080f3039459d405582ce2a7a028c8670f0e01543898711025e1bb45238041081a013414d863316ea01442a9807880a30104026840d00aa18cc346868505362dd43c38713025e01443c289911d8a3cf42b78f110e061ce417d880e80f30104026840d00aa18cc346840100a20ac43c3878500f2021c04491cb10050226020868d0d0a049a043c041009a103402a86330d0a1e1c3c28a411e621c04381850f05f62f2a03cc04108e211ec04440598cc623e434f404b84a608e2020c08700f201040258e56809f12ac04940418082012e44580588083012c37080408097021c04680bb09123902020c087009604ec0bd817d1ca638f405d86210c1e0fec02080651b92139417384b9058a307a020c08d009e012c09d817b0082021c71e808d00b202ec02886210c2e183c20083fb00ce01b42538d93056607b437c8dc9091a065a025c10100aa1e1c3c286170c1e0244003804a81eb1af435f822e810f021c09d804d0f0e1e144d640c195562c940b28c86812316843a883010e25012e02c840b00964912043c059000e02440ac814b010e03d4020806d0df205ec02680c10cae100402882b3011a188430783fb09ca0b9c0bf8d891bea05d41498dd882ff01443108617094e023405d8779118d030620080510566188430b84a7011a016405d860f07f612346c480c109ca0b9c46381bb0e45010630b80590f0a183c0208aa10ea101060bd817d00820164205804d00aa0fec319874b15b6100402882b3011a188430b84a701120da402c80bb02fe16040c58ab282ff01443108617094e023405d8e631cfe074c6cb829302fe38820bdc0590816013432e40f580a2188430b84a7011a01e405d87850c1e03d474185a50f1605ec0378df90382296c5928b27165205a434a8b0b04f62b820bdc0791b82014405d878b0c2e183c2d28e830c42129c046840107f60acc776839701120a4c0e7816b1791021e0a5815900f2013402a87870c2e183c1fd806700ca01a40bd817d010e3a0c2d28df9038206040c185d305c206a40e7844316bd060e03c817d1dda185c30785a51d062d5c0c181a980a2154c4254183811a060c0d481cf94a62b8c0b48ade83531e141358b130d2a2c5a0c1c08d01761e140d48af90d2a2bd20c0c0bb011a01e402a86d1114e0adc25580b123ae212447e846882fb030402c417b80d20194033805902fa06040bd8770830305f4020805900960154310860f09ca05b429880bb0f0e1e1430b85050b421d44389836906420a6c72f8dd50b0211ca0bec6210c1e139403c87a9017505ee02c804b00aa1884032860f09ca05b41fd806905ce019c02687870f0a0104380870302fa06043a8855305f605ea0c0c6170c1e143c2d0417d87f60b9c310860f09ca012c05d804d00aa1e1c33882371d86375452788aa8297185c200814b02fa06040c183c083771ebc8f3817e83031e1430b84010ea206041e0417f8f5e29420bec14b00b2102c025878502fe1d440068617080205f41e0417f80b2102c0258617080205fc006414b8c2e10041e08159029603d60468079017601443108617080201cc033806d1dda0acc25380f50f1637046fc819785262b8449e8185814e0294117415f81de01720acc1150c1e0fec0f481ed00da052e02c840b00961b9209dc0590816012c00641378362039c061c7990fb50246310861700a20234251804e811b154c028899a809f11dc02740898f0a02245f08bf50d262fca044c28d0f0a46ec09b4079948e01e2043c0590816012c20083fb012101e639780590c2e183c4ab80510f0a188430b84a300f2013c3988cf280f302ec02c8079132212243768ef880f3062c02cc04d00aa1e1c044808700f2086402c8ee11e1e023415b82950ba612ac06188492392091a061c08d056e01e410c804d010e022402c8ee1052a174c25580bb027611a2046c079011a0134043805901123b84061879f1e75023602a8787100246cc04640b786e209d202cc0b702960162070c585057102de06180790432022405d804d0c42183c1fd84e105c2174c070818502b20c3477440598112100402882b100f208640268087017601543c386210c2e1014051815f037619c40cb82610072128c3dc80b70bc62eec49e804f17c60bb435f84f9092e016407541bb82be022402680871dc207440dd84ab0ba627820ddc04d010e030c79d80891dc202ec097813b1c41057e03c804d010e0adc0af81bb0e723c3a0ddc04d10ea3a4c010827682bf06ec04482b70186013404380bb02be3b840e88f3b027609c44038a470b11057e06180790112012c30b860f06b61f842d28089080201441588079043202ec02680550f0e1e143bd86210c2e1014338819704c220cc25187b9016e178c49e89d917c2013c5e48be517ce2f8c0fb84ef05f215941a985d70b620f241d088208187057c0614197809a01543c384050ce219bc02b8260818701e410c808901760134310860f09c2030c070818502b220dc53d8dd882b3022410c83fb05c201340288785032e21d46168c311e221a540ac4185817628dc3748df481c3022403c821907f60b84310860f09c2013404380bb00a23b8479a89e1052a227c070415f80f2)) (q (ReplayFast.packedGroup 6 0x16de3b08b3a8a6b011427b819f82a6067c076452383f21e0c59b431185ea07e40b286c503fe00ec495430d8d1218ca17ac6c5080607fc0fc81ef03f6298448e83c70b6e2aec29186f30de22a3455a839b069604442af8d4105ea29bc55b82f9025205dc9468153062200e40228201061a2a9217ac04305ea14d40a9452383f607fc48e85b715761b1455c83530aca148c55b82f90f0218641ff876f03f229841e380b503de1d5c178868b0d06179c374836b0e311ba67738edf0db63b8a291c1fb15721e0430c83ff0ede07e453083c703fe24740f786550c6e1c8445c8ab705f21fbc1ce839b14ee2a343ab862d0d16148c33845b783f207ec53083c70d8a0e842db8ab906a6159437447318aca07aa374c77f03f607fc48e81ef0dd22ada2dbc3a10efe1d640fc81fb14c20f1c0ff891d0d8a02d40f7875105e23cfc3988f39156e1b6c17c877311a2235435587ef0ec20d2c2db8a8d0e731bdc55a4731816a07ec0ff891d03f229843918d83008a010c552866d14dd1c8e0ff81fd0e461cc4336805a8e6307fc0fe805c8e47008c0128df703823952194c817065119660f786588e3f07fc0fc892305f22c4a382c1f903f62c540b38a9c80ab07e40fd80548dcb07e40fd81fd131e059c4d141c3875a0d4c2b282f90dca1e743db87ef038e070c37cc0e7033e053a374c2f912bd1b9645c871e8dc32ae40b28b388dab05942df8b3a8d8b07e40fd81fd135e05944cb469d8f021a661a98565136502d60fc81fb05e218641ff872f0ede1a5c2f480b48d2f07e40fd87410e6a01e22f4c1f903f61ccc02ac055162d1236308862300de01dc272436183fe07ec1ff82b1056a01a404d43339cda36542468e78809b0cec32686830bf21c4c278856b06c24a7c18280030016041407e82390c660d9402892c9009a07fc2a8926706660174212842c86c30cec34184f10c9a1c4c1a285f906c21a6434b874d071217a437a8633081a103c2d0861900a11a66326833b0de61c4a34bc33b0e260c0c379874e89e30dfc27883b906051a561ff81fb03fe23da349c4ed205519e6080837d060d19a61bd8307000e0a220b0c35f0ae60582333c68705ae0a2a1fec3fd024e27fa13fc4b9059609fa32ec43509fa05b232bc48309f61212312c67d0ece1d52310c2d300a10a6e080830706aa0c220fbc3d7042e0a6c4c640e1896603848d8415989f6056428d81f70a311876342848487170e441c580510c2f0cbc18a830287171a341c587568c1f00bc06744278202109a302c2e3019918060ff81fb0135179631d87888bc70c6c4c645d783fe07e41fc80d3019e00b417145d58c4618643198635095117460ff81f9247917160ff81f9005e134406745ab8aae154e014861f03fe188c0fe845b0aa6018a2c4c23d0b0f088472e4579887201722b7c1ff03f207ec001809b08de033a2b0c7250e05155618d87088aa7100c133802704c515160fc81fb001a064c71880251ab514d60bb81288a4f0eb43b045158dda38ba279c6430c6e13ca27ac1ff03fa08f402180631a9513ce3928674888f111c21f8d6c89e30dfc3a7435b86ba0d5411c40d58c5a189c12d805105420d6c14440d381a6000406a41bd80da07743da80fb0322171c0de44ef88aa00a421944ed9fce070482044978c6a281224ac06100b615a42818090891f12ec8f5447d86a615940a88a0101d511de20586130c2a116a238c40b0c1a182c22d444b86ae089c13241eb86a61c7a0a3c025028d04e60828139061249c41ed81eb0a8a112a09cc10507be04e40f5844b8bda146a224c62d047608e4182830907b20d7418c805088870aac028443b80e2134424044378ca600d4114816d0ad21182217c02d0c9a22f2215c68509aa120220ec23907ba0d540204407880e2262208c5c50edd1026166805082f70a8c0bd44058c8649f21e8c78d111905ee144817b07a1100615182a509510fee34683dd07ae27a21f7c43302da049e2f4812687a30a8c10d83ef042d0f2e1448287042e0f2c1d783d087df0ebc02843ed8d0e0a1a1e8c3d900a10f362e681bc8797085c1ae8212877f096c10a421b8546086c1ae8216877717c40f543b38fa62142114c03504510e561298394873300b432682dd04750e5610983b504290e0e2a78142870300d40b6435b875e085a1a8c3b301310cce1b2866904cd0c3e3298a18846308c4332430d8cda099a179c5ef0a350bbe2cb851a85db0a2c1d88286824f15a409342eb897211b214fc653006a0a7a15fc38105110a7e11b828b050e0f5c14dc35704ed0a661458277050d04e61ef81390be207b214ac4b904ff11b492880b084fb17cc36c427b856e12e405842798d1a1f1213bc3b100a1091e0ff81fd004e091a127c1f903fa02fa123c25300b508ce0ff81f9059e0332118d243111108a6329843283cf17c40f3421d824a108c3de883e83ef159c0e9c5ef0121074632487108377165c24141a987b617b40c681e8832f019407787b901360eec1e0418b8d0619043d241838bf6180c30287350792282a0c0c0ff0a96145a0bfc0d501a217c409c83df00da07a20bec319060505162bc815c82830504001814482f701a414383d9051105d632086d282b3170c2e4851881ef03dc04d414ba3ae4a2c05888c3024904ee33e928480830104941412f80822662095c0410705049e02084ec8177) (q (ReplayFast.packedGroup 6 0x398473681ff03f20fe417380c51252175c0328d9506661192062c3f905ce39f40628e611cda39e40ff81f90c46186473284a313ea12244938d9508cb01fc07a436b9cf239f47308e6d0eb207e41fc8b3d0d7e1af45798b2d08da0b9c42380c524c622cc4fa8d94842308441b543a783f207ec0ca80b51d020e9c10881f903f6065405a8e8106d60e9e0fc81fb032a02d4740861907fe1dbc1d3431193f215fc73640e5856e07fc0fc84ab01c9072e05a81f903f606541ff861903961dbc7408311074f2cec58b874116850c460fc81cb016a07ec0ca8e8106220dae5218b10862307e4108c73b0e6a2cf20f5c10b1bf9072e0e580b503f207ec0ca861103fe0ffc31182f50eae1d44344868b0eb22c4c5978e6109be139401781eb15ea0334135806505662b920f5ce6d1cf207fc0fd80c503d6121c04d833283d711a42ff8846839702d40fc81fb032a188c30c83f909560bd43ab8e7d0d121a2c59b8b410d8639b457a846505ce072c59340e581a603920e5c4a700ca175a0e1c1f903f6298c0fc81fb14c229640ca80b50386299c39d87511d01070e0fc81fb032a02d40ff890f09f20be40fe898914c229646a181ef07fe18643b7872f14d20f242ec818314ae1bcc37e8a6514be1594442418387360d2c40f40e58152372a05ac1f903f60ffc30c80b501ca070c0b581690396060c35d82f105ea0f243b7877714ce23442d883a111b1060e0c1862d039607ec07281c302d607fc0fc8169121e298c27c82f90f0607f44c480b503de0ffc30c82f10eae0f243b78f3f1e86299c36d85b107421d8479c88c91196191c322887f0fde3b2c78b85590ac60d3c1a3824c8307072c0fd80e5038605ac0ff81f902d2243c53184f905f21e0c0fe8989016a07bc0f58a670b620e843b088c910fe157c2b28a5f14ca1bdc52b82f10696060a0f5c1cb03f603940e1816b03fe07e40b4890f14c613e417c878311c607f44c481ef07fe18643b781eb0de61bf437d8a6514be49f41a985650b5a21e443f82f1159a0f2439083f30caa0dac37441eb8c320ffc3b781cb03f603940e1816b03fe07e40b4890f14c60be43c181fd131202d40f7862307f2295c1cd834b05e21d5c1e486890d160fcc3f7805311aa1ddc35f8a5505ce028c073807b094e0acc52d8083039d072e07281fb03f20e9a0e1c1ff03f2070c491821103f2070c07286e503f629640e587050aca1e142d981ef05e2176443f88b703d5067e3db879d033d07ce344855683971e140fc81c301ca07ec18881f303960e9e2ec82f083e707e40e181fb14b20394372855f0ab22c3458782f10e3e149c37b870d0de22bf45818055074e04241a583cf03e5149e0fc81ff124607ec52c86230c3201ec04084a916150c460fc81ff1246084627c8b12839703940fc81fb038629642d981ef10fe181c46487b701ca07e40fd81c314b216cc37280b503f207fc49181fb14b2149c58b86f10de62c3457e834b0eb5070e07286e503fe07e40f781fb07fe18640b385db122e0bc43be8a9b09f2070c3b787570d12072c38286f10de62a5c54585ad0abe04444138e1b10ca160429241cb8c320ffc0e1876f0eae1a240fd80e502ce188c10881fb01ca059c0e58a9a842316bc2518a948387070c0ff81fb01ca059c48b8a9b09f207e4178877d0bb61b9405a81ef00aa1d442d88f3f1e861b6c79c82110d321c12108c1ff03f6245c3918d83008a010c549866d14d5070e0ff81fb01ca059c48b8a9b09f207e4178877d0386176c37280b503de0ffc30c86bb0eee234c17a876f00aa16c443f856504221c1217ac6830ead084646886ab11a607bc0fd85b10ec221fc1d3855f15161bdc54b41cb81ca1b942b2835303fe07ec0b3891709f21e0c2ed8658838707ec0fc877281cb0bd465181fd05ea285c1888ca50aca0d4c3c288f303f62a640ff896503f22c4420181ef07fe186417c84f9038603943b78779029e0e941d481a1034a31445e58a030df600e40218b730412084413382b10c8e49f20a7c1cb09f20be441083f30346069c02989ef01ce07040a741cb85f2072c0e481c507e6014c4f786f886231e1417a81fd142e07ec0ff896503f22c4405a874b06220d2c6288ca305e213e42f381fd142e07ec54c81f9162207bc37b86f3193203942dc855f16b91e160fc81fb0c071df4178431185ea1de43a5831103fe259405a86030ef713e4651477983f22c440fd877387aa0bc23a5c1fb05ea2a640fc8b11074a0eb462886f301c9180e0fe8a1703f62a640fc8b1103de0fcc58e89ef0d56180c64c85b90abe042c41081c5029d14d64f780530ac614d2301c6f101ca16fc3b0431183fe259417c8ca285eb02d40ff81f903de1b1417a8165073e24ac18886030bf6157c2b28b331672148c2db87710e961fba3b8c1f906961bdc58045b783f2232c37885b68a4707e40fd8770862307e417a816503fe24ac36280b503de07ec291831107ca0d1c1a9834b160e2ce45808b3709f20bc43868b350bbe1dd4469887f0de61b52188c1f903f60c443b8c3c905e11d56345875486230bd40b281ff03f224ac188874b85f22cda188c2f502ca07e41888b010d8a07fc49581ef0a460e7c09481770fde232c3a586fd0eb62cca188c1ef05ea0594291839f025205dc36281090622054a3adc10b0076054a3a5c2f5073e059405a81f90daa) (ReplayFast.packedGroup 6 0x25944bf87351301011e023803d016a07e40fd8195019239840ff82f50eae260473e8689018625f2023c04701920ffc158803d03f207ec0ca80b5011a02fa061c0f51cd902fe0ff81fb122e07f44848dfd02120c6c4ac408d816a07e40fd8195011a39b43448756811b03241ff8047056200f405f808d03fe07ec1cd831b1229023606285db018a0f1c39780b5011a1f8c40d8376811b02d40fc81fb032a0324730808d018902fe06283c70bb6013c03d80b503f207ec0ca80c91cc216cc1cf81b10faa273c046c08d03b1011e027807b007a02d40fc81fb032a032473080c503fe028449d89431222121c1e385db008e16cc1cf81b10e5e1f544e7886d03b2162c046c18305ea39f2027c03d016a07e40fd81950192398473c81ff07fe188c30c8d9505660a4c02784a7066624f2027c1f903f6065405a803d01920ffc1598e791cc2365414981ff1276250c023872f12220e7c2d980c50bb607f448284630d12162c43987df035e0424085893913ee2502023c1ff07fe18643b78e810e76251201ec0b503f207ec0ca80c91cf200f40e58e6d008e01ac6ca84911cc9011e24383ff0c32120c344876f1d0218047308e7903fe07ec1ff8d950566020414982bd14ee1ccc53c403d83f207ec0ca80b51cf2032473080c503fe188c30c81fd008e0a3414882931cb2365405080990002001c032806b1b9639b494080a5014e084c234823d109246cc0278d5b0b1200f405f8e30809f091c2c34047816a07e40fd8195019239840628e7903fe188c30c8361011a39b4253818500f6372c03280471ab6008c2e8804f0199011e73081851b9607fc0fc80c308d6212442891c92366202413882b701ca03341f3802f005a38c47348e5d083e108c023811d0445030e7308137030a350c2ed86a30d3e16c40614137911e2244908880908d2039413840c383de07ec0fe84f901ce1e9c3cc89cf10f607540ec814d07c60f1c09b898e811b07e40fd8195016a399404680151ab502360fc81fb032a02d473c80c907fe11941598361011e01ec1588e61018a0fe401c82471cba17fc6e582e1014a251c3ff92630d461a7c17c84f901da030c5418c0b074216fc04640c383f207ec0ca80b51cf2032473083ff08ca0acc15882471cba0d8404785ff1b96251c3ff92630d4600e403d80c5074e030a2ffc1ff0c3e188c0fe85c50046057c02d825d08b5030e72e8e6103f60fe46e582e1014a490453e87ff0b66498c351869f075a0be427c81b1018603b2232c1f903f6065405a85451b2a17fc232807d14e517fe2a28d9503f601f453b454583fe07ec035809888cb03142ed83c708c607e40fd8195016a39e40648e6108ca372c0ec87e310de151492a856380e207fc0fc82b701a6033426a802d1cfa0b0c72e45458b621cec2c54465816a07e40fd8195019239840628e79014a09c43ff92630d460e9e39d83a70d123a021d3c1f903f606544118e8086c302d40fc81fb032a032406283ff06c23654159837980fa29d21b0ce610c0201940358dcb030a39b2064c37908ca07e40fd8195016a03241b081ff07fe186414680a11b2a151403f8aab152a0e9c397873b0ede2ab22a2c1f903f6065405a846503fe03241b0896112e20e9c0ff83ff0c321cbc39d876f12e50e9e0fc81fb032a02d4740868b0ead0de623281f903f6065405a8e79019239b41b08269018a07fc1d38e5924da36541bc85451d021d543ac86a3111a223c8d9921108d611a42b1891912c2005c2d983c70bfd158e25581f9014e03946e586d70b0d15160fc81fb032a02d423280c906c20ffc30c872f0ede15142b18cf30e8233fa2dcc63f0f1115162b18c8a86f302d40fc81fb032a07fc9368d95002e02d40fc81fb032a032473681ff08ca0d8413480c507fe18642dc8545123225844b885b3073e06bc1e387d50f260de439787410e761dbc4c345b988ca07e40fd8195016a03241b08269018a07f45088a2f13260f1c2d985b90bff0e7c0d783790f261f522dcc3ff0c3207f4397873b0ede28c22a2c23d03fe07f40218d5b00b600040018005004600a42a28dcb1cd2046447045638d721ccc39a8c868ab318dc392866e8a4f18dc3928670874f07e40fd8195016a0e9a232c0c90c46186425143d18dda27e2064c1f903f6065405a82c700ee1a3424184651cf239f42438279051a1a344f482b70956103430886230192397416784e70ca618cc31b8e750db6277c1e8869e819339f434689e9056e12ac03b840d1cf207fc1fc81fd04320ba42e280c91cd2149c3198563087201746ad84450ab1158e20f88391206277c2acc6431ce9149e73482190c3e100c311863f0c6e39641318e6508b6488c73a44658d1a27a4163840d03f207ec0ca80b50d9a18cc31f8e59074f0084732436183fe07ec2438333014249b41b0436b858208ba0e5ce7903871224732418389720b1411740c5874e072c0e180b503f207ec0ca82f50eae39f4344868b03062c6435f80c515d5060e0fc81fb032a02d473c81cb074e0bd473e86db1cea0ffc3ab868b0d121d4439781c303fe0fe41cf836b0b66060c496846505ce028c09b807b00fe0acc57344659cc207e41ff8afb058a0b0c1358dcb1cba2b9c01689ed0561060e2d98e791cfa1b6c36f86dd1a8607e40f781fd0792176435f80c5133a060c57486f30d3a2bda062ce7d0d7a)))) (q (q (ReplayFast.packedGroup 6 0x7bc0fd81fd1622285c4b281a1034a07540ca87810aca0bc41ea814f1945069e41288210f32069c07441d5808e1de40d281a103fe25940fe8a1703f22c4401e869103de07ec178877d19460be40a787ef0bf6157c4658c990eca1bc465341a5834207fc4b281fd142e07e45888047007a1a440f781fb07e20d4c1a5819518a20bc42f386f30dee01e464c85bf0abe1d94464877b10fd068602383e907d60ea40d283a503420eb46288ca7194607540ff896509f207f450b8a030abe159464c86f7032907565e5803d0d4e31440ff896503fa285c47984030072010c0228b7318fe072e10492bb04cd044617c84f909d502d60fc81fb008e00f431281cb01c6059c17885d90efa07fc49185b30dca07bc37886f3161a2bf42af810b069602d2071c04703961b9401e86250d2207fc0fc81ef03f6245c52c85db05e21df40ea86f10de62a5c54585ad0abe0d2c08880b59c5e16142c18e1b0a4a19fc05a886910ca362c3db882701c6054a0eac1f903f629641ea85db00aa17a42d881d50eb9072e01e8625008e1a440fc81fb02d205ac17887410bb20f240e58a67074207663af81d591ba22fa0e5c1f903fa07ec4c486f10de6297c52b81c3822238ba0d8c1f903f62adc0b28b36835f19ec5104195808e06546524079808e07e40fd8078832b07e40fd86e0829b011c0fc81fb18b62c0c0b38a8e808f00f4312803d03f207ec0ca80471cc21a0474081b10c9206bc0a68a20835f07e40fd8195008e39840d8803d0c921a0457681f903f606540238e61036219240e18e6d035e0b5c6e5803d06e6365430881ff0c4639a427084b512ee01f455841c3807a1a04206807704f2120c35681d4836300f40fc81fb032a011c73086810c3e100c3118e7d0362070c2468289054a39640e58e6d081a120c3568e6503aa1944321864f1cba39d422d82631cd210fc47f41d595b200f20e5c1f903f6065473e83f90362070c740840307fe118c0e583d0838707e40fd8195007a011c73083731b2a3a040ff82c71cda070c25c84b31b9639a4037860e838700f40ff81fb12ee34346478ab10e6a01fc0408d0b17d61abc67341b187f207e40fd81951cfa06bc15b803d008e39843408e81080607fc1ff81fd0362372c0378203051239741528e59038639b42bf89f90396033c2e88003005600bc6ad82610a3638c473482430a6212cc4e38ad5022e1d4a0e5c6110c46137c2a38478838707e40fd8195008e398401e868100de0a2474084830d5e1cdc3a1873d196906c60fc81fb032a3a040a683f9035e00f40238e610d02028c1748651144106be0fc81fb032a00f40238e6106e636543408285054a006472c413783fe07e45968977014a30aa073c67b0c821b42072c67b0bc9037e2a3851a818b19ec24b408d89aa1872044c1ff03f204da023c089011a07e40fd81951d02031402381f903f60654308862301be028c3c886491cfa0b142dd8c2a81bf09a4072864903fe07e40fd81951b96034c1b780df15e6310407387990bce1f940ec40df9cfa184431182c30ac6037c72e40e783f207ec0ca8e7d03fe372c069862d007a187c30886230e6a1944321864f1cba39d473484df058630f40388a83187e039c2418e6508b601fc357843f17a9011e1348047018904261fc82e10c9a0b9a023c1f903f6065402383f90d761b02072c03d0d22100c0fc81fd1622285c65485e707aa328c17c84f901ca07643f28799114603ac37386eb0072010c35f865516e6302c115826481cb07e458883f90146029c0528c8f18161b3417340c5811200f431d80c5011202340fc81fb032a3a04134836d021200f431d80e4821300f431d81f903f606546a1869107fe07f452588fb157a18cc0d78d370b7e0a5c3b28109119231540ed831b036201ec03f82af17ed06be01e81f903f606540ff86a50d4e33d405082bd1b29039639f80c5807a07e40fd81951952328c47986330cfe19ec7368e7d0d7e1af491b4089807a18ec0fc81fb032a3a0406280e50e7a02220a6c40307fe0fe4206840f062104de0048005019d022647a808901eb19ec3c440899cba09a41fc8e7d05c60222072c1f903f606543a18e80818b07e40fd81951d0200f431d81f903f6065420183ff07f2031433f8e6d0afe27e4064c33b23e903160fc81fb032a100c1ff83f9018a27e42bf8e6d081a4a62062c40f2531030e33f80b580d61274241408d87fe07e40fd81951d0207fc05a80c308060fe404683d0816b07e40fd81951d0207fc0fe891d121a25944c0873512fe02d437e81eb12f102d60fe81ff121a07ec48e81f9032a256c0848dfc811b04144e086fd0a31013e0828518808f192473e403d83f207ec0ca81ff07fe186405a803d011a188c0fd804f03fe011c146809900d6019430880e5018a07ec023828d009e07fc0fc8195016a0324730809900d639b4050848708d221248eb80651b9600f44b1826b015d03960fc81fb032a02d40278047051a07fc73c80c91cc20a4472c809900ca372c3118619014201ac9408e6d017e12e425a8e7d0a7a39a2023c04f03f207ec0ca80b51cf2011c243860100d6070c73640c585ea1392023c3ff007a02d40fc81fb032a07fc30c8047011b1dbc740808d0187030c39d873312d1030e4b38741130d02fe3118619081a128a046c0b503f207ec0ca8e810c320ffc3b7803d03fe) (q (ReplayFast.packedGroup 6 0x7661c885bd060607641ee82e8875b18243098550813b026404e85cf07810ea602892c90c3e15421d3c4a101210e9603581eb0122130424043a18c5603721cec4fb09450e6e314838506120f74145437b86f60ed41444381899a07aa1bbc00308aa01821b7c3b505610db60fd81ff013108d619d823486cf189c3894361867a0d121a9c3dd00810b1e00180070c52189c16382d104760a2c1eb805083d712640f5434f87ae0f6418741d3890a195c0e9433387b208ea188c02704710be6013825704710bc61f081ec85db01a408642c785a20bb215fc10513950af62c0846a853f133c24283fd0901030619c80c0852f0cec0808304850b0b0c595426b820a0c12128c3712355093e2e085c9090508ce2448466845710fc210421180d6130c24c8480834b0e444e041598b2e06940ac848483a31c740e842038052115421a41f7871e22ba086c2a7021907ae24d809083b7049c24241d98c5201ac145827906060b54153832f00a107561618a0e82a318fc0a841cf8c8a2772097c067025d072e31f81f683930a7c18741c58c8219c20e1c0070add06ee32185588367190c29341b18c7e15520d3c683085905d633d8174834b1a240dd41a380de08ca0d0c0fd049d027e1c7809e833f103c422405581fa01520cac06f0ccd05de03885c482d7191427741698c7a1f220a9c1050a2d05161b3814482a30c6c47383691175053e11c823b04a210220a6c36302b904a61de85cb0edd0446205929c821b1a2c15f40eb89760b2c3a940e386f61882060c0fd060902d62d486090b4d01e61d88385055d015619e8304808f187c201862304ca0e0422f403d83f207ec02382f1016a011c03c805502d207e40fe81fb02d626242b281ff121e1e0401e869103de1d042ec80e314ce16c41d087631192030443f40e380aa0f2403c85d90e8202d4023816903f207f40fd816b13120d4c0ff890f0f0200f40f780e30b5e296c3578a63039e0be41ce871881c7011c03c805502d205ac07183c90bb21d0405a81f903fa07ec4c485650f0207bc2ee40e383f607fc0fc890f018313e4531405580f2011c02a816703f207ec17885d90b6602d437283530aca1e0407181f903fe248c0f78b130e3e13e406040e982a614a443287c081c707e40ff803b1245015602380790dca07fc0fd8917007607e40fd804700f229642ed81ff122e02d437283530aca1e040f7805515360be427c80e280ab07ec023803d0c4a01e437285b10b5a15f402a8a970dfa2a2c0868e2e81c70444303879d01d503060cf8606816b01e402380c102ce05a438f80c1008e01e40b4816703f22c5405a8055075a16cc01e86910eca22fc95281fb05e217a42ec80e307ca1dd2071c0c1008e01e40b4816703f22c5405a8055075a16cc01e86910eca232c0fd82f10efa038c0f787ef01d20f3c0a640e98efa18ec0fc88e903de0fe43f783d315d6089c38580f515520b8a071c079008e03040b381f902d22c540fe89a303fe248c2d9803d0d222b3c1a78043016a01541d68765118a05dc9468549161a1bdc0d98afc818301e402380e303f207ec382816b14c901e602381ff03f6030454c891d01d201e2088c1c103921eb40a8407983f207ec0608a6103fa265c0ff891d15322394023803d080601e408881c102520fa41ce839b14ee2a3435386f3032a15940a781510072010c0228a6f03962a920a7c1fb018204440fc8a611532011c178814f03920f1c46e87be825304a40a7c1fb018207e4023814f153104460fd80c11532011c0fc8111029f1cfc178411183f603040fe899703fe247401d8110825307f40fd80c1132e01e40a7819506a61e0454c81f914c20f1c0f78129159a07f40fd80c1132e053c3988194829f07f40fd80c1132e00f431286f30de22a340e18ab4822307ec0ff80c1123a053c07587a7254a014c54c81f914c20f1c0fe8997008e04440ca847d038a1dd4178411180f207ec0608a9903f229841e381ef0342068c1f9839b0221068e0fd804703f2180a0d0c1fd03f603044cb834b02231bcc546407983f603040fc8a61008e0bc408881a30bea2a6403c83a1078e00f434881d8822307ec0608a9900f207e402381110341068e0fc81fb008e01e40608111153106860fd80c115320e843bf814f03f229841e381fd132e011c01e869103de1d8c46488cb0fde0d4c1a58195151a0bc42f3887f0abe1ce20a7c1fb01822a640ff891d0342011a088c73505e10306023814f0222068c29180c08347011c0a78783036104460ff81f9008e053c0b2892b01d30be40d840c183f2011c0a78165073e1b140f781fb018217ec2af8565166606543b882f10fde16dc3788696818307e4023814f02ca1b1401e869103f603041a3835306962c1c0ca8b0105e21bcc03c86d50d2e10f445f92a50eea177c3868b34818307fc0fc8047029e0594495839f0d8a00f4348861f03de188c41283f3114627bc29a8b1f034a030407488210346054c01c81b108c2195408840e9808e053c0b281f9163e00f434880e90dce06c2074c0a303f2011c0a781650c2207ec31186bb097a2cb42738425166a177c17840c183de053c1cf81a50fde232c412879903fe07e40238165125600f434881fb034e03a42fa807f0102073c06086af00f208443b141a583fe07e4023814f02ca24ac0d0c4f90361053e02381ff03f2) (ReplayFast.packedGroup 6 0x114c21a46e987ba0b821f7c43b09a205dc1f746e7858a09d229ac003000e135429a43ef87de12122bec1050af91b9607e90ce8dc303f481846df8c26186c25181968dbb041484346d784920882361c10521311a9e2c09212817318fc05c4607820a181a2fac1050be902e635380fd017240ac00f85be8173041435380b90c061a9c1e980b98d4e02e4361841b0b0214ec357839d0d8b1b1436ac01f0c391b167cf801b20b51b0e08086a70d83410400f862481731a9c05c86bfa0be007c88946bd87b607a2353c6a700421ae607e84bc8d4f00841f080210d4e106c29d86b90b021abc1ce85d98032176235cc10107d10ae615c84908d5f12d490146ab8202412a353c0b90d4b0084351c01d21091a7629888868d3318ec84546978c7643b2338c11d01610d461a8809c8cdf10fc1e746678c6e442232cc02100363eea312c63f21ad18762ed8fb68c1718ec88c45cf8036173a303c0fd2175180e31f91148bf718fc83045f581fa40da2f6c63b1fb917a631d91848bcb17cc0f4456d895615b22efc6372305177607e85bf8c7e42d205cc63f0b7e02e42edc019002e416a05cc63f0b7e02e47db85d9803a3e822e7c01f1f3d16fe00d85be8b8b03f47ce45bf8c7e007c05c80211f3d16ee07e90388b6f18dc83145b39f6a006c88045b18b62006c00b90308b633ec400f8f9c8b5f16bc00d8017211516be7ee801f1f5516b62d6801b002e423a2d6cfe1003e3eb22d4c63f0c763f022d3c10120990f8608283e087d3435c00e9046833b45ac20f40d9800e0fa424240ad815a03640ce828d0131162e255821c8b1300842c3c01f20ad15f607e90ca8adf18fc082856587c200841e9c01f10d502e631f810501720f4c1f0c4a722290f4e31f81050172008408642c789760b1453841d98b3a1212086c01f20c102e608680b9083618fc31b863b01fa0e740ec82c707c2007485a911722360f4c8804465858a12ec44e43e1a0ea4224846903107a71b6c16284bb0a7622720ecc63f08360e7431d810d0dda02e40ec82c7a232007484541d9820203f40ec8465058e007485a91010382069c02684ab21e61244160916a858f007486b41d9a0ea416c84790310522069c02684ab20da12443fb8946821b1bb405c841b000e18fc08682c707c211942de83d305d20fe40ec43d3800e18fc00e8e8d07a50b1e31f86ed0172106c00383e11c22423c1e981d8821b18fc37680b9000e0b1c2b285bd021a0e4416a8617003a3a3a1c5c3910715159631f8465803a4472163c4651c220b1c847446589aa119229ac5350909158e31b9088817318fc05c450b81de016a025c33b00950f8e0778098868f03f481542c7858e076205cc0fd00420ff431b80fd08360e740808021014601ec29d89c9087e0f3c41c883b07c614e4926851f20821a4c00a8121024a0d1c285816f02e60e7c05c4559848a267a2aac43f1ef5152611e805a8a6b065416b81a901ad08de11b823b06ae099a293c01d21310e7607e810107a20f841ce85270a53148c4e1452787ca1824306860b032e053422d86350945053607780030299149600980211f1913ee1c88288873b18ec27d83e1020203f43148637073a148e009801d00423d6a27dc3e1020203f431486370c76270c1cec003000e03bc1ce84fb019a17cc0f483f50562027227dc0ef0006149427d84a30c26148c22d82dd02be26dc02f439d800e0e742f981e907b6032c145414d82be053402f452581de001c4df87b8873b000c00380ef019a0b5c291839d032d148e304861509bd13be00e909287930f2402d44c38042129a1f4c003000e130a1f0c3e907c213ae0108105094f007484343e987c20fa425384cd803a420a261c0ef07ca17b4067418986760622253c02107c10e2e01e838a87d30f841f484a6897b007481844a78dda001c3148021090a040407e849b0b2a0f94250c013003a3d6a1f2c003000e0f9224dc01d211d125e00e908887d31bb431d8637020203f400384ab09aa008400e908920624234845908f092220d400992631eb60fa436d862909061d34243891e892314ec211448d8e521c4a23ec09d08cf0dfc0be44658c52189c16b86d287c304141f0842d90d6007c88a43e187c2102682e801f22210fa62378591032d0f8631d8637020203f400180070c521bb41f49117216a446482d911d07c214ec41a883b24c6493443084090af6143421689c3021e03bc09081bf019d10f608683910b7a185c310442d8b220404237819713851026314848509061354243911b0db626f434d43e98c7618dc07e83e907fb007c81543eb856e0cec11d43e9820203f400180070c5214ec1f4883510720f8c43e89030a3e418c8329069087e0fac2428595002a3d5c1f2c0ef07ca47ba1f5c003000e189c25584d520ce277c4cf82b7047a16f411b90590586415a1f4c53b0006001c1e78423088210fc2558f7b227e12148f780ef0b2a0f961ea80ce87c7001c3148835107647ec430850d0af6120c24389cd08310f8685a853b0006001c1e78423088a12ac7b9848523de03bc06785ed07ab0f840f443d38b7a0cec3148391059a0c0c144861700810f4616882fd804200747f641d9800e189c0ec86f505fa1c4a1e7c53b08410b467f3801f20110b1e001862705a20b1c195c32b04750f2693f815d0aee017a1e3c5670a5d0f0631482a70cd1))) (q (ReplayFast.packedGroup 6 0x5a2230c50308c11de607e903a8ce708f433946b785520dcc061849d0e921ada3bbc2c1204d052e0e0814a82e707040b943cb8d020f2a2dbc64f0b6d0f2e00382a507951dd6005925e8d3716048aa4435886a1a6a3b9c2c309b11dc600587f28ecb1c943ad87030b9614ba3aac0fd205d1856080904e8097008402544ff864205020edc43303b605b223fc62d0839012e327804a88fb03f4816414d81fa40f2056c1012085012e00f80ad029a012c0bf8754815b007c025814d015a11f40bf800b0dda18cc344907288fb05fc005800304f618cc344801f0dda00547b343a5803e1d721cac6150c1a13fc2d1847e829b012c056814d02fe000c00f8395074a09ec080847d002a3d521d2c48902fe04041d2904288fb12240bf83a4872b007c0bf800320de09ec00a8f5e84f7091c1ca40598db601620a6c14d003e0d1a0a6c14d003e02b4025876320be005423e8fe704f6416223ec0031c02415c23e8f56829b007c025814d0d161d8e37690688ea71bb407e903e891b37cc0bd8f9a815b02b43a9804b02fe007c246475f8202414a3adc7250e0d076e0bb84d103b610ea246c00b0dda18cc0eb86850d12420424682c3216112362f1831b047a085c3ad8220815b02b42468737803e1cda391c31b042d123605687530096007c0bf81cf09120e962c086a7108e21348fd926310c20e9428e8236874b000c1d241cf81fa40d2056c753009602b4246801f091205fc00586ed0c661d7493e86830e32005408090531eaa0b0c2f1831b039e08f410b904f04420a3436d87228ebb040482a471982024112246c01f0d5502b63a980ad009508de18d81b1046e085a056c01f0ebe1bb42468163022a42843ae90b10b02005435390811ece16b4424884d10a21c648eb87cf101202b47fd475f82fe002c319848d0d0649f400f909f20fe1a9c2f1884910a208f48d9880904460c840a8448d8d761a440bf800b0dda18cc246868f0ebb05fc18d87590b59123600f817f001618cc345875d0642123400a86a710a220243af4761858609c447c82208ebf178c18d88e702a2085c1d883891eb2096c706448d9c360c6c473848d042d1d760bf875d0d4e21248d9873b04451d7683c831b0586085c112875b851a260a3acc2a3042d12361c4848d04ed1d4e0bf804b003e1d4c3aac00b0dda0c3483447538ea6007c025817f20ce002c37686330d0641a23a9c01f068e007c378801f20be007c025817f00161bb43a9927d20d11d4e02586a710a2202442491b30036045400f800320b2270c7cf8453058646ac13d822106d23f9c11e861701de057402d428b8d160a2a3a5c6ed22850dde37691328097193c00f8105009605fc07e886b21460ddc34fc0151ec10dde12e84550d3e0dda3a0c725042e04a638381290e051cee11e85e28d3f051433a4395872a28d41298239042a0f741ad8050883b1c94388421393da095410a841d0425198e1ad80408a4305ec151836c893f136c16e85d2886b1d644eb43b38382101a1c0c6890701086e00382a30436085c17f83170c420a0a14fc685053d05360bf800b0c65012e3278105003e012c0bf800b0c661a14853804b02fe002c319868903ae041400f86db10d6169c854907b06e20c6c2f18217047a0a3413988010ffe220c931866308261a7a025c01f0d860414435864f02fe002c319814d214e1a0c34385f50912169c00a81150caa000c7b0907b2152012c2c28371003641c41d9852103823fca0a6c6db086a15042a685f50b4e00540b1811500063d8402590710e623fcc0a6849e886b12240bf8003086a05b421c84ab08d22124423888324c6016239cc64f24f91cde07e810120511bee19d86fa82ff00840bf801f0c7e0d1a39ac63721f51cce00d8fbc8e63070425c82928e471a7c93187ec8a43169c0b1800324ae428c7b087210e320f9485384ab05861b6c290417f820a05fa2fdd2650d3d05fe010817f003e17ea24fc01b003e495a1d3c49f074d1bee1c8830289b30a44138414d8df60532264c4d909920242390c54d09b205b238fc5f1019d0ece23583b302e51bee21283e48b6f153426b816c82ff18fc0bf801f004218ec832447d86760c3c11c82d904ae119c028417f803e05fa1f7c6fb0e9d0e9620c89db0a190b5631486270006001c1f742938596101a0bfc63f022a02e431485b7074a1224010905d0202410415e884710a2498c40480151eae0b5482c827b1fce05fc82b801b0dda3e7c83487190e3e419a0bfc1010caa189c001800702fe419c36d869f0dda0a3414990691f3e0cec077847c84f712240809041057a2144404884d0f9e21248eb8581038205cc00d83711f3e41a4056905706760134187827b20cd0b560809041057a21343e788490b02380400382d51fce006c3768f9f087a41a216ad1d70202410470086290c4e000c00381c102e60da41458289056e02c40a584b90642419c18182d5062a010238fc6db23561a6c1b487590e9d1c663e184db0a9a0f92056c0070382251c16080ad02dd1c163a787690b411be608090488de703bc04d43a58c52189c00180070de6008482f8e0100360eac7cf86ed20d2114c1c0c3810b2a16441d24407880e277a379c0b900424172378c101208116de01085b6846f0a3446f417f85ba08dc3e184db05ba0e64217817f0dd7015c2194381890a0e0424144538a82) (q (ReplayFast.packedGroup 6 0xa0e03482a30505072e18d81ca8bff14b428c45fb858608821a9c355082e0d4c2de45758ece15d21e0c62900d20dec1e045e580160c1418383570125176e2fd827088930cec22445c58b8a176c2c085832301176e8c4858522f1171687790eb0afe43a22d7c5430a35093e127915921c216148a9424f849e160c2bf90de849f1a6c87141d3849e074a0a3c105028d06062a7864f02c30cf438d41478302152c19e8055028e05840a045618676194438d41e9820203f40f44559819a1794068453580060c6c18281cb83960c1a0e9c56703a51486341874c8a3f17ac048451da2c60b2c8a245118c8a1e92284c06b00ea3eca27dc0c7033510f6037843c872b13f41ca415180d20542186c40d061909ee013827a82b31a240ac44ed80d617fa0d1c06f034511f631b856083e319440f841898ca20622229c02f0e4110d632784528833006c2ed44178d1613ea0e2c6350389057e011815e83b301d40ec42118d0a0842101c6450405068601881a0882b03bc011805e8267103409943cf8816486a1dec02901de01943e184db019e47bc2f883d4865719f431d8110859f0ef41594213801249f20d1c651005a0b3c0d1832b04250d1e22a867486231a243d242b98c8e0964188417b80d205ea06ec40b01b906ee22a81ba853301bc1444213859e07c414c41db802a3dfa043c07109a200bc0ed405980b2021c39b41d78ece4a6a02cc01f03ae016434183470a6a0ae420a8691010e05fc0018007039e053424486a70966212442891b31012006c20b86ef0b8a1d8421f89f508fa084c2dd4059803e14d415c8415010e075c0bf800b039e12243539161053a2124423814d0b76220c9318417087e01621a3c01f010e1d5421a83ce8573007c0eb8689082a021c3c0817f0016001c15c916125320a740a6847d0b7610fc00d85c5086a1d541618347091a12ac240848709da10642848421106a21f4931805889db20bc41891b3238e1d82246c9df10e2107a21ac08702fe075c0038151082d105600f8415010e05fc3bc801b0ef6171220bc01f068d105600f8087068f00841a343cf8036171215cc0fd206505463458520815b47248d9841f0ce60882043c01f010e054435587810df214ec01086f103ae05fc00591610ebe46c441c883f238e087c91a8a0d09121e1438c8761015a4a6433e878282a3075c344801f0f02021c37c80210de205fc0059161053a4a643af8615015a19bc41c883f238e48d40a887610e31054600f8781010e1be40eb868908c60084134810102a2156211bc3850efd076634481d8810f075c0bf80870d12006c010801f002a08dc29d82b90b5e105420b83cf23fe0af215cc48d20bd08de00a801f0042006c0eb80870cfa1a0c344868b0c5a1e040bf8003046e417484a90910f061a9c42488512366202415c843504f63d7221aceb51f06096c7e442b9858646ac56b8224846f1e0400f9076810f14d40b18087082a105c1e78839043e0af40a8c415079e20d4931887d082e008400d851f03ae05fc0059161053a054482f909f213601647d2877b21390546005817f03ae0a7420a83cf1072471c41a926310fa105c00a8021003618cc28f851d046e0ae421a831b02a21c2c3834435801605fc8b080210036419c7cf84350a221e0a15cc2b920c508de010817f09da08dc0d887670f0510d636d84350cbd0a960e082cb0339021e0bf800b253214d429d85af0042021c15245af8b02143442e885f2392087c21084130579021e005817f03ae0a7400a801f003614ec0038087057210fc3378835107647ec43084190a1a121c2bd8483091b386c7af825b1f490ae67d48e2304b63d8a043c00b02fe075c14e9161003e006c29d800720be415c83190671f3e144421f866f05861e0c41a86db23f622740438418854b05fc00581d722c2007c00d80210a6a14ec0b180070ab216043c882b9096a143483f9067091a217c152821f0d4d1566005817f03ae0a7400f801b0a76001c27685af087e19bc41a883b23f6218420c850d090e15ec24185591c3605ec7d245af800e16bc83e44ed801605fc14e9161003e006c0038e0120be416483190671f3e1adc2de843d0f060adc7f384ed0ea712ec20345af9c46418c0bd8fa88ab3007c83c453583ae1e040bf801b0042007c00a905d1c2e3e8c12d8f5c8a2312743b386b085b3085410b823d051a144411041f583ea442c346912e83eb1a0433f910483e30cfc16c823a823f07c40fa811e87971c7438942538d1a14d2109c6470425075e0eb86ed0ea61e2c29d83cb003e10fc84083cf1072471c01080150ec63d9c2f1815104a608f4190824d20e50f2e376801f2156008400a87630f0e3d9a1d2c6850f11075e37683a50dda05fc005875307961e2c00f885b21621e4485081d70b5e19448559073087e0f3c41a887d133e156411e85e30ec51e462c084b305710f2e376817f0042007c3b18e2f07951e2e3768781003e425a3a9c01f0ea50f2e1e590ae8f0f09742f145af8c86075a152c0070b5e0f2c152836d1b1516be713821b0b5d1e1608090511bfa0f2a3c0c64f0f0205fc00586330cfa1bb4010801f0b5a1dec3b147818f0a1bb402587808f0b012c3c1c17f0042007c00a85af20ca389c12d8f648f03007c857425b8636178c10b825b08860e243bfc33711cd1df62c0846c8ef70ab439141698636) (ReplayFast.packedGroup 6 0x13d60c183f905c607fc0fd86ad09ea374c6c382c30c0b2a04040894e89eb0fe417181ff03f607f415782711502279c4a78801010247248d98d9d1b5609be110826f09e900ee308862309be3c1c75c8f251bc612ec16588ef007516961ff870683071a9c6ef81831e2510c61fc82e30c22188c26f840303fe0ffc0fe8ed71dce1e3c7698dd70d5a1aac16586e3004a279c4a780451ac900ee0ff81f903fa3c1c75c8de309760b2c4f3894f15de25bc01d81171ae217f4723404383fe07e41ff83f90c1e0acc021802f00ca10c4302404387fe183c15989f50b4a09b4021808f051a001c388823d0416082429e83051dce3b1c6f98321128e0b0490588008a7b102c29e47118bc6023a307c08f0b4a09b4205804684db18441ff861907f209b22d2c0430b4a023c205864f0a92183a336ce0b0022359230acd710022386a307c3ff0566019c4fa45a59c56007c78045498cf628a2218c1ff03f2136c30740438816023c30883ff0c320fe4218804300ca01b4159864f145219f4136c3970b4a00f2023c67d0c9e28a2021c28d0086011c1364431851a010c02383f90d760b8c0ff81f9019a09b66eb8dd3026f370c1618271100246cc0ff81fd002217ec2a48d4e808f00a40178d4f0022370a021c3f90d760b8c205828d0c220ffc31180a309ca193c1368047008600f409b83690726185419084310e4219f43834431811e001c58d40438c2207e40fd86190ba2168408088b1068a06440008042808f193c0478547086205b400080290e32011c2f1426d8c9e184431186bb01461394205808f03f207ec30c826d020a151c218816d0e361c4423c80010052169439081910c520bec10a866d008d09b61fc86110d76188c05184e5055e0b8c14683ff0c32167c01e8137025e0da41cb81010ebe0c843b0826d1dae3b6c2bf8eea8ec320048d9921f01fe3ac23afcb1b011d1cde44082b28e43023c1ff8a290e0d1c6620583ff02761c1e4fa82b28c2b0abc30a82250fe2471c1368ed71db6160473046159d723af42c08e5c8ba3184430c85a10726167a021c321055e023c14681ff03fa082402d804304e2200440391b324220bec90f803d1d7215ec17542af88060ffc1fc82ae8087184431186bb014613941fc82e308060ffc76b8d650f1e12e41658042855f0b14165878e808707fc0fe89e7129e010c5aa408f811e0ffc15782b103fe07ec2e8809b0012019c2a9867d0c661d9c30a413783fe07e43ca81368d5b12cc25c8dde8d5307f402e92bb00b51a6e50f82708ba30ffc31d82b08aa7184430c85a5025d023e1b583ff05620abc04786ad0d52121c146861f03fe188c0fe87071ad2154c013805d00b60964088845a8aa73bcc76785d1000a008c2a980291bb63bbc062869a8ba3100c0ff81fd00ba016c21c826308aa3bbc37186ef1bb612ac2e8470786d6004c746440187fe2b2c158436b8c4618641b584010042007c70041b98c4618640dc84a28b73092c1248e848ae300846ae45158c22188c322864109cd06b60ff81f903590dae05f80fe86c710341b1425d89aa0b8a07fc01f0036362a05fc3f9011e0dac15689f5017e19d42b8870709da0b842dc846f0a2a27d42cc83f907fe165c1cb84ed0c3e07fc31181fd0e42003402e805b01fe097422d804b0e323b8a390c3f907fe0e5c20180250ebe1c6600f840303f20ffc1fc8dc31c0e38bc6fd8dfd05820dc40e08aea8a2b27d4276861f0c221c6400680250052154439087610e6e007c0ec85148ec3100c1ff83f90ebf007c7064737880607e41ff83f9003e370c7038dfb1bfa385c160853b03822bc238cc61f03fe188c0fe800300b2017402d8f2d04ba012c22d45b9855a27d427687190b720164390c01f1c3d16e624286110c46003401485b909cd1c6623c810524ce0c6c38783048e0f0dac2b8808f055a27d433a80bf080618fc2f1829d04c904be01e861f0c2207e41ff862307f204ba2b8c36b011e0ab44fa86750c7e15c2223c4471af2110478646b1802a007c6a946758c3e18440fc83ff0c460fe423a8689007a04be1cb8101025d15c61b582ad017e4a620d6c1ad0ae2252c05589248ae307fc0fc857086d70dac1ff82b1093a19d21b5c28d090e1844311861908c6128c25282ad05521aa4356808f06d604440108e891d221bc43588dcf09c212d411782b70c9a1b4a378c61103fe07e4311802d019a033c16e84de8d6f394471d81831b8d0dae30c862308c6129404784a30d520aa4156828d090e0fe435b86f105c21be425580211d0a3a241b58dce8df3192436946f18c32188c23184a5011e128c15686f10ba2008400a8d5c8de3121c311861908c6128c25282ad0552023c35b828d09561bc415b822f00423a22378c4db0956121c0ff81f9019a008c0108d5d1d22110437746b788c618440ff81f90c460fe417186b7019a034c01784de8d6f0a3401086b19d123a940c18dce8d571aac7898ddf03063b4a355c40303f20ffc1fc81fd0d4e3b9c3c78dd71c7612e416588e113ce046457746a78d3637cc6e982c3096608ba34dc4b5030608bc1608ec68ceb008474a438380660e0a1b1c02314350bde1b182f68ce70c6c31f8706846b194411a45ff80e2035a2b9c31b057d104620885ff0edd05762b9815c8cbf019c03585a48c8f009409e46158c4e18b4358460b8c7e182a151c007060d))))) (q (q (q (ReplayFast.packedGroup 6 0x7e44ae8c03014a2c12021c3ff035a01f4021864301521204024867f056502a620684750ba901fe206861f03f6188c07b836d01121174200846f08ea083c6ed81ad0c66190c03e404983fe07e40fd80490f3602a45dd807f14fd02a605280a9164502ae3088619015616841b0859e817f0c841b491f4815707e40a340a7823a4902044c1ff03f60db405f809a810b07fc0fe84f48107353c25d8d7e8103152c6ba406383f207f4031404983fe07e402480810106021449080ab126d020e0ff81f903f6244c055890e810307e40fd8083014e0204529404980920204218404983fe07ec49f80851235010e20183ff07f2352c6d584411b5100ee047803b0ca204640448049085e1bc410580428093022408c803b011e184431184e10092069c08d80030ae6060a024c1190c22188c27080890076194404783ff0c3218a4315863d0e420acc0d3804882370464308862309c202240d3826d020209b408d80890076194404780430019060e136808900761944047861103f207ec30c859f0086064a08dc61103f207ec30c80090016103c2cf81928113046401d808f0c22188c1fc84df01120b9c08d82550469046e1fc86110c46046426f808905ce023c01d82470c3e117c08d807d0359046e30f808f0076091c311811908be184426f808903fe07ec6f18d4f1bd637cc6ef811b0d5a111415686ef12d62a8c0408d868237188c30f845f0c22137c6f18d4f1bd637cc6f78ddf088a1a82044c03b0ca2023c0ff81f907fe00b406780890309046601d80350ca2023c123828d03fe07ec1ff83f906760c3c11c82b70416082412a8297060a0c0c13680070eea0da402682b305ce175c04d84ab090e046476b8f251e3a3c8436d85da8233388433640f58d6e391a03ec11b088e3bba021c00900f900ee08c8043007600241ff916104da019c07a82b28087010c308862307f2189c31481830076002404783ff030b01b4032873704d901f603e863283070b8427086d28237111c77d84451ad1046601d8043051a000408d800703f207f408c813f030614c475c8ead1d8e3ad444382af0d6504660ff81f90c22188c26f83f905c6034c000811b03de06ac0c2811905820b147634119800207fc0fc81fd04e2279c4a78aef1002472420f84230872011408c805d1aad06161fc82e303f607f478984e9030a385a0f7c1ef1e0e1ab478941ef896a12ec79241ab87f20b8c308862309be07ec0fe8ed71dce3b4c70584b5055e0616540810713cd060e0fc81fd027a04fc1908531026e3b9c0758ed2826f251c08ed1b512e9046e0ff81f90c22188c26f83f905c6034c6e98df3026e375a03ec0090c220ffc30c85490d060acc024c65f025d00ee0fc81fd009200ec01580fd00c70cf409e403b80760fe41ff84031c0e007c758403b8092018c08d80030046047401d866d03f207ec0c883690af6023c14681ff04e6200440391b3242211b425580d3056e1cec110403b8236001401d826d0d0601f208ec04900460014001803b011e100c0fc81fb032609b434187210c8209942f1411b8086012401d808f080607fc0fc83ff07f2033406782b70d9a1b2c08d811d007a0da4390862b081e0ea40c182d905f617e20c1ce0b003e3b3a08ec6110c32060c08e85a0830707e40fd81910ba204762078720823701240ff81f9019a00ec06786cb0d9a002c3904063809207fc0fc8063056e0334011861480c7012475c8ed723e620048d98221047a386c0ff81fd002235c4011805a80a707e40fe91c92366108c112853109fd01260298de300923ae4160828d04e2014c6f180491d720b040218f070c22188c27083f905c200ec1ff8801239246cc4ba8221047a018c6b882491e3a05d4383406383fe07e40fe806300b610e401284211c8e046c08e899c80a7012402186110c4613841fc82e1011e014c0c184870c02361c00b8dc28307023c021803b07f20b84308862309c20124029828d0c3206142bd87b306d206ac13685a10d06060a0d5c1f903f64b6a0c2c28d03f207ec01e836904e6201c0c2810103250616908826d1b961a0c15e8de70307103c03ec6490e41014e0ff81fb03fa014c25a8eb50582060c489807d120d060e16084b503f207ec0fe81ab014e295403ec1071c2d014e1468183086209bc710822f08d206141cf83c505820aec4248eb5239201f40fc81fd0356107c6a281ff03f207bc0fe8439008a13dc6b080ed00c6014c10483f306962bfa137c43103fa07e40d5828d090e18040408d9d1b56251c1608801239246cc137443183f207ec54080a514b9060e0ff81fb03fa253c485891b0582100c1ff83f9020e381a024c0430c22188c27083f905c200ec20181ff03f207ec1ff81fd1dae1e3c7698dd7096a060c494890b0862026c24386e311c211a421c85310232212471d91b302820c84111823d0092018c6b2418383f20ffc0fe81ab030612d40ff81fb03fa026c24386e311c211a421c8045109235948d9805d00c6009411e8e3b0236088a27ac02500b910c61ff8183856619ec37c403b8086023c1468611080607fc0fd83ff0c460fe40fe84df05c6175c2d282ad00763b5c773878f1da6375c6d086ad05962a044a780db0102359421885790dc500ee04785a5055a1844311804309be175c1fc82e3051a07fc0fd803b030613d47898ec71be636ec25a82c10c09) (q (ReplayFast.packedGroup 6 0x3994040803b258103160448da5013601941b6803b1c22004400e8d6909da3a32050c0891b4a020c0e080459c22028c0ff81f903f60fe40fe8011003a35a4746926d048e3b3c1708eb105822954083899c8067022404d8da500660284022803b011f020c0ff81fb25820db47328065011d00ee0dc803a814318640198da50a0a18440fc81fb0b42167c0338426808b141408540339b4a103403580331bb6011400680a10d1a0312022cda502121414022810b83f607e453081fd135e187c30c8e110a5e042c59940458066376c04181c102023992019c109007a103428280830066187c30881ff03f2188c0fe81771dde154429d897b148a2cd408b8c690602477c6b4845d008a332a084c40d0212376c0e191df027d0426035836d051a026c23a849d018a04247678695023a04fe6b480111c2104760ff81fd048e016c7588119847a4972084c1ff03f603de9368e8d003a3842062c40d03fe07ec050926d1d1a004c2d58d688143028c035836d051a026c24e8505010600cc30f861103f20fe40fe8ecf0d2a38440088d69048e00a475882e11dde1544160853b026e2bc408b89ea813707fc0fd80a1013603140ad8da4818b0284044409b8142026c05440a1803603dc062809b83fe07ec050809b00d200ea07bc01b03fe07ec0ad80c481eb18ec0eb40c5803e362a055c071085502a60448da4811f07046ed4089802e3842041c033011e391c041848703fe07ec71f848b0912364472680a1055a0222047c033011e020c24381ff03f6056a040c1030101020e019808f006602a4723806b1c7e020c0108e34810b021430040a983fe07ec23180ab007603dc07a80a10236031408e86830cfa0db403280a90e8e1d1401e40c581ea00cc0558e3b08c600ec0ff81fb02120db496080651c62371c062846910a2202432480331b8e18440fc81fb0c46394427282c515de2a040b28274821300ec08c8108823b188c30c83270c65046e004836c823301941b640f581ea118c055803b03fe00cc08c893d1b2207ec1bc41198c46186425240f5806636440558e3b08c600ec07a40f7815603dc019812f0b6103de055846304da00cc30881f903f618642bd859f08d6040c428880901ee064432f808e81ef00cc136803b1c760da40c7827306da364407ac28f1c6a18fc39140db88161a1c6d340c5806612d425c8e430c963942055c033015638d40108e3e815700cc0ff81fb24da023e0478d90815300cc7268e471b8e38ec308862307f2394407a84e505ce12e4162884e814b18d456c408f802e37ea040c1f903f60202044c2a9011d02161b5836c810707fc0fd926d011102062cc8075032501fe0ff86a880f71a2c031c40b0a21014e1c8830880930e448fa403381fa00cc0fc81fd067a050432383090722012404086ed1b0501260fc81470066100c0ff81fb07fe0fe4024800f002627ec9368e9a80930cf401980fd06120e440ff81fb0dda003c0098dbf24da3aa2021c4b90ef900ce01980fd0002018a019c1a1009200cc01d80fd008600f41b481fd067a018c1c1802b06da361c6d58d9d1b5e014c6d0404981fa01240158062809301ec04180330076010c01e836903fe188c30c83f9094a06841708085014a012425580ab01523b5c75c8d7100fe3a52054c48b015102ae0ff8ecf1d6235a4746807f858201fa054c40304c207fc0548e851aba3a2416080db129902a620181ff07fe0fe4054878f1aca090c06d893281530a3c71040a58806098430c862300f6129401d8d4f1b9e374c6eb8de31bb60a3c121848b1691021604180851b9e00846ed408583fa07e401980fd004a04fc1fc81a105c21864311807b094a00ec308804909c2109404240838636015203ec6410fe5014e25a82c12482014c4004033808600f4308840303f207ec1ff862307f2103404181a101fa02ac0008033004a064c1cb86890906121427380c504ca178c30f80ab0066188c012840d01060004021803d07f20ffc0fc81fb01fa064c1cb86890906121430884e7018a117c20181a104ca0b8403e80f7014a02a42dc8ec0814b07e40fd8ad114da2e1405281671b9503de2b88d68814b07fc0fc8b5315a2029449840c58a2a03dc06286950ba903de28a82c8815703f403140a98486092474f408383fe07e41fc802b00e20f9c06784d503420b8a021c1ff03f20fe40d080ab008600ac03883e704ba033a021c1f903fa010c298833d028101fe06d828f126d010e1fc81a105c202ac07e81f903fa02a41908141027a191c2a78055000201fc0218d9d001e3582021c1a1015607f40fc80fd01520c8432381410a9e04f402a83f905c2000403f811906120da40218d651ada046c21184ab01ee020a08dc839238e4902021c1a1015607f430f81f901fa02a419086470282153c09e805507f20b84000807f023207fc311811b1da636ac16080db008611744a5404387f20b84021411b834202ac0fe81f901fa02a419086470282153c09e805507f20b84000807f0232046c21080438872010a08dc0fd064207f40fc830906d202ac1fc81a105c201540a0854f0c8e04f4000807f001e20e48e392411b4102a61fc81a105c202ac07e81f903fa0cf402a80630706191c000807f015204666c3800f1a9d03de34286f88153187c311845d07f20b840548043800201fc206804300fa11ec2ab40a983fe) (ReplayFast.packedGroup 6 0x202424a814b20da12342378369246e05cc15b87dd1fd9052e0bf8101208e1b8405c90830c4e000c1878247056e09d4138814b051a3fb44a881f182fe189c001800706b6083482d801903e212847d083b707c512560bf8105020202e4841800306760c04836846f091b10bc112446f8c5211ba1a8c00706a1122e80482d52225117e31b845e89070da42bd82f488f7000c00380ef07e60f6e1ed80cc88eb446c06a911288bf05fc844801d08bd11be2db870505e9117e31f911681530cc405443338c7e0cca1d9d01d07664612199c17f21ae44042378469000e000c0bf80b92222035416a808d0956446c80482c508be0dc488e83330772270a237c17f000e000c05c911101aa446c16a9009058a0234255846f223a0dc422f846888df001c0bf80030172444406a82d5011a12ac0bf911b20120b14314846f08be0da43ab446f82fe11a607e90b4871705fc16a808d0956117c880900907c2040486b861d242a0f042bd85830716447222fc17f201226540e0810121ad02363138003086618a43138003000e05b4242808d09011176001800702da1c7c1d3442b88ba10ac80a445d8a3a0b04162914e85db163403f413587be04d2145c123249e0892047c06505160bb4047426d84da0c1a210c43f0fce281c21044558c6e1d92068c68701a1046e31f811a85f718ac17d44538bce157213bc63704ed05ee07e817a835700840d54165820205920bbc00b02ed0e9620683a4889318dc3ad405b81fa016a21ac64f08a50ee60148434875b1c9431b870107721d6a1a0c71b0e260eb41a085f10ad601fa223c6ed211d110e376902088831bb47fd443d8dda42aa218c01d0da910ae215901e885f4234161907488570b0c80b441d819e137420e44298e520142212c3df0e351076265807e88070f643a7433f86f23e3c1228f80866717ac2c884c100fd069619e854b03490afe15f833b0ca20cca0d2c26b02a61bdc38a40498092049c0d2428980e60e3c0fc828886630cfc198805088030c5418c80508693166c50988b107261bf43a8417186920dc40b8415d86be05721ffc6ed21850fee18a83f9865e0c12143c589136a43ca068c2d700de0a1c02280d087e7008c03280ef0ab10fbe1ee822705c50a8e1c882a30b790f5655791b513150f168da9224875720043c683a98e7a1b221d3c0cf07aa03421cfc2c51316274c4ef438d86760e621c1d11507031bb488e43799ee6445c12490f286db16d42ad887b10ae10a21b5d0f321f610fc87a43539f8a1bb47de434b820200021a0c60d0c3615420ffc1ff22c10ce620780e486670c9c8fa432b8c822872193c23b06b6070a136c26d06090bc619d834481d3157c07441a18c9e0682065c5f301960bc217dc0b90019063626b818c85930edc1c642bb8d061ba436c42b3860e0c141b48321014d07c601681f100a10abe01681f0855b12ec246429f80b2000207dc29f01f50a5e082800081f703ec02c8296853f041414bc0010755066e033819a851f0a3c00f801b002a3d1a147c28f097e3d6a147c01700223d2a07dc01f0d3d020e03281dd01f6014404189a084f30f6404440f980d603e213bc7250eb6172c381426f80d603da136c3d7042e08541ab808884c3190c20e41eb8c9207aa12ec39104af0c1c12b830884b7146428b858d0a7e01fa12bc35504f20fec02042478ca60d02117c07701ed072e0c981cb0331086e24486e2841f165c28c420b8c520bec1f741ff83fe0c12104c33d00aa07fe37a836683fb11e4095804e828f03f40bd8139028d07ee19c830e83f30404183829b008107be0398345024e07da0f6c35700a107ae34186d0830b1a240c241d7800a00243e3400180022c6a0e9c36500a1072e1ed81ec808b140402241c984760d6c18481c3875e0f6402841b9866602220d6c4b3058648da0d5c01500363d220d0c54d02d906467ba85551ee5063e7b086ed1ecd0636263807e830b16442414171900e1f440b8418386ca1c0a0bdc1470a96016c0c6847882ef02e43194167844a493c0924165871e0c2207fc25700a1017e22a802900bd024607f80910dd6033a0adc689010d05669198220829f13f40d3414186120c141a783af00a1000600081ca827f000429a412f8002198a095c00103a5049e0008352823b0004224411b8002096a08bc001074d042e000817a8213000410d40ff8002132207cc001070103de000815881c700040f540d580020a7a062c001087902a6000814e81430004071409b8002110a04ac00101a902460008494811f0004310408d8002049a044c00104ed021600081c8808300040204083800204aa03fc00101210146000805080b70cf4184404780e20232022c09501f100f6000864f0b8214bc2a3865d0a3e05b2019c4b311990006000809b00660dac3118619007a1514254403d8002026c24e80ff006500ee31a867f081a0a72000c0010d6200ca000c6190c46026c2528033010a01a4033861f03fe07f4000805d06d6046c25185530cfa01fc22d805b008e100c19582628067026c31186190066129401d836d011e01940228dda806707fc0fd803301ee02a2019c0a91d9e00cc2bd803d06d2026c04181f903f601ac24e812f0cea1a5424284ab084e399470880111ad2091c2768eb11bb60b0453840818a6211e2019c0891b4a00cc77b809b03fe07ec0628ddb0142))) (q (ReplayFast.packedGroup 6 0xc3c08886ed056e3e54178830d023a3db47c5845d073a3d4a180c2351f121b6c32986ed1f2a0bc419d81211eda0c3c18682b71f16096e36385130ef908d636d853b04b6124444e8835056e21f411a8651067608f41e5866084b712cc25d8f8b1ea6103401686ed1f2a1a24328833b02fe18ca0c1c05903061bb47ca418386020bfc94f837f0ca202140058003047218cc02887470305095e12d85930a31031e1ec82e28173131405c40bd820a095a02ec0bd018e0172219c29124b9101e1b880b7100a05ca1f5c53b0d5d0de691a880904190cfe342855684971bb48b24243867e0de4121824b22990ece00d801f1f4d0e9e18483af06090e7e267864b0d0a1b3a1b3c0210e650d36342834c85db164c176435b86b600640078f7286b73edc0098f4a8667008400a8f788487090c1bc425f8522255410341c58e56097c0e242638ed61c0a04ac35708960f741f7826305d201bc04a41e3870a014206bc0710156011c26a85c30f56035c0f185a2864b03f412e42d583820b040b34299820a3f643768fe080830b4c02081c30531081e1488206857b143c2b0428b80ee07f2138c2710bd909ce013833b02fd09c601085a8841b49043d08974839312ec3fd86e683530c9456241a1840e225c139417f810a189c0b7c1c90609035e01580d682930d740e140d38ad21542022c077008e02ac26a819505ae06a41f6804501a5050620689a48243189c19d8035010a05041ad8304821f458406ac6f50e25023e0478643222d02e6269807e811f190c04740a38292057a047c059020a44d2042c10501460e9c047801d010a0d9a051c08f02fe02e400e839f011e0074080817f0c4a023c00e846301461144080856f010a05fc31380030b020b5437681c1051603540b7846f06d20c0438d81730a621f2c286928b021e04820b7c63f223903562c0800310ba217c9458539043e0354461877c82db005c7ec40d583820484083816e811b1bb48694085814611440bf8629000e068406a857d020204142ef85e921d60704046808502d902360518451020206840bf810521d6177c31d857d01aa02348a582cb076505b6106840681ab068406a408d8342028c228817f0c4e000c25584b902da02342a39178841b12ac25c808d22f1021615b82c5010a457a0d0c2bd041a117c1d380a308a205fc3148007020209c43128697034243943768085059a43bc20086fa84e308341d380a308a205fc25584b9011a43a2106c45f014611440b182bd074e05fc314800704e203f4106808d0956182c2df81c1080e0adc199420d84e20af4051845102fe189c001860b041a0fac1ce4333810a0cca1cec4b90086144c4ef42bd857a18fc14342bd88be028c228839d0596023c08080fd074e1aec0bf86270006007430585bf0db60af40e082e5080e12ac0b681e715e90e76047810102fe007431240a38c7e028c13889c2851718fc88d40a384e205fc08286030146189c00186ed0c7e447419d82af0472100407f837f0605028e13880a302fe18fc87940a385160804051817f07c10a2e14580a384e205fc30580a302fe040431240a381460b560bf85dc8147117c0478655022a058c051817f0172189c00b863f22223edc376911d086a031416a91010956136c3be911b10921b6c161878d0d8d0b56001843302da11741f2856908c1028e1ce808f014618fc00e82d4873b05fc05c839f011e0804051839d086111ce0098f6a88a305fc31f827120110e2e00c8f9885ab05fc24542bd811e05fc0e0801d057a118c04684ab0c7e0e2c21882d506d20dcc22f840722310af631f808f003a07040bf91130b020a5415e43a782fe02e4138839f8c7e444215ec2bd06cf05fc31f82d58006001c23a42bd820a04040bf800308c61bb431f911b223a0e44237428b820a05fc3014271803a023a106c63f22250686148839e81ab05fc05c80d4829703f4863412f81fa431206ac10522e5023e0bf80b90006001c84186e10202411c0479085011a035416a84ab211a3fb40e0812f20da0cec18782b7016217dc44c8563061e0adc84689df0d3104be16580b1064617dc3f888990ac6277c595908b0c7a416a047c17f0dba111c0bf86270006001c0a59075082e0e442de808f20da0cec166812f0605023e0bf80030172420c080810508c6052c83a839108de423482386e10ac618ec31f86172116416c39880191fda023c7d0414b82fe040423181050172420c314800302960c840d0906d041a4234237836709e20e24214420d8ac618ec31f908b20b607c614291b50ee506860a5832102fe040482386dd0b021b8405c9083009a091c187908d056e068434d9237051a0da418181f11fda070414a41a182fe040407e80b92106189c0018007095612e4219816d03423fb4335854104e1052e0bf810101fa02e484186270006001c0a584ab086605b40d08541041a013419d8247211a19ac25c8fed04e30e9c02b8460841b000c0bf80b92106189c0a584ab02da14c41348101208e1b742c08463020a1b847078e1320da0834237908d091a10bc25b84af0fea0a2c9088863057a14342da855f08a10836001817f0172420c313816d0a6206841348101208e03f4370800706d20e2435e84731fda035c0d382e2829709a40bf8101208e1b742c08463020a1b8405c90830c52189c001877d1092213442891b30f9e) (q (ReplayFast.packedGroup 6 0x42d406185bd04a614ec88c82b72236004436d8f73053a22720b3c25d2201043e1c580f5807e021c20680f5021e00547bc83d323bd043e1b380f5807e021c206805901ea477c4e140f580b200fc1b181aa807f00fc04382d0807f03d413a8185010e0ab488a8087081a043c88082c1087600fc07e90b50a76070424284bb08ca1134193403f821e021c880840d090a0b04043872f097600fc17481f302fe490c20f90b5083613040c8410f80d6021c344840d0186097419285bd011e42d415b91190a7607040b382930642043a156c0f504ea061404382d5055a441c1e982c1010e0b5489a843f00d610341e09139066617f485d81c1033a12ac0d342ad84ea03d4043818505aa44d421f806b0186131c2de9137056e0ab4324913885ab021c206805904ba134c00a84d705aa13041888f7c85ab021c02c825d09a6005426b82c1081a136429d82d506420c241828369085e48e433744d9810e0ff226bc3c105d242f42608f7a89a7007c82c448d802a3d4213ac185010e123489091150666007c4358274891b021c2699111091a021c13a89c289a7016400f84d304ea03ea269c08720b91236042848c894f193c263448d861a193c888429389760a4a242c10f06420cf485a853b05a9114e349819c889b196c0ce443b810e445a087d11b22c2043c0428304885f043c89e43f58a7607042c543d580363e5a1e0c48f248607ca01fc2c1097607cc92185f70846107c05780b10a6600fc27b844d10824a9422986c906f2226a047c08f02ed06160c2838b810e1872106cfb9002e41720c2c0870b9d038e3fa820c817301ac34480b9090212142ca80e2817301ac26980b901c60612043c38b010e12fa1c5c15b010e008413784a685d30b040f984bb0bee2b1214ec4ab01b107460e886648487477c7ad408782b60ba4062815b05d2030c03580870d1210341218021003a3fb484581c1098e16f431382b7053a192484487532119090e010801d04850dce00e9074862308248b042e9803a0ba206cc40d01b2477a174c0f505d2056c0358087081a008483a9089048a0c4429d80131eb6008c17d9161085e42340ac844f095628e48454311a3ca40c2174c08701ea0ba400e853b00423fb483a9089058209140ac83270956069c84642e9803a056c035840d004240c42fe84a0841b201c106424389421b842609030845f004c7a641f3900e1fd416183c12355043e324810e83ab00841c5415b8042176207cc649091903d620681f2810f03d404384a081eb03d41fa81d4810f021c1d083b901f1021e1d08689010e08641d0839f05d203d61d082190d12056c07c8021002608bc1dc831101ea10ec24e82431f0a113c7c84311873e3e4a07ac3a102b603e40108013045e0ee426c821904863d4c22783d51f220a3424e80f4810f193c043422f8c8a0c420adc3a109ae056c107802100320c441b98f99045e0c3226cc0131f09135e32783a0899f00841b9c0191fb5030e061849d06e60aa43a486b4899313540d34311881a0c42263c30d010a0972201c02100323f521fac05904b90ba603b8689082e16f417483f508061d9c15a43a1804213320eac1d50c9e0e8225fc02107c10e8627781d50b2e1a2423c804f0e1e09ac37e874c84eb00a40a041d5881a1a243d284bf03aa13bc344840d0c6609d404284c700d609741d080131f0d131e042825d00323f4a13ac15b081a131c811827505222a1c81244c78032131c03583a10a49131e7f2822f848a0064219827083ab165c186808501be0752107c02100323f3a0eac30d010a08bc137820f03aa00647e841d5810a1bfc0ea44c1804a050225fc4c1073e12fc262c021230d1306277830d010a09bc26080191fc513062cb830d010a083c344840d0a6e148225fc597061a021406f43ed80de0b5c1f644b788020c0a257c0690f4512a6034922882a7054c254804e874302141d044a98a6215ec90241218b821d42088c121022105be0b78005253112968d889bb08d90d1e19d805284b309641a344a382ee084a24ac06f024f049c029448da3664724341822304420c8415b85f90ada1b62245c445110d02b625980ad20d5120e00e904c88eb01a406e43c186d247b21cdc06907820e6c02843c5878a0fa2230c20b060d0f160108256865715ec29040ad858612cc0564275878a0a12073c6350656039c25582b7015a20044248275090611b222fc2c1246d1146875802121b1084e1098052889f0b0c2fd91b509b1029620780a487570b0c25983ab0e7e1d0c364851308d90eae25982c3035a0eac13a444b80d217f2222c57b0101084e109800b24f9084e10981278722049c18343cb88020c1a193c4bb05960562180c2cb05590636014807f031a113c4ff42bf887e086a118c5310e3a08c41154257a082007c86b42558ca205be19d816e83c3143c1e340cf83c2033a11cc57700fd08d69198222830714ac12b412b8a3204ac28d417f888a469436b411da0f6007488340c186760bc4018804d1eda3dac7c980c1000600d401683091f123d4c1b48391058e3e12060c04d1f2600c47b5833b0ca208ec11c817f057e0adc11e8f8d01820c24181800b0eea0c2c93e8f911f0a047412f8f8f04aa3dca060c33b0ca2060c193830480630cec328803101820c9c452411d8caa045411a8f890ca600d418084ab045210dc281833b0242) (ReplayFast.packedGroup 6 0x4222038c07100da020e042800b000e020c0214071811601b402280710132056400e875501ce037a038c06d008a026402c800b025e052c03e89e503e201c4372407d810a01f204cc01d0b75022e051806c810749f42de82d3082e0e44062857508020ad4181870b04c501b605d804301560914041802100320074009806d0a760264458834507260c2c190808b046a09343fa87ed096212b43dd921110c61fa40918125023e06fc28380f30af6081c235850d0b6a0db41f880e8813302ec041806d0a7602ac00e80190042010c1e28581240a05fc7d084a100ca09140778099211a0a3407c87eb10020682073c28522b604ea05dc01d0176008481840bb86c2008425083c500da020c00c80ab0086008400e824502b603b47d0806501de423404c805b01f20a341b489f0815701140108496810700fc352406d8086008400c801d0175011603684bf00da02140058405030a01b4005818b00b202ac073853b031a007484680450105063602c916302021e441e2418580da0164266801d002606ec7ad415982020f12073c0590d7102ae036803f0156007436140ab80da028e02c803f0d45020e16184b302b101b60558349008602ac00e8019004212848438fa101760d14041806d064240c411e82230a761fd412687bb0872028c091406d804601b205dc0e72105020e1a288b106aa0cd4041818480db0794077834511620d541c9802300da10541e4845908ae07743da81d70176109a0c2c393116201b40ee81bd076e109a055c0210942008400e8019008602ac261840f23be3e820b9c1731419060625981f324864844252409981320b2404e40ab8302007400c802104d2141401f83c50086421405584a11f42019436f80ef030a1152073c3cf1f4102ae055908301da423432080e6830b0c641b7809c8303010c0bfc02102b7007424a9074815b0084047c0191fb1010e00e80211fda010c1e2808f02b60d1419082c1015a0074010908a82b7010c1e280f383de034600e802120e902b6148896e811f010c1e283930ae9017e321808e80930b0c11240438092041402f8049007e1a940568085001600740218ff31fea1604068853b240a45847fc40d181be001c09d884923662cac14282b70b7a0342021c01d010a002c02185f5214609140799161214d010e00e858100860fac06f40ad815a0074010804900be02147fa82451fde056c29e8ff882b73fbc042864f029a1dd480b844f1fed02b600e803f0092017c3528085015a428c2fa824501e6429c29e909281e712e416581a9155d02b600e803f00921a94042800b008602b412280f322c2193c0a6877520fe10cc856414d810a002c39c40f3810a002c8b09094815b00fc3528043004202b2068c0fd1ffd02b602480850016458402f918c80fb192c3b8405f80920414024803f00be03440798021203a00742c08085001602b403e8ff8815b0214005864324fa02b47f5413b89661df2079c0d1003a3fc206fc085001645840a640d1810a002c07e807d0042007406886dd003a160402183eb2079034684f86c3039e12ec079405f85fa012401f805f00420214005807d003a0f84021908c80bf1a8c0058059232a012c322813b232d012617e852300be0344024806902b5034606f805f007e0074010908520ea0344071857b24861a7428d40df8742017c01ec02901be151c1dc803d0a2d03b625980ed03e505ce90881f280bf017c17e416780423fb2047c72504c219dc389405f898600fc047805e81a312d416080d081e70b2c56291670921023e00c8021011e049c1c880691fae16041f5805b1f61034634d846d040a21248d98852811f007401086a5096a160483a8063a40e038a02fc05f0c92018c1c8805308c2084a031c05f00c6023c2c08649003a008410c83a1081614f40ff82bb041612ac183836908be41d2047c0130042058c01f917b22e23e2c8ae82450a7a060401483b905820884864846f0b6e1fd41b4818d0fa21da4195817280c71a0c03183a080bf017c01f808f00860074057c0212119023e00c802101e6023c010917b22fe45740f8917c811f0084047405f8032008402f8043015e463c0689163024e01a47ef40d18b02004c01082c105221a6c255917502d63e4a02fc019004200fc068917d00be4574079c12700d23f5a02fc02122e2004c00c802122fe3f5c7c5844f047a017a076d2110ef9023e0479170815f02ac8ba40438b02004c00c8043059612e413f88490382071c8eb91b30f1a02bc557921f0d8e13e4120823f01da0ca43d340d1815645c2061c321044a0adc0f5405f82d6080c02f85ef01e61392055c40b01a1023e20580718c9e2a1a01fc03f00e2165c344806b03f9021e03a85090036435a038c0870d8900fe01f80870156023c03890d8807f021c055803f01ea4362043c15b00d6021c344859703f9021e04380ab01ea120a055c0f50186095c061802107d1011611e81b28057011401580aa80e304042ce81d900e210341c984fb0685043e25d89a901c503d62ce868907261d5a068c6450275030e282808e8157135406880aa81730f54804408f810e03d488a80f504ea00fc043868902c6043c05c86130186059c07e808f20b642d429d80111ee6065c06c849d0956135488c911b0db60e8a0b3c03f021e10348ef80871385030e038868902ce03f4047910120b6)))) (q (q (ReplayFast.packedGroup 6 0x118c1a483c5030202fc09c81530836138c0e782c7038203ec1b4819d15de009c8fa89c108720fbc0ae8060817f42d4879900901920b1a05cd1d7082603d2043c07500d60124043817b050e02fc222810e810f020408689c51ee5020608680fa80eb01ac0248253081e06040cb802d23aa03a2035c081048603b40408049003605cc035826f05de03dc04380b91f5e14c40e084bb058a45ac211406b82e603ec00f840f07a20b1403a81cf00d604ac29884790af6101c820412b83920dc4095406b840e437403582e90f4643fa03ac40f00ea16643d184790a62043c143417386c614a2095c10f021a4352064c36901910206024911301da14a41b19009021a43cc120810f0b320202076c1a50093075404580ed0a520124051c4d3220101260b9812b096604340e786ed092220fc00f8791246a0f1405183450642012482b412b82e606ac29d841b021a029c00f905f0dda19541b18643025600fc39a830c825704ac87f41aba1720434859803f03b505ce85a853b02e6444c3769205236244742c0883f21ae48d41a28321009204348794173a16a14ec08690f3021e06aa07ac849141903b629480ed220e445401890f901ea44ac25981f302e6490c209841e81eb13041b340ed834203d401881ad078a03b414341ad81ea00c40d6836104131bb405141ada1e644541b0805b223a0da42bf81ac83e307c488941fd8a6209820fac02d04a9076e37690be81eb106c01880f5014d060e2c083ea82f740141d59012817f12cc2368849236606b405f80488257043c809410d804e095207ac6430e4a08b2053c1db014e447c87a803f225203d4376912081eb041407c820c814f076c35f810d014e03d402c90f281eb0434053840d0dda43fc1d280f504ba08240ff84c921aa42cc19080df07ea4012086c17b014d03e6342806b042204ac0c182ec814f029c4e49116814f0a1c08685290116041405380f90357103480491df0c3903e608283630355029e082868503ea068407182b324861f34053843f0842107c24384ab090201ac00f801b24d1029e08282b3007e03e488e8371014e19241d2832101a907d61d28225029606a207cc0f9074907961999114821b1a1410291150d0a081408641db806e1afa0e5c0171f7500de143803702f71bb401f80e7a23a028e00f9068812f1bb4894409183b64472027c6ed221d00de143803703ca013c88f912d2262024480691130206103c00a823f1eed024608184bb0596444c21f848f129220fc1bc832102ca4412027c037050e07940fa9123224e013c8888015012e3dd2027c1030b32039c88182c300ea07f433f91250b5e05ec02784790ace402c05181cb06f20acc03f889b012212644ef84ab078507d62cc84790a6201d40fe80e70206095c0fa913d2022043c88441f585a207d488d910d044208aa0fac10f200e44040fa843f0601095e294810304a7103c8ef81a883cb44848959135227204040f2900f09760b2c88a843f091e252441f832106f2059488341e5a22a0ccc88a840d0202008c0f28732806f00dc35f4243803e417a11fd1df0cb100de204808b050e00dc0828227828206a2110d24301c500de0828221044e00dc7bd90db227a404401284bb059642f405e82e9221100de0ea8037004a08fc120c10521ae42d480482e909760b2c05e9100847f00dc01281ab003e10fc25d82cb08a508d625d82a4817b02f407383690af64852113c039006f051c01b4225865e0c541354221804614a2101c58721e502ee10182b90e1a02ea109c0650b86171c37940ff866203fc12340bb8c6e02ea107c42524f1081e88e801b1f8908162cc807503f9080633f8a2083e300547bb41eb8cb23f5c00c911283c340fc00e90be807b00f408280010a5107660e0858504fd071e1b8908e834306840e3403d820a00f20ebc0171f8d073e0e7802107f9075688d801f20cd073e25e90b4838f0dcc88041bd88e6233a0d9d11d00263e520d5c021003e3f9a059c4ab016506a620c843102463e820d0c02109a5065e4a981968173075405c401180223d4400e8f4e8023004c0088fe6832f27548794191856e06362c284068317099410a4185a2b6487a0bfd23502df12e4428889b07520baa0b1c2c50529056e34380aa814718240514159841e16ca0a5c085073504be34584a2824b19440b74095844e0252084c0850211029632180a4824700842e7411f8b82078207cc63f0d8103ce348827081d306ac1ad40e78d1a0a2a048c3b70799010e1008042805f00bc04840df8c920aea062c6390e8102ee32282588157059414483dd0925028e082858f009e17340e540999ef2003c7de408b821a4452038c04300e200fc8958059222501c602180710107181c02c846880e3021404180710a7a0564021808b0132058c02c8115010a010c0a6864f0eea1b14880911905861b6c3989009086a0f94255825a8133010c4e14083808601c402c846900e2020c0ac80430b02021400591610a764814045c0592235020e021840880e3010c216406da3660a12022c08500164582021c043008a12fa021c04300da008400c801d0026103c1218fa080db130c022c06d02b20114038808b00da007429d8581240a028a022c06d010601b4022801d0132028e02c808500164584846409980b20214841864f0eea41d40f8908a808b01b4022801d00b2) (q (ReplayFast.packedGroup 6 0x14a2056c071004e0304040806b08360f4c0564081820a0202060c101010101c60138070817f04342464071817e01c406440bf809a01c41c040ad86760e9c1848829009a00c432883970e26158416d856b0aa217bc2e9407180b20202013c027020a04342914035806a044412a867b0096465a013c021004e13ac0868524804f009c03880ad203602fc075901e817f00c4800853b0dda02fc81082f1200502b6056804d01d902b6018802700e2007405686a501821b8408681bc8183060c376875d021a06ca056c013003a0bc406083c5021a423437087910d49009e06a84eb0a4a009c05640d580260354076c01d088d035632880ed018101c600e908300e200740268077888e421a038c0d5006a194c00e807702220cec12a83d1034240c4846830f048e0b9c08082c5047a0d3c1f4830303820c2c12f908b0cfa01c42e281630d4903b6139830c81d7013422140e7a4fa021409340d586760c3c08882cd050212da03bc0fd00ed02de3928701075a1042058c0152201025e88b801b1f7d021e008906680f7103c3d240578022449a01bc019045d00be04b802e806700dc881402f831207d4019849f0ca600bc01981f5020203f4329800709a2015a023c011227100ce1c68087023a021c03d804703ea04041e280b109de00b4328833b04760adc05b88072422149c01984c4808f07d4043804700f60404016801d00260abc328833b00323d84200823b06060be47d380ef04f20d42058c01d2151021e0c48087093e194c0fa80b1005f044419d868f0e261c6c157833b048e0d94028856b01fa0bdc187843503d2194c04280070e4a10040be876d04ce09e435a87090b9200ba064c011223502c605880870ca607d400384d101fa015e02b845c816304040fa4087871a1bb404380b1003a425a058c6ed071a03540fa80b10192040407e83c5003a07843c890b081ab0e3404340c9a266007485040b183ea011c04386ed00b2126a048c019003a3eb2023c02d05ba19341cc804709aa1a142ff818704fa04d203dc037224101c620682008093047c1304011802200f435d80490811004604586bb013e02c405c807b03de0f1404880e70816004401480710b0203248048059039a0f52038c6bb013e00a405880b901aa0244205905f225a01c40e681ca80231aec04f80b1017207bc06a83c50122039c0f8858101d20044034827f024e070407e88ce81cf053424a40d58d7602c405c84a7013d032613f81c10d8a112c0e740bb8dda081a058c08b0342032406a80910d7e02ec07380b107a1039e35d809f0176024406480d50a521afc80480eb00e2039a058c0590162048a073c0b10d8902ee04886bb013e0324294840b01ce03ac02c80ba81d706ec88b40e780e202ee8ef86c481231aec04f80c901aa14a40738091050e193c01480bb0676044412a82f1047619f402c83c5056e4464804839d222d039e143833b055e119c07f4091805243dc0489112816312e416180e300c617dc2bd858101620f140df839303350356064803f050e1aec04f80c90d120442064c08b01731bb4073407783f62b24173405789a208a419d824700ae467c3928076813f01ac204409786760abc328840106060dfc2148712804f009c0a0409180b20952043c06b012e4482029c073007a014a03bc229072a10da035c1d5009300dc082804900d6049c03481a880d701ac0648037009201dc04f8091078a021c14383d103b2073a043c4b3202643fc88e8087217d024603b815302ca0c84055862d03ee0a1c1e880eb0dee488203bc153020a103c03b8091078a038429882bd08f10246082840f00e6035203bc207095e0242035c0370092106c03580a701721afa035c105081e01ac889807701ab1e8c29440c9809200dc2078105026214a205cc037081e04b4024409f834a00da043c2cb046a02e4562406b81f6009c0e681330cb1014e34681030b32067c32b82f309cd00de024803700a644e402c801b1f8601a4093874a80a700dc03580530092021c89584b3006e027c89d80c9078a038401985311092472420f843f04c244d2064c09f227602ac0b28321067643e400a8f7906ce478480782cb02fe487a04fc12700d20d9a029c087006e012404f812703de014c03483c50a7602fc32c409f8192021c01b809f078a1bb485f87912265027e02480ab02ca1a0419080d50dda42fc89991410a76124410e8839037e087c04f857b046503562598376819300dc024811500a60822043c0490d1a118c206841b00ea049419d865101aa0c1201bd11b00920324003911508d214ec08090d7017e444c01b90090976124441c8323158a1bb415b85bd223900de0248087006d032602491150192444c076900901ea1bb40c1911d03de435a07ac053070103b624a838081934454024825d070100de024868d08c6103420d8557006d021e34681a280a709740f783c500a60c8424a8347067a42e47fe90b3030a04ea03ac557014d012602481050092021c024807500d60214005911508d2040429d90d7017e444c01f8689253243ca05fc581240901d6024810500e9021e88d8059227101d6024838300d701641e9404980920752030c37900c620fc24540498342012420d806b08c612cc03a84e301da021c1a483c5027206041e882c500c20b941ba90b280c30124035807501da021c1e882c50966) (ReplayFast.packedGroup 6 0xf3c02680610245013603080c8809700ec018806b00b2018401a83cf00c200d401e804b009901ae018803b00c21bb488e80350097136c0d3403b80c200c401e80470062018401a864b007a102c88a81af226e012c1e7806106cd00c601d803100420184204403b8062008401d404580360d4a01dc03100760112026c07106cd0116026806100d600d402285290112048a026c061003e1d8c830403b8062018401a840f020a048c8ef80fa806302740188061099a00d2018c09d006203dc026803b00c203c401a405f81da130a01dc67f00c200d4102803b092e010c0308245003a0fa40e392d8809b103403080350086017c026833f00f64644376918480f7010c03080e301da0f8202fc2c100c200d4082807b069a038c8c784bb00bd038e00980e30bee0a4409b801d058201841138f5b211a009425d810f0ce2073a03dc10501c617dc1608061006a01ec072918b231a051c14884bb021e4334338813681cb091400e8433211501ee08280610d0a0814072824501f201ea072c04308664b648c8837121d901360268043003a42bc37690a4809b010c2198245003a10f4851403180c2027401a80430062041408080fd0b8a130c22182c101ca010c376918107d6434a018c03100c21a8c01a403180c200d407b84cd0062010c00e84c3009a423a07bc06107a1031e2208ff2809b12d4026409d818e03c404e80c700c2027c0309115008a0e0204ec0c701e2027207ac0b50426019c2cf40f1898603a602180ec815b010c24d40718dda01c204ec0c70182018488a80c50dda4474044c0ad01de01941fd83cb06fe0e4c044809c81ab008c03f80f10839033e03080e8818f030420780c5020a477a062c0610a51030603081a880cf019c077802309ba033a04bc06507c50186030809706361d9c4d3857507120dfc0e985e2812f018404b868b0722030418d88e705460f740f685e281830c5c1508668812f025c14b807d863618e423e844904ee190c03e8537078e11fa056c38901e9025e0568061052e025a056c061063618fc14b82190137178c0c5832f06ca19cc4d38769078e1c5204bc31b012e18fc08d8103042e0b3c04481b1134e1c9c090852e812f0e2419b830280fb002c136406180c201f418d863f0206085c150823700a101f618d80610c7e1d641474073871e0404039819880c30004030829700fa016404d407d80c20a5c03b40618c7e0c6c04b8169042e04a42f180ad012e05a4030863f0636085c09485e305560e940e9807d0002016407e834b04320cdc4738369018e0b6423d842a815b0d9410c80c504c9025e2d686ed00fb018406a8169063618fc10b81290bc60d9410c80f7052e178c31f831b042e0aac0e9813f028203f41a583a5066e239c1b483d905b211ec04b406180fa0a7c03e8061052e026e00f907a80fb0a5c03080778496457a030c29700c201dc03e829f213101f6030801f00ef0a5c8bc86ed2301018603e8077053e01dc14b90a901aa05a403084892149018618d863f0002085c030828d018101de14b807680fb007c18d863f052e086407f810702d200042f1834b042e04a400580fd0b8a0d9404d86ed0c9e0314319818b0d1e0ef403e90208137000407e831b0c7e085c0b481290bc60aac0e98365051a0d2c14b82190dda45dc87790d3015a060c8c9902105be031404d818a820f000400b829881ff0a5c8c4831b0c7e03540b480010696085c07e80b521d61714146812902e2051407f40d5852e0352081c313077d03fe083811313f903de062818a81eb0cdc18440eb8d0a2812072d17722e2431c0c690e681bf01948f240db870e0c2206ac3b302da421a061c40f0f11026e324802301de026c03280cd07be0d02060c3710b0a1eca05fc53b064d01f610a807d042d02b616184b30d35026621f864901320c842fc82310e250266111824d0fda14c443e81d0812f0b0c3bb4081856e0a0a03ec28d023100de01b809880f7133c04b407580ca1bca038c091040d018e011850a80c304142d3403fa1f200be0178026806b0b4401a808b004e080c01f840900c200440ea406180c2036c042852908ea1b12030c39f0d7e02e4205864b0d0618cc03e802701460b040ff820b01be0c1c255836900c248da02bc1e7041d00fe01a808b004e0a1c01f80b900d6015c030c57b0b020bd41c983c480af12d423686af109214c48d980c30bf101362bf8062807f01ac20d8027009a00fc02b91050582029c320872500be1c4c25580de80af01ac20d80a70c6e1904097404d80d6106c01380a70c6e0e941bb403580ae01340358649006a44043438177081e216c1fd905b029610c2026c06b009a1a142078463007a009c03a404d80c200d4026840f00d61a1c324817710b60fec0a586c4809b442c88282bf091201348844061881e03940354035807a00d404f4057807a102201ac03d0812009c02b803d014e103c01a833f222500d632480350485015e19c803d006243cc87e821b09120dac026c1fd11c100d6342807a806312d40828060804f01c40138031201e402408280be806300c40388027015a013401a9115007a4442026d0bb007a42da01ac0ad00e2009c01a8047007a015a01ac0ad00e2009c4148035220e00f48814035815a01c401380c10102013419d9121227643641cf803503220c3a056c02700e202b488a8105021a))) (q (ReplayFast.packedGroup 6 0x21c021803f018e00440308087001200941228043003242c48549097017e40fa00cc01100c2021c01086ed210d002e03080870032010c00540098032004402180090017002c7d3400980d2002201fc01100c200340d44011802204fc01f4011808200fc0088006808318fc01fc0070312009a003c00700a900c600380508013001c004402f800e0fea015c0070929008e00383ce803f001c06e400d800e003200bc3a10811001600380048003001c00040118022085c18f86510151004632882a10151002e3768090800f002c275801f00c2004401580fd002e001c1ff401f8022020a00bc011005603f408290c100c2181a008c011020a002c00b801f00c200fc023804b0069007e005802b020a41c40178011002e1a34005802b020a0214085801e802f002c0158011020a00c403080170212007e0208fca802f00ac005803100c2041400f91570022008c00b8101010a01e40e0804f1f9605443ac824f05fe020414a404f80c2010201fc00b09d500c6082800b0ac9005e0058105020200ac870806108a1002e005803100560a1a005c6ed00220214015800706361d64018801720e5001e2f18011003e0414005800701ce16f41c888e700fa025200fc01f002100c602c80610022002c042885b0062032200fc68700b900460158010802f005c7e64011803e0164008906d00ae075a00fc011020a00ac838801f229500be00e803e80570414001c02f0636000a008c10500c200a408e802b00520184082808500160044883910d22c2013a02bc057050e1bb48a885050c7e046c18d809a80af141403e828680ab0004143402d805a009a028c0a5016d010600b9070800b0014254402380ea008c8a9829721ed008e8a48021053e43da007c33700e1003600291de80130034002c00500160002002c00508160024033807700a20154011805701de01bc2ac8041001e03bc037840f01120b8a020c00b0c620104050830680af00d4010806d006a0f142078057011a432a02bc40f00da10342e280b50c5e00c480e81c100ae23aa011c05500ee00a402d8063006a01b401140638016018c184405b80160c241d381e280ab0c5400583f880a3019c005805100d60cb4045830480a3016c03b8029081a18bc03383c5081e102c0288093220e45a48b6804322de161402a8161011e14c435790188127014403b8029081e102c0498033801e00ca049c077005700a40154051801218c402a838506f60142031c00b011e0c14049835906ae018a049c3d7012601441d88096811f03bc0028009075e022c0e183db00a1022e1af835d00c501be002800900dd01de2078089050d01be1ee83df0199019e207808900ce0a1a011c40f0045019e033806d00ee019c0374077805218c4055840f00ed01d6010914880cf0014033800901de03340ef800b00ea0c1c14d8051036a0ed404b4075800a019c00480ef019a077c8f785f311b618c4055840f081618bc1be817900a201d404b82b1022e055c0af832f0e5a034c38b40678c6202ac207808900160024206862f0116023c14d82e105c60e4c07a80670326077406586ce80cf022c20780890c6202ac17082e300ce0a6c00481b702f203540ab806302921792047c08b0c6202ac207808905c201441be81b503f2025a045c3dd00e10226315862f04f600ba001c31d0ca20cec1828303000602140dc821680f301e480a407b88fa09dc33c88b10edd01e600f8fe880e3040406d406f804200d2036c061008600d2035c3f7004a03f4196815502860eec09e405d810a002c3c4404d805e43c2025c4d505ae174a00dc3ed032a0a9c0f1400f801e006c018c6ed004202b200dc00f003600ec2778687009600c4061404b880600ee324868702ee03041fd814b0186130a015c5050086008e0108076803700a403081a0801f00a40308219006a003c2828023014e006c0ad868707da0b5c0378195076216f401d802b06ed00ee0308035007613540f5401ba20a103400d4023801e018401a80290046012c032804d05ae16f405c404d80c2028a025c061006a00dc1f6819500f20ec406782b5038a014201dc1750569008e231800f00c200d4014803b004614a40ca838507da0a9c02882a905ae056c03280ef07e647bc1f386df02aa132c22d805c804700a4007803b00c2442488180231ee2092404c9100804700a40309109006a0194324802305f6013c3f99101013208f420a806308ee053c23882388077018401a803705ae01bc2de8061017500de0308158801f00a4007402b81ae135406c802a80371954882866701d5003e007801b007201840f2840f00760184058400f803600e40308037001e018420780351f6a0fb40ca885b076203cc15a401b803601840458035081e04148ef8f710077216c018c2250295006e03080310076006c88a403b80c200d4207810500363dcc0989100806300d47da8fbd1e9201bc0119246805300ec010803b01d200c401d803d009a00a40dd9182805300a4205804b0bc201ac021803d2312461c875825100da2002026c031009a00ea035c04d00960e7c021803d0816018410c80290bc20f140358071231245e48c189ab016605aa038c04b00d60184014840b0bc20f14021803d048a462480e837125b101ae014840b0bc2037c1de404d807a1492025c03d011d00ee018803b0096013402c8061006a) (q (ReplayFast.packedGroup 4 0xd2006c00d007200040628010801b00140008011007e00240058f950dda3e32005c0050002004403080150012002c0108035001a0112005c0110012018400586ed00423dfa005c005002201841994001800a002c068800100660132005c001000a03440268035004600da004c02b00d9000e0018005852e00240138005001500260048065035100260028009001706840148286801300b492340058016002400e80110a0a00ec002400b8022018401e801680130044030803d013e00240088061006a00bc00d400580161bb4008800500c2130c043400b802201840438043001500160088061010e010c002800b8042423a002c01100c2021c057801100c2021c0108013001600f4002801100c2021c021908921063d6c2b190850062098432180a50e4a14ac29680490a62150c070807f078a115c279807b0e2601cc00783b703d9004e0088061010e0084346840f000a155c844400b802201840098086800b0044030808700860084847800b001200fc0088061010e008412283d1211a2abc165923502de0012004c0c1002100160088061010e0024005803f02ce0b2c01e8021000a005c0e786a50976014c05e9046801700440308523010d00260088061010e004c0218009001601a400f818e8013004403080870026010c0c7801100c2) (ReplayFast.packedGroup 0 0x2000c003400180520014006800b00020044004806100be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41870 : (runProg 6 (evenMask 217) (s41870,get4 s41870 0) p41870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h74 h88 h89 h98 h120 h122 h123 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s41870 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3519,(R Z7058 u98 98),(R u65 Z24 65)⟩,⟨Z883,Z4993,Z883,Z883⟩,⟨(R u96 Z1651 96),(R Z5508 u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2465 48),(R Z6178 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z262,Z3763,(R Z7237 u74 74),Z262⟩,⟨Z1083,Z5107,Z1083,Z1083⟩,⟨Z1920,(R Z5713 u120 120),Z1920,Z1920⟩,⟨(R u113 Z2714 113),Z6346,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4724,(R Z7502 u98 98),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u89 Z1292 89),Z5242,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u112 Z2071 112),Z5823,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 (R Z2993 u121 121) 122),(R Z6554 u98 98),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z652,(R Z4897 u127 127),(R Z7747 u98 98),Z652⟩,⟨Z1501,Z5375,Z1501,Z1501⟩,⟨Z2313,Z6016,Z2313,Z2313⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6808 u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3615,(R Z7136 u98 98),(R u2 (R u1 Z45 1) 2)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5015,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5553,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),(R Z6208 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3828,(R Z7271 u74 74),(R Z299 u66 66)⟩,⟨Z1126,(R Z5147 u127 127),Z1126,Z1126⟩,⟨Z1970,(R Z5742 u127 127),Z1970,Z1970⟩,⟨(R Z2758 u53 53),Z6380,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4769,Z7532,(R (R Z534 u3 3) u9 9)⟩,⟨Z1360,(R Z5276 u127 127),Z1360,Z1360⟩,⟨Z2154,Z5855,Z2154,Z2154⟩,⟨(R Z3077 u59 59),Z6610,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z677,Z4925,Z677,Z677⟩,⟨(R u32 Z1523 32),Z5405,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2343,Z6054,Z2343,Z2343⟩,⟨Z3384,(R (R Z6907 u74 74) u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),Z3652,(R Z7188 u74 74),(R u2 Z156 2)⟩,⟨Z991,(R Z5035 u127 127),Z991,Z991⟩,⟨Z1822,(R Z5580 u127 127),Z1822,Z1822⟩,⟨(R u113 Z2602 113),(R Z6256 u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z340,Z3874,Z7325,Z340⟩,⟨Z1160,(R (R Z5189 u120 120) u127 127),Z1160,Z1160⟩,⟨Z2004,Z5763,Z2004,Z2004⟩,⟨Z2797,Z6426,Z2797,Z2797⟩⟩,⟨⟨Z561,Z4806,Z7560,Z561⟩,⟨(R u123 Z1406 123),(R (R Z5309 u120 120) u127 127),(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u123 Z2223 123),(R Z5887 u74 74),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3121,Z6688,Z3121,Z3121⟩⟩,⟨⟨Z735,Z4941,Z735,Z735⟩,⟨Z1572,(R Z5427 u120 120),Z1572,Z1572⟩,⟨(R u112 Z2375 112),Z6100,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3433,Z6954,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3703,(R Z7208 u74 74),(R Z191 u66 66)⟩,⟨(R Z1036 u88 88),Z5068,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1870 u98 98),(R Z5671 u127 127),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6302,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z360,Z4092,Z7416,Z360⟩,⟨(R Z1195 u88 88),Z5213,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2025,Z5786,Z2025,Z2025⟩,⟨Z2852,Z6472,Z2852,Z2852⟩⟩,⟨⟨(R Z617 u74 74),Z4850,(R Z7647 u98 98),(R Z617 u74 74)⟩,⟨(R u96 Z1452 96),(R Z5339 u127 127),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),Z5978,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3181 u58 58),(R Z6757 u74 74),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z765,Z4968,Z765,Z765⟩,⟨(R u96 Z1606 96),Z5476,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),Z6136,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3460,(R Z7000 u98 98),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3525,(R Z7085 u98 98),(R u65 Z30 65)⟩,⟨Z920,Z4997,Z920,Z920⟩,⟨(R u96 (R Z1658 u88 88) 96),Z5534,(R u96 (R Z1658 u88 88) 96),(R u96 (R Z1658 u88 88) 96)⟩,⟨(R u112 Z2472 112),(R Z6184 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z277,Z3799,(R (R Z7251 u74 74) u98 98),Z277⟩,⟨(R Z1093 u81 81),(R Z5114 u127 127),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1930,(R Z5721 u120 120),Z1930,Z1930⟩,⟨(R u113 Z2724 113),Z6354,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z471,Z4740,Z7506,Z471⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),(R Z5257 u127 127),(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨(R u57 Z2086 57),Z5829,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u122 (R Z2997 u121 121) 122),Z6572,(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z658,Z4904,(R Z7753 u98 98),Z658⟩,⟨(R u89 Z1505 89),Z5379,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2318,Z6032,Z2318,Z2318⟩,⟨Z3318,(R Z6839 u98 98),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R Z7173 u74 74),(R u65 Z118 65)⟩,⟨Z968,Z5019,Z968,Z968⟩,⟨Z1798,Z5560,Z1798,Z1798⟩,⟨(R u113 Z2507 113),(R Z6216 u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z310,Z3833,(R Z7277 u74 74),Z310⟩,⟨Z1131,(R Z5156 u127 127),Z1131,Z1131⟩,⟨(R Z1976 u98 98),(R Z5746 u127 127),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2770,Z6398,Z2770,Z2770⟩⟩,⟨⟨Z541,Z4776,Z7538,Z541⟩,⟨(R (R Z1383 u25 25) u59 59),Z5283,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R Z2162 u58 58),(R Z5861 u127 127),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u123 (R u122 Z3082 122) 123),Z6628,(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨Z689,Z4929,Z689,Z689⟩,⟨(R u32 Z1533 32),Z5410,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2347,(R Z6064 u98 98),Z2347,Z2347⟩,⟨Z3393,(R Z6911 u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z161,Z3663,(R Z7193 u74 74),Z161⟩,⟨Z999,(R Z5046 u127 127),Z999,Z999⟩,⟨Z1839,Z5584,Z1839,Z1839⟩,⟨(R u123 (R u113 Z2612 113) 123),Z6264,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨Z345,Z3878,(R Z7354 u98 98),Z345⟩,⟨Z1166,Z5194,Z1166,Z1166⟩,⟨Z2010,(R Z5767 u127 127),Z2010,Z2010⟩,⟨(R (R Z2813 u51 51) u53 53),Z6436,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z565,Z4815,(R Z7589 u98 98),Z565⟩,⟨(R u32 Z1420 32),Z5318,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2230,Z5938,Z2230,Z2230⟩,⟨Z3141,Z6717,Z3141,Z3141⟩⟩,⟨⟨Z739,Z4945,Z739,Z739⟩,⟨(R u32 Z1576 32),Z5455,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2385 112),Z6108,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3441,Z6962,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3715,(R Z7214 u74 74),(R u65 Z226 65)⟩,⟨Z1042,(R Z5072 u127 127),Z1042,Z1042⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5693,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2669,Z6314,Z2669,Z2669⟩⟩,⟨⟨Z377,Z4212,(R Z7445 u98 98),Z377⟩,⟨(R Z1199 u88 88),Z5222,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2029,(R Z5792 u120 120),Z2029,Z2029⟩,⟨Z2865,Z6480,Z2865,Z2865⟩⟩,⟨⟨Z628,(R Z4858 u127 127),Z7653,Z628⟩,⟨Z1466,(R Z5359 u120 120),Z1466,Z1466⟩,⟨(R u112 Z2273 112),(R Z5990 u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u122 Z3190 122),Z6765,(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨Z773,Z4972,Z773,Z773⟩,⟨(R u32 Z1632 32),(R Z5480 u127 127),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2428 112),Z6144,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3488,(R Z7040 u74 74),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3533,Z7089,(R u2 (R u1 Z37 1) 2)⟩,⟨(R (R Z930 u66 66) u81 81),Z5003,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1723,Z5540,Z1723,Z1723⟩,⟨(R u112 Z2476 112),(R (R Z6194 u74 74) u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z287,Z3817,(R Z7257 u74 74),Z287⟩,⟨Z1102,(R Z5137 u127 127),Z1102,Z1102⟩,⟨Z1943,(R Z5728 u120 120),Z1943,Z1943⟩,⟨Z2734,Z6366,Z2734,Z2734⟩⟩,⟨⟨Z475,Z4753,(R Z7522 u98 98),Z475⟩,⟨(R Z1333 u58 58),Z5263,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2113,(R Z5833 u120 120),Z2113,Z2113⟩,⟨(R (R u123 (R Z3046 u121 121) 123) u127 127),Z6584,(R (R u123 (R Z3046 u121 121) 123) u127 127),(R (R u123 (R Z3046 u121 121) 123) u127 127)⟩⟩,⟨⟨Z665,Z4911,(R Z7762 u98 98),Z665⟩,⟨(R u89 Z1510 89),Z5388,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2329,Z6038,Z2329,Z2329⟩,⟨Z3326,(R Z6843 u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R (R Z7178 u74 74) u98 98),(R u65 Z128 65)⟩,⟨Z979,Z5027,Z979,Z979⟩,⟨Z1812,Z5564,Z1812,Z1812⟩,⟨(R u113 Z2516 113),Z6234,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3860,(R Z7289 u74 74),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1143 u88 88),Z5167,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1988,Z5750,Z1988,Z1988⟩,⟨(R Z2781 u120 120),(R Z6410 u98 98),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z547,Z4789,Z7542,Z547⟩,⟨(R u123 Z1395 123),(R Z5291 u127 127),(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2189,(R (R Z5865 u120 120) u127 127),Z2189,Z2189⟩,⟨(R u57 Z3106 57),Z6640,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z695,(R Z4933 u120 120),Z695,Z695⟩,⟨(R u96 Z1547 96),(R (R Z5414 u120 120) u127 127),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),Z6072,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3399,(R Z6922 u98 98),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z177,Z3670,(R Z7197 u74 74),Z177⟩,⟨Z1017,(R Z5056 u127 127),Z1017,Z1017⟩,⟨Z1852,Z5603,Z1852,Z1852⟩,⟨(R u123 (R u113 Z2616 113) 123),Z6278,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z349,Z3882,(R Z7358 u98 98),Z349⟩,⟨Z1187,Z5198,Z1187,Z1187⟩,⟨Z2016,Z5777,Z2016,Z2016⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6456 u98 98),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z590,Z4820,(R Z7596 u98 98),Z590⟩,⟨(R u32 Z1431 32),Z5329,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2237,Z5960,Z2237,Z2237⟩,⟨(R (R Z3154 u121 121) u127 127),Z6734,(R (R Z3154 u121 121) u127 127),(R (R Z3154 u121 121) u127 127)⟩⟩,⟨⟨Z743,Z4949,Z743,Z743⟩,⟨(R u32 Z1580 32),(R Z5463 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2390 112),Z6116,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3447,Z6973,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3739,(R Z7220 u74 74),(R u65 Z233 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z5087 u127 127),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1900,(R Z5701 u127 127),Z1900,Z1900⟩,⟨(R Z2676 u120 120),Z6322,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z386,(R Z4512 u127 127),Z7489,Z386⟩,⟨(R u32 Z1215 32),Z5229,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2041 48),Z5808,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u122 Z2984 122),(R Z6536 u98 98),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4871,(R Z7733 u98 98),(R (R Z643 u5 5) u9 9)⟩,⟨Z1486,Z5365,Z1486,Z1486⟩,⟨(R u112 Z2280 112),Z5998,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3232 u59 59),Z6794,(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4977,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1638 32),(R Z5487 u127 127),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2434 112),Z6152,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3501,(R Z7045 u74 74),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3589,Z7111,(R u2 (R u1 Z41 1) 2)⟩,⟨Z936,(R Z5008 u120 120),Z936,Z936⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z5547 u120 120),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2480 112),(R Z6200 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z294 u66 66),Z3824,(R Z7265 u74 74),(R Z294 u66 66)⟩,⟨Z1114,Z5143,Z1114,Z1114⟩,⟨Z1954,Z5733,Z1954,Z1954⟩,⟨Z2754,Z6372,Z2754,Z2754⟩⟩,⟨⟨Z519,Z4759,(R Z7526 u98 98),Z519⟩,⟨(R u122 (R u89 Z1340 89) 122),(R Z5267 u127 127),(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R Z2134 u121 121),(R Z5837 u127 127),(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨(R (R u123 Z3050 123) u127 127),Z6600,(R (R u123 Z3050 123) u127 127),(R (R u123 Z3050 123) u127 127)⟩⟩,⟨⟨Z669,Z4921,Z669,Z669⟩,⟨Z1519,Z5394,Z1519,Z1519⟩,⟨Z2339,Z6046,Z2339,Z2339⟩,⟨Z3335,(R Z6891 u98 98),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z141,Z3645,(R Z7182 u74 74),Z141⟩,⟨(R Z986 u81 81),Z5031,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1818,Z5575,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6244,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z332,Z3864,Z7312,Z332⟩,⟨Z1149,Z5184,Z1149,Z1149⟩,⟨Z1993,(R Z5757 u120 120),Z1993,Z1993⟩,⟨(R Z2786 u120 120),Z6418,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z557,Z4800,Z7548,Z557⟩,⟨(R u89 Z1400 89),Z5304,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2202,(R Z5869 u120 120),Z2202,Z2202⟩,⟨(R u57 Z3112 57),Z6670,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z720 u74 74),Z4937,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1558 96),Z5420,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2361 48),Z6084,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3427,Z6950,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z187,Z3677,(R Z7203 u74 74),Z187⟩,⟨Z1025,Z5062,Z1025,Z1025⟩,⟨Z1864,(R Z5652 u127 127),Z1864,Z1864⟩,⟨Z2646,Z6294,Z2646,Z2646⟩⟩,⟨⟨Z353,Z4060,Z7404,Z353⟩,⟨Z1191,(R Z5204 u120 120),Z1191,Z1191⟩,⟨Z2021,(R Z5782 u127 127),Z2021,Z2021⟩,⟨(R Z2839 u127 127),Z6464,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R Z612 u74 74),Z4827,Z7617,(R Z612 u74 74)⟩,⟨(R u96 Z1445 96),Z5335,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2249 48),Z5968,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3158,(R Z6752 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z748,Z4957,Z748,Z748⟩,⟨(R u96 Z1600 96),Z5470,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),Z6124,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3454,(R Z6994 u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z244,Z3759,(R Z7230 u74 74),Z244⟩,⟨Z1071,Z5100,Z1071,Z1071⟩,⟨Z1907,(R Z5707 u127 127),Z1907,Z1907⟩,⟨(R Z2680 u120 120),Z6330,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4620 u127 127),Z7494,(R Z405 u88 88)⟩,⟨(R u32 Z1221 32),Z5233,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),(R (R Z5813 u120 120) u127 127),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 Z2989 122),(R Z6544 u98 98),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z647,Z4884,(R Z7741 u98 98),Z647⟩,⟨Z1490,Z5371,Z1490,Z1490⟩,⟨(R u112 Z2287 112),Z6006,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3236 u59 59),Z6799,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4983,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1646 96),(R Z5503 u120 120),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2459 48),Z6168,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3510,(R Z7049 u74 74),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R Z7072 u98 98),(R u65 Z25 65)⟩,⟨Z894,Z4994,Z894,Z894⟩,⟨(R u96 Z1653 96),Z5522,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2466 48),(R Z6179 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z263,Z3764,(R (R Z7248 u74 74) u98 98),Z263⟩,⟨(R Z1089 u81 81),Z5110,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1922,Z5714,Z1922,Z1922⟩,⟨(R u113 Z2718 113),Z6348,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4732 u127 127),Z7503,(R u65 Z450 65)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5247,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u112 Z2074 112),Z5826,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z6556 u98 98),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z653,(R (R Z4900 u120 120) u127 127),(R Z7748 u98 98),Z653⟩,⟨Z1502,Z5376,Z1502,Z1502⟩,⟨Z2314,Z6026,Z2314,Z2314⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6809,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,Z7152,(R u65 Z115 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5016,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z5555 u120 120),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),(R Z6210 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z300,Z3829,(R Z7272 u74 74),Z300⟩,⟨Z1127,Z5149,Z1127,Z1127⟩,⟨(R Z1971 u98 98),(R Z5743 u120 120),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6384,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4773,Z7533,(R (R Z536 u3 3) u9 9)⟩,⟨Z1368,Z5277,Z1368,Z1368⟩,⟨Z2158,(R Z5856 u127 127),Z2158,Z2158⟩,⟨(R Z3078 u58 58),Z6612,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z678,Z4926,Z678,Z678⟩,⟨(R u32 Z1530 32),Z5406,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2344,Z6056,Z2344,Z2344⟩,⟨Z3385,(R Z6908 u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z158,Z3656,(R Z7189 u74 74),Z158⟩,⟨Z992,Z5036,Z992,Z992⟩,⟨Z1824,(R Z5581 u120 120),Z1824,Z1824⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6258,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨Z341,Z3875,Z7331,Z341⟩,⟨Z1161,(R Z5191 u127 127),Z1161,Z1161⟩,⟨Z2006,(R Z5764 u120 120),Z2006,Z2006⟩,⟨Z2807,Z6428,Z2807,Z2807⟩⟩,⟨⟨Z562,Z4808,Z7563,Z562⟩,⟨Z1413,(R Z5312 u127 127),Z1413,Z1413⟩,⟨(R u123 Z2227 123),Z5895,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R u57 Z3124 57),Z6698,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z736,Z4942,Z736,Z736⟩,⟨(R u32 Z1573 32),Z5429,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2376 112),(R Z6102 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3434,Z6955,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3704,(R Z7209 u74 74),(R Z193 u66 66)⟩,⟨(R Z1037 u88 88),(R Z5069 u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1871,(R Z5679 u127 127),Z1871,Z1871⟩,⟨(R (R Z2651 u50 50) u51 51),Z6304,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z366,Z4124,Z7422,Z366⟩,⟨(R Z1196 u88 88),Z5217,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2026,(R Z5787 u127 127),Z2026,Z2026⟩,⟨Z2853,Z6474,Z2853,Z2853⟩⟩,⟨⟨Z618,Z4851,(R Z7648 u98 98),Z618⟩,⟨(R u96 Z1456 96),Z5342,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2260 48),Z5980,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3182,(R Z6758 u74 74),Z3182,Z3182⟩⟩,⟨⟨Z768,Z4969,Z768,Z768⟩,⟨(R u32 Z1627 32),(R Z5477 u120 120),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2409 48),Z6138,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3462,Z7005,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3528,Z7086,(R u65 Z32 65)⟩,⟨Z922,Z4999,Z922,Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5537,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2473 112),(R Z6186 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z281,Z3810,(R (R Z7252 u74 74) u98 98),Z281⟩,⟨(R Z1094 u81 81),Z5116,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1931,Z5723,Z1931,Z1931⟩,⟨(R u113 Z2725 113),Z6356,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z472,Z4743,Z7507,Z472⟩,⟨Z1307,Z5259,Z1307,Z1307⟩,⟨(R u57 Z2089 57),Z5830,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u123 Z3034 123),Z6576,(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨Z659,Z4905,(R Z7754 u98 98),Z659⟩,⟨Z1507,Z5380,Z1507,Z1507⟩,⟨Z2319,(R Z6034 u74 74),Z2319,Z2319⟩,⟨Z3320,(R Z6840 u98 98),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,(R Z7174 u74 74),(R u65 Z125 65)⟩,⟨Z969,(R Z5020 u127 127),Z969,Z969⟩,⟨Z1800,Z5561,Z1800,Z1800⟩,⟨(R u113 Z2509 113),(R Z6218 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z320,Z3854,(R Z7282 u74 74),Z320⟩,⟨Z1138,Z5160,Z1138,Z1138⟩,⟨Z1977,(R Z5747 u120 120),Z1977,Z1977⟩,⟨Z2777,Z6400,Z2777,Z2777⟩⟩,⟨⟨Z542,Z4779,Z7539,Z542⟩,⟨(R u89 Z1388 89),(R Z5284 u127 127),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u122 Z2165 122),(R Z5862 u127 127),(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u123 Z3087 123),Z6632,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z692,Z4930,Z692,Z692⟩,⟨(R u32 Z1534 32),(R Z5411 u127 127),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2348,Z6066,Z2348,Z2348⟩,⟨Z3394,(R Z6912 u74 74),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z173,Z3665,(R Z7194 u74 74),Z173⟩,⟨Z1005,(R Z5050 u127 127),Z1005,Z1005⟩,⟨Z1843,(R Z5585 u127 127),Z1843,Z1843⟩,⟨(R u113 Z2613 113),Z6272,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z346,Z3879,(R Z7355 u98 98),Z346⟩,⟨Z1167,Z5195,Z1167,Z1167⟩,⟨Z2013,Z5774,Z2013,Z2013⟩,⟨Z2829,Z6446,Z2829,Z2829⟩⟩,⟨⟨Z567,Z4816,(R Z7590 u98 98),Z567⟩,⟨(R u32 Z1425 32),Z5322,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u123 Z2231 123),Z5954,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z3151,(R Z6721 u98 98),Z3151,Z3151⟩⟩,⟨⟨Z740,Z4946,Z740,Z740⟩,⟨(R u32 Z1577 32),Z5459,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2386 112),Z6110,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3443,Z6964,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3716,(R Z7215 u74 74),(R u65 Z227 65)⟩,⟨Z1044,Z5077,Z1044,Z1044⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z5697 u127 127),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2670,Z6316,Z2670,Z2670⟩⟩,⟨⟨Z378,Z4236,(R Z7446 u98 98),Z378⟩,⟨(R u32 Z1209 32),Z5224,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),Z5794,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2866,Z6490,Z2866,Z2866⟩⟩,⟨⟨Z634,Z4860,Z7655,Z634⟩,⟨Z1474,Z5360,Z1474,Z1474⟩,⟨(R u112 Z2274 112),(R Z5992 u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u122 Z3191 122),(R Z6769 u98 98),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z774,Z4973,Z774,Z774⟩,⟨(R u32 Z1633 32),Z5483,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2429 112),Z6146,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3489,(R Z7041 u74 74),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3564,Z7094,(R u2 (R u1 Z38 1) 2)⟩,⟨(R (R Z932 u66 66) u81 81),Z5004,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u2 Z1725 2),(R Z5541 u127 127),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u112 Z2477 112),(R (R Z6195 u74 74) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z288,Z3820,(R Z7258 u74 74),Z288⟩,⟨Z1105,Z5138,Z1105,Z1105⟩,⟨Z1946,Z5729,Z1946,Z1946⟩,⟨Z2748,Z6368,Z2748,Z2748⟩⟩,⟨⟨(R u2 Z476 2),Z4754,(R Z7523 u98 98),(R u2 Z476 2)⟩,⟨(R u89 Z1335 89),(R Z5264 u120 120),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2116,(R (R Z5834 u120 120) u127 127),Z2116,Z2116⟩,⟨(R (R u123 (R Z3047 u121 121) 123) u127 127),Z6586,(R (R u123 (R Z3047 u121 121) 123) u127 127),(R (R u123 (R Z3047 u121 121) 123) u127 127)⟩⟩,⟨⟨Z666,Z4912,(R Z7765 u98 98),Z666⟩,⟨(R u89 Z1511 89),(R Z5389 u127 127),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2332,Z6040,Z2332,Z2332⟩,⟨Z3328,(R Z6844 u98 98),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,(R Z7179 u74 74),(R u65 Z129 65)⟩,⟨Z982,(R Z5028 u127 127),Z982,Z982⟩,⟨Z1814,(R Z5565 u127 127),Z1814,Z1814⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6236,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z329,Z3861,Z7307,Z329⟩,⟨(R Z1145 u88 88),(R Z5168 u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1989,(R Z5751 u127 127),Z1989,Z1989⟩,⟨(R Z2782 u120 120),(R Z6412 u98 98),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z548,Z4790,Z7545,Z548⟩,⟨(R u89 Z1397 89),Z5293,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2191,Z5866,Z2191,Z2191⟩,⟨Z3108,Z6652,Z3108,Z3108⟩⟩,⟨⟨Z697,Z4934,Z697,Z697⟩,⟨(R u96 Z1548 96),Z5415,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),Z6074,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3422,Z6932,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z184,Z3671,(R Z7198 u74 74),Z184⟩,⟨Z1018,Z5058,Z1018,Z1018⟩,⟨Z1853,(R Z5624 u127 127),Z1853,Z1853⟩,⟨(R u113 Z2617 113),Z6280,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z350,Z3885,(R Z7361 u98 98),Z350⟩,⟨Z1188,Z5199,Z1188,Z1188⟩,⟨Z2018,(R Z5778 u127 127),Z2018,Z2018⟩,⟨(R Z2836 u120 120),Z6458,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z591,Z4821,Z7605,Z591⟩,⟨(R u32 Z1432 32),Z5330,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2242,(R Z5962 u74 74),Z2242,Z2242⟩,⟨(R Z3155 u127 127),(R Z6738 u98 98),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨Z745,Z4950,Z745,Z745⟩,⟨(R u32 Z1581 32),Z5464,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2401,Z6118,Z2401,Z2401⟩,⟨Z3449,Z6975,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3741,(R Z7226 u74 74),(R u65 Z237 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5091,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1901,(R Z5702 u120 120),Z1901,Z1901⟩,⟨(R Z2677 u120 120),Z6324,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z392,Z4536,(R Z7491 u98 98),Z392⟩,⟨(R u32 Z1216 32),Z5230,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),Z5809,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u122 Z2985 122),(R Z6538 u98 98),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4874,(R Z7734 u98 98),(R (R Z644 u5 5) u9 9)⟩,⟨(R Z1487 u25 25),Z5368,(R Z1487 u25 25),(R Z1487 u25 25)⟩,⟨(R u112 Z2281 112),Z6000,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3233 u59 59),(R Z6796 u98 98),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z4978 u127 127),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1642 32),(R Z5499 u120 120),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2436 112),Z6154,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3503,(R Z7046 u74 74),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3591,(R Z7129 u98 98),(R u2 (R u1 Z42 1) 2)⟩,⟨Z941,Z5012,Z941,Z941⟩,⟨Z1765,Z5548,Z1765,Z1765⟩,⟨(R u112 Z2481 112),(R Z6202 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z295 u66 66),Z3825,(R Z7266 u74 74),(R Z295 u66 66)⟩,⟨Z1116,(R Z5144 u120 120),Z1116,Z1116⟩,⟨Z1959,Z5738,Z1959,Z1959⟩,⟨(R (R Z2755 u50 50) u53 53),Z6374,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z522,Z4760,(R Z7527 u98 98),Z522⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5268,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R Z2135 u121 121),(R (R Z5849 u120 120) u127 127),(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨(R (R u123 (R Z3051 u121 121) 123) u127 127),Z6604,(R (R u123 (R Z3051 u121 121) 123) u127 127),(R (R u123 (R Z3051 u121 121) 123) u127 127)⟩⟩,⟨⟨Z670,Z4922,Z670,Z670⟩,⟨(R u32 Z1520 32),Z5395,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2340,Z6048,Z2340,Z2340⟩,⟨Z3337,Z6897,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3647,(R Z7183 u74 74),(R u2 Z152 2)⟩,⟨(R Z988 u81 81),(R Z5032 u120 120),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1819,(R Z5576 u127 127),Z1819,Z1819⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6246,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨Z333,Z3866,Z7313,Z333⟩,⟨Z1151,Z5185,Z1151,Z1151⟩,⟨Z1996,Z5758,Z1996,Z1996⟩,⟨Z2787,Z6420,Z2787,Z2787⟩⟩,⟨⟨Z558,Z4802,Z7551,Z558⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5305,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨Z2204,(R (R Z5870 u120 120) u127 127),Z2204,Z2204⟩,⟨Z3115,Z6672,Z3115,Z3115⟩⟩,⟨⟨Z721,Z4938,Z721,Z721⟩,⟨(R u96 Z1559 96),Z5422,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2362 48),Z6086,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3428,Z6951,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3688,(R (R Z7205 u74 74) u98 98),(R Z188 u66 66)⟩,⟨Z1029,Z5064,Z1029,Z1029⟩,⟨(R Z1865 u98 98),Z5658,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2647,Z6296,Z2647,Z2647⟩⟩,⟨⟨Z354,Z4068,Z7405,Z354⟩,⟨Z1192,Z5205,Z1192,Z1192⟩,⟨Z2022,(R Z5783 u120 120),Z2022,Z2022⟩,⟨Z2841,Z6466,Z2841,Z2841⟩⟩,⟨⟨(R Z613 u74 74),Z4833,(R Z7643 u98 98),(R Z613 u74 74)⟩,⟨(R u96 Z1446 96),(R Z5336 u120 120),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2253 48),Z5970,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3167,(R (R Z6754 u74 74) u98 98),Z3167,Z3167⟩⟩,⟨⟨Z749,Z4958,Z749,Z749⟩,⟨(R u96 Z1601 96),Z5471,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),(R Z6130 u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3455,(R Z6995 u98 98),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z247,Z3760,(R Z7231 u74 74),Z247⟩,⟨Z1076,(R Z5101 u127 127),Z1076,Z1076⟩,⟨Z1911,Z5708,Z1911,Z1911⟩,⟨(R u113 Z2708 113),Z6332,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4708 u127 127),Z7495,(R u65 Z443 65)⟩,⟨(R u89 Z1281 89),(R Z5234 u127 127),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2058 112),Z5814,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 Z2990 122),(R Z6546 u98 98),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z648,Z4889,(R Z7742 u98 98),Z648⟩,⟨(R u89 Z1497 89),(R Z5372 u127 127),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2295,Z6008,Z2295,Z2295⟩,⟨Z3264,Z6800,Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4985,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1647 96),(R Z5504 u120 120),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2461 48),(R Z6170 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3512,(R Z7052 u74 74),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3522,Z7082,(R u65 Z27 65)⟩,⟨(R u2 Z895 2),Z4995,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R u96 Z1654 96),Z5532,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2467 48),(R Z6180 u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z267,Z3793,(R (R Z7249 u74 74) u98 98),Z267⟩,⟨(R Z1090 u81 81),(R Z5111 u120 120),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1923,(R Z5716 u127 127),Z1923,Z1923⟩,⟨(R u113 Z2719 113),Z6350,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4736,Z7504,(R u89 (R u65 Z452 65) 89)⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),Z5248,(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨Z2083,(R Z5827 u127 127),Z2083,Z2083⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z6568 u98 98),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z654,Z4901,(R Z7749 u98 98),Z654⟩,⟨(R u89 Z1503 89),Z5377,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2315,Z6028,Z2315,Z2315⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6819 u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,Z7153,(R u65 Z116 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z5017 u120 120),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1796,Z5557,Z1796,Z1796⟩,⟨(R u112 Z2487 112),(R Z6212 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z308,Z3830,(R Z7273 u74 74),Z308⟩,⟨Z1128,Z5152,Z1128,Z1128⟩,⟨(R Z1972 u98 98),Z5744,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2768,Z6386,Z2768,Z2768⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4774,Z7534,(R (R Z538 u3 3) u9 9)⟩,⟨Z1377,Z5280,Z1377,Z1377⟩,⟨(R Z2159 u58 58),(R Z5857 u120 120),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u123 (R u122 Z3080 122) 123),Z6614,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨Z679,Z4927,Z679,Z679⟩,⟨(R u32 Z1531 32),(R Z5408 u120 120),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2345,(R Z6062 u98 98),Z2345,Z2345⟩,⟨Z3388,(R Z6909 u74 74),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z159,Z3658,(R Z7190 u74 74),Z159⟩,⟨Z993,Z5042,Z993,Z993⟩,⟨Z1828,(R Z5582 u120 120),Z1828,Z1828⟩,⟨(R u113 Z2604 113),Z6260,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z342,Z3876,(R Z7333 u98 98),Z342⟩,⟨Z1164,(R Z5192 u127 127),Z1164,Z1164⟩,⟨Z2007,Z5765,Z2007,Z2007⟩,⟨(R (R Z2809 u51 51) u53 53),Z6432,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z563,Z4811,(R Z7568 u98 98),Z563⟩,⟨(R u32 Z1414 32),Z5313,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2228,Z5903,Z2228,Z2228⟩,⟨Z3139,Z6700,Z3139,Z3139⟩⟩,⟨⟨Z737,Z4943,Z737,Z737⟩,⟨(R u32 Z1574 32),(R Z5430 u127 127),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2377 112),(R Z6104 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3437,Z6958,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3708,(R Z7210 u74 74),(R u65 Z221 65)⟩,⟨(R Z1040 u88 88),Z5070,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1873,(R Z5686 u127 127),Z1873,Z1873⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6310 u98 98),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z374,Z4172,(R Z7424 u98 98),Z374⟩,⟨(R Z1197 u88 88),(R Z5218 u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2027,(R Z5788 u127 127),Z2027,Z2027⟩,⟨Z2862,Z6476,Z2862,Z2862⟩⟩,⟨⟨Z621,Z4854,(R Z7651 u98 98),Z621⟩,⟨(R u96 Z1457 96),Z5353,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2261 48),Z5982,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3184 u58 58),(R Z6759 u74 74),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z771,Z4970,Z771,Z771⟩,⟨(R u32 Z1628 32),Z5478,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2410 48),Z6140,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3464,Z7016,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3530,Z7087,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z924,(R Z5001 u127 127),Z924,Z924⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5538 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2474 112),(R Z6188 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z282,Z3811,(R (R Z7253 u74 74) u98 98),Z282⟩,⟨Z1095,Z5122,Z1095,Z1095⟩,⟨Z1934,(R Z5724 u127 127),Z1934,Z1934⟩,⟨(R u113 Z2726 113),(R Z6362 u98 98),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u2 Z473 2),Z4746,Z7508,(R u2 Z473 2)⟩,⟨(R Z1328 u25 25),Z5261,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z5831 u127 127),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u123 Z3035 123),Z6578,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z660,Z4907,(R Z7755 u98 98),Z660⟩,⟨Z1508,(R Z5381 u127 127),Z1508,Z1508⟩,⟨Z2326,(R Z6035 u74 74),Z2326,Z2326⟩,⟨Z3322,(R Z6841 u98 98),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R Z7175 u74 74),(R u65 Z126 65)⟩,⟨Z970,Z5021,Z970,Z970⟩,⟨Z1801,(R Z5562 u120 120),Z1801,Z1801⟩,⟨(R u113 Z2511 113),(R Z6220 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3858,(R Z7283 u74 74),(R (R Z321 u3 3) u5 5)⟩,⟨Z1140,Z5163,Z1140,Z1140⟩,⟨Z1978,(R Z5748 u120 120),Z1978,Z1978⟩,⟨Z2779,Z6402,Z2779,Z2779⟩⟩,⟨⟨Z545,(R Z4783 u127 127),Z7540,Z545⟩,⟨(R u89 Z1389 89),Z5287,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u122 Z2168 122),(R Z5863 u120 120),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u123 Z3088 123),Z6634,(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩,⟨⟨Z693,Z4931,Z693,Z693⟩,⟨(R u32 Z1535 32),(R Z5412 u120 120),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),Z6068,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3395,(R Z6916 u74 74),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z174,Z3666,(R Z7195 u74 74),Z174⟩,⟨Z1014,(R (R Z5053 u120 120) u127 127),Z1014,Z1014⟩,⟨Z1844,(R Z5586 u127 127),Z1844,Z1844⟩,⟨(R u113 Z2614 113),Z6274,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z347,Z3880,(R Z7356 u98 98),Z347⟩,⟨Z1185,Z5196,Z1185,Z1185⟩,⟨Z2014,(R Z5775 u120 120),Z2014,Z2014⟩,⟨Z2832,Z6448,Z2832,Z2832⟩⟩,⟨⟨Z574,Z4817,(R Z7591 u98 98),Z574⟩,⟨(R u32 Z1426 32),(R Z5323 u120 120),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u123 Z2232 123),Z5956,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R (R Z3152 u121 121) u127 127),Z6724,(R (R Z3152 u121 121) u127 127),(R (R Z3152 u121 121) u127 127)⟩⟩,⟨⟨Z741,Z4947,Z741,Z741⟩,⟨(R u32 Z1578 32),(R Z5460 u120 120),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2387 112),Z6112,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3445,Z6970,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3733,(R (R Z7217 u74 74) u98 98),(R u65 Z231 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5078,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z5698 u120 120),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2674,Z6318,Z2674,Z2674⟩⟩,⟨⟨Z379,Z4316,(R Z7448 u98 98),Z379⟩,⟨(R u32 Z1210 32),Z5225,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),(R Z5795 u127 127),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 (R u49 Z2910 49) 57),Z6492,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4865,Z7660,(R (R Z639 u5 5) u9 9)⟩,⟨Z1475,(R Z5362 u127 127),Z1475,Z1475⟩,⟨(R u112 Z2275 112),Z5994,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u122 Z3202 122),(R Z6783 u98 98),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨Z775,Z4974,Z775,Z775⟩,⟨(R u32 Z1635 32),(R Z5484 u120 120),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2431 112),Z6148,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3498,(R (R Z7043 u74 74) u98 98),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3566,(R Z7097 u98 98),(R u2 (R u1 Z39 1) 2)⟩,⟨(R (R Z933 u66 66) u81 81),Z5006,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u2 Z1727 2),Z5543,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u112 Z2478 112),(R (R Z6196 u74 74) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z289,Z3821,(R Z7261 u74 74),Z289⟩,⟨Z1108,Z5139,Z1108,Z1108⟩,⟨Z1948,Z5730,Z1948,Z1948⟩,⟨Z2749,Z6370,Z2749,Z2749⟩⟩,⟨⟨Z512,Z4755,(R Z7524 u98 98),Z512⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5265,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨Z2122,Z5835,Z2122,Z2122⟩,⟨(R (R u123 (R Z3048 u121 121) 123) u127 127),Z6588,(R (R u123 (R Z3048 u121 121) 123) u127 127),(R (R u123 (R Z3048 u121 121) 123) u127 127)⟩⟩,⟨⟨Z667,Z4913,Z7769,Z667⟩,⟨Z1512,Z5392,Z1512,Z1512⟩,⟨Z2335,Z6042,Z2335,Z2335⟩,⟨Z3331,(R Z6847 u98 98),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R Z7180 u74 74),(R u65 Z130 65)⟩,⟨(R Z984 u81 81),Z5029,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1815,(R Z5573 u120 120),Z1815,Z1815⟩,⟨(R u113 Z2549 113),Z6238,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z330,Z3862,(R Z7310 u98 98),Z330⟩,⟨(R Z1147 u88 88),Z5173,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1990,(R Z5752 u127 127),Z1990,Z1990⟩,⟨(R Z2784 u120 120),Z6414,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z550,(R Z4795 u120 120),Z7546,Z550⟩,⟨(R u89 Z1398 89),Z5298,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2193,(R Z5867 u127 127),Z2193,Z2193⟩,⟨Z3109,Z6656,Z3109,Z3109⟩⟩,⟨⟨Z705,Z4935,Z705,Z705⟩,⟨(R u96 Z1556 96),(R Z5416 u127 127),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2359 48),Z6076,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3424,Z6947,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z185,Z3672,(R Z7201 u74 74),Z185⟩,⟨Z1019,Z5059,Z1019,Z1019⟩,⟨Z1854,(R Z5646 u127 127),Z1854,Z1854⟩,⟨Z2628,Z6290,Z2628,Z2628⟩⟩,⟨⟨Z351,Z3886,Z7398,Z351⟩,⟨Z1189,Z5200,Z1189,Z1189⟩,⟨Z2019,(R Z5779 u120 120),Z2019,Z2019⟩,⟨(R (R Z2837 u120 120) u127 127),Z6460,(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩,⟨⟨Z599,(R Z4822 u120 120),Z7611,Z599⟩,⟨(R u96 Z1440 96),Z5332,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2243 48),(R Z5964 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3156 u121 121),(R Z6749 u74 74),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z746,(R Z4951 u127 127),Z746,Z746⟩,⟨(R u32 Z1582 32),Z5468,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),Z6120,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3451,(R Z6992 u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3756,(R (R Z7228 u74 74) u98 98),(R u65 Z238 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5093,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1905,(R (R Z5704 u120 120) u127 127),Z1905,Z1905⟩,⟨Z2678,Z6326,Z2678,Z2678⟩⟩,⟨⟨(R Z403 u88 88),(R Z4552 u127 127),Z7492,(R Z403 u88 88)⟩,⟨(R u32 Z1218 32),(R Z5231 u120 120),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),(R Z5810 u127 127),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u122 Z2987 122),(R Z6540 u98 98),(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨Z645,(R Z4875 u127 127),(R Z7737 u98 98),Z645⟩,⟨(R Z1488 u25 25),(R Z5369 u120 120),(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2285 112),Z6002,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3234 u59 59),Z6797,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4979,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1643 96),Z5501,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2456 48),Z6156,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3505,(R Z7047 u74 74),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3613,(R Z7130 u98 98),(R u2 (R u1 Z43 1) 2)⟩,⟨(R (R Z957 u3 3) u17 17),Z5013,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1770,(R Z5550 u127 127),Z1770,Z1770⟩,⟨(R u112 Z2482 112),(R Z6204 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z296 u66 66),Z3826,(R Z7267 u74 74),(R Z296 u66 66)⟩,⟨Z1120,Z5145,Z1120,Z1120⟩,⟨Z1960,(R Z5739 u120 120),Z1960,Z1960⟩,⟨(R (R Z2756 u50 50) u53 53),Z6376,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z531,Z4763,(R Z7530 u98 98),Z531⟩,⟨(R u122 Z1348 122),Z5269,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2136,Z5850,Z2136,Z2136⟩,⟨Z3052,Z6606,Z3052,Z3052⟩⟩,⟨⟨Z671,Z4923,Z671,Z671⟩,⟨(R u32 Z1521 32),Z5403,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2341,Z6050,Z2341,Z2341⟩,⟨Z3339,(R Z6901 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z3649,(R Z7184 u74 74),(R u2 Z153 2)⟩,⟨Z989,Z5033,Z989,Z989⟩,⟨Z1820,(R Z5577 u120 120),Z1820,Z1820⟩,⟨(R u113 Z2555 113),Z6248,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z335,Z3868,Z7314,Z335⟩,⟨Z1155,(R Z5186 u127 127),Z1155,Z1155⟩,⟨Z1997,Z5759,Z1997,Z1997⟩,⟨Z2795,Z6422,Z2795,Z2795⟩⟩,⟨⟨Z559,Z4804,Z7553,Z559⟩,⟨(R u123 (R u89 Z1402 89) 123),(R Z5306 u127 127),(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨(R Z2210 u59 59),(R (R Z5871 u120 120) u127 127),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u57 Z3117 57),Z6676,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z723 u74 74),Z4939,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1560 96),Z5423,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2363 48),Z6088,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3430,Z6952,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3699,(R Z7206 u74 74),(R Z189 u66 66)⟩,⟨Z1031,Z5065,Z1031,Z1031⟩,⟨(R Z1866 u98 98),(R Z5668 u120 120),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2648,Z6298,Z2648,Z2648⟩⟩,⟨⟨Z356,Z4072,Z7410,Z356⟩,⟨Z1193,Z5208,Z1193,Z1193⟩,⟨Z2023,(R Z5784 u120 120),Z2023,Z2023⟩,⟨Z2843,Z6468,Z2843,Z2843⟩⟩,⟨⟨(R Z614 u74 74),Z4839,(R Z7644 u98 98),(R Z614 u74 74)⟩,⟨(R u96 Z1450 96),Z5337,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),Z5974,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3179 u58 58),(R Z6755 u74 74),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z761,Z4966,Z761,Z761⟩,⟨(R u96 Z1603 96),(R Z5472 u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2406 48),(R Z6132 u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3456,(R Z6996 u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3761,(R Z7232 u74 74),(R u2 Z258 2)⟩,⟨Z1077,Z5104,Z1077,Z1077⟩,⟨Z1912,Z5709,Z1912,Z1912⟩,⟨(R u113 Z2712 113),Z6334,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),(R Z4716 u120 120),Z7496,(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1283 89),Z5236,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u112 Z2061 112),(R Z5815 u127 127),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 Z2991 122),(R Z6548 u98 98),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z650,(R Z4894 u120 120),(R Z7743 u98 98),Z650⟩,⟨(R u89 Z1498 89),Z5373,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2305,Z6012,Z2305,Z2305⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6802,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4986,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1648 96),(R (R Z5505 u120 120) u127 127),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2462 48),(R Z6174 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3514,Z7054,Z3514,Z3514⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3524,Z7083,(R u65 Z28 65)⟩,⟨(R (R Z905 u17 17) u50 50),Z4996,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z5533,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2471 48),(R Z6182 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z276,Z3794,(R (R Z7250 u74 74) u98 98),Z276⟩,⟨(R Z1091 u81 81),Z5113,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1924,Z5720,Z1924,Z1924⟩,⟨(R u113 Z2720 113),Z6352,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u2 Z470 2),Z4737,Z7505,(R u2 Z470 2)⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),Z5253,(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨Z2084,(R Z5828 u120 120),Z2084,Z2084⟩,⟨(R u122 (R Z2996 u121 121) 122),Z6570,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z657,(R Z4903 u127 127),(R Z7750 u98 98),Z657⟩,⟨(R u89 Z1504 89),(R Z5378 u120 120),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2316,Z6030,Z2316,Z2316⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6822,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,Z7154,(R u65 Z117 65)⟩,⟨Z967,Z5018,Z967,Z967⟩,⟨Z1797,(R Z5558 u127 127),Z1797,Z1797⟩,⟨(R u113 Z2506 113),(R Z6214 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z309,Z3831,(R Z7274 u74 74),Z309⟩,⟨Z1129,Z5154,Z1129,Z1129⟩,⟨Z1974,Z5745,Z1974,Z1974⟩,⟨Z2769,Z6388,Z2769,Z2769⟩⟩,⟨⟨Z539,Z4775,Z7535,Z539⟩,⟨(R Z1381 u25 25),(R Z5281 u120 120),(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2161 u58 58),(R (R Z5859 u120 120) u127 127),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u123 (R u122 Z3081 122) 123),Z6616,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z680,Z4928,Z680,Z680⟩,⟨(R u32 Z1532 32),Z5409,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2346,(R Z6063 u98 98),Z2346,Z2346⟩,⟨Z3392,(R Z6910 u74 74),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z160,Z3661,(R (R Z7192 u74 74) u98 98),Z160⟩,⟨Z996,Z5044,Z996,Z996⟩,⟨Z1834,(R (R Z5583 u120 120) u127 127),Z1834,Z1834⟩,⟨(R u113 Z2605 113),Z6262,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z344,Z3877,(R Z7353 u98 98),Z344⟩,⟨Z1165,Z5193,Z1165,Z1165⟩,⟨Z2009,Z5766,Z2009,Z2009⟩,⟨(R (R Z2810 u51 51) u53 53),Z6434,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z564,(R Z4812 u127 127),Z7569,Z564⟩,⟨(R u32 Z1419 32),Z5317,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u123 Z2229 123),Z5934,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z3140,(R Z6714 u74 74),Z3140,Z3140⟩⟩,⟨⟨Z738,Z4944,Z738,Z738⟩,⟨(R u32 Z1575 32),(R Z5453 u127 127),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2378 112),Z6106,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3439,(R Z6961 u98 98),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3710,(R Z7211 u74 74),(R u65 Z225 65)⟩,⟨(R Z1041 u88 88),Z5071,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z5692 u127 127),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2664,(R Z6312 u98 98),Z2664,Z2664⟩⟩,⟨⟨Z375,Z4192,(R Z7444 u98 98),Z375⟩,⟨(R Z1198 u88 88),(R Z5221 u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2028,Z5791,Z2028,Z2028⟩,⟨Z2864,Z6478,Z2864,Z2864⟩⟩,⟨⟨Z622,Z4857,Z7652,Z622⟩,⟨(R u96 Z1458 96),Z5358,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),Z5984,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u122 Z3189 122),(R Z6763 u74 74),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨Z772,Z4971,Z772,Z772⟩,⟨(R u32 Z1629 32),Z5479,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2411 48),Z6142,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3465,(R Z7039 u74 74),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3531,Z7088,(R u2 (R u1 Z36 1) 2)⟩,⟨Z927,Z5002,Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5539,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2475 112),(R (R Z6193 u74 74) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z283,Z3816,(R (R Z7256 u74 74) u98 98),Z283⟩,⟨Z1101,Z5127,Z1101,Z1101⟩,⟨Z1937,Z5727,Z1937,Z1937⟩,⟨Z2731,(R Z6364 u98 98),Z2731,Z2731⟩⟩,⟨⟨(R u2 Z474 2),Z4751,Z7511,(R u2 Z474 2)⟩,⟨(R (R Z1330 u25 25) u58 58),Z5262,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨Z2110,(R Z5832 u120 120),Z2110,Z2110⟩,⟨(R u123 Z3045 123),Z6580,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z664,Z4910,(R Z7759 u98 98),Z664⟩,⟨(R u89 Z1509 89),(R Z5386 u120 120),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2328,(R Z6036 u74 74),Z2328,Z2328⟩,⟨Z3324,(R Z6842 u98 98),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R Z7176 u74 74),(R u65 Z127 65)⟩,⟨Z972,Z5024,Z972,Z972⟩,⟨Z1809,Z5563,Z1809,Z1809⟩,⟨(R u113 Z2513 113),(R Z6230 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3859,(R Z7286 u74 74),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1142 u88 88),(R Z5164 u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1980,(R (R Z5749 u120 120) u127 127),Z1980,Z1980⟩,⟨Z2780,Z6404,Z2780,Z2780⟩⟩,⟨⟨Z546,Z4784,Z7541,Z546⟩,⟨(R u123 (R u89 Z1390 89) 123),(R Z5288 u120 120),(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z5864 u120 120),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3105,Z6636,Z3105,Z3105⟩⟩,⟨⟨Z694,Z4932,Z694,Z694⟩,⟨(R u96 Z1546 96),(R Z5413 u120 120),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),Z6070,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3397,Z6918,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z175,Z3668,(R Z7196 u74 74),Z175⟩,⟨Z1015,(R Z5055 u127 127),Z1015,Z1015⟩,⟨Z1851,(R Z5597 u127 127),Z1851,Z1851⟩,⟨(R u123 (R u113 Z2615 113) 123),Z6276,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨Z348,Z3881,(R Z7357 u98 98),Z348⟩,⟨Z1186,Z5197,Z1186,Z1186⟩,⟨Z2015,Z5776,Z2015,Z2015⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z6454 u98 98),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z588,Z4818,(R Z7593 u98 98),Z588⟩,⟨(R u32 Z1430 32),Z5324,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u123 Z2235 123),Z5958,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R (R Z3153 u121 121) u127 127),(R Z6731 u74 74),(R (R Z3153 u121 121) u127 127),(R (R Z3153 u121 121) u127 127)⟩⟩,⟨⟨Z742,(R Z4948 u120 120),Z742,Z742⟩,⟨(R u32 Z1579 32),Z5462,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2389 112),Z6114,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3446,(R Z6972 u98 98),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3735,(R Z7219 u74 74),(R u65 Z232 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5083,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1899,Z5699,Z1899,Z1899⟩,⟨(R Z2675 u120 120),Z6320,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z380,Z4392,(R Z7452 u98 98),Z380⟩,⟨(R u32 Z1212 32),Z5227,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2039 48),(R Z5807 u120 120),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59),(R Z6534 u98 98),(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59),(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4868,Z7672,(R (R Z640 u5 5) u9 9)⟩,⟨Z1481,Z5363,Z1481,Z1481⟩,⟨(R u112 Z2279 112),Z5996,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3208,Z6793,Z3208,Z3208⟩⟩,⟨⟨Z777,Z4976,Z777,Z777⟩,⟨(R u32 Z1636 32),Z5486,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2432 112),Z6150,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3500,(R Z7044 u74 74),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3572,(R Z7108 u98 98),(R u2 (R u1 Z40 1) 2)⟩,⟨(R (R Z934 u66 66) u81 81),Z5007,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u2 Z1730 2),Z5545,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2479 112),(R Z6198 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z293,Z3823,(R Z7264 u74 74),Z293⟩,⟨Z1112,Z5141,Z1112,Z1112⟩,⟨Z1950,(R Z5731 u127 127),Z1950,Z1950⟩,⟨Z2750,Z6371,Z2750,Z2750⟩⟩,⟨⟨Z518,Z4757,(R Z7525 u98 98),Z518⟩,⟨(R u89 Z1338 89),Z5266,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2133 u121 121),(R Z5836 u127 127),(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨(R u123 (R Z3049 u121 121) 123),Z6598,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z668,Z4916,Z7798,Z668⟩,⟨Z1516,(R Z5393 u120 120),Z1516,Z1516⟩,⟨Z2338,Z6044,Z2338,Z2338⟩,⟨Z3333,Z6887,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z139,Z3644,(R Z7181 u74 74),Z139⟩,⟨(R Z985 u81 81),Z5030,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1817,Z5574,Z1817,Z1817⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6240,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨Z331,Z3863,Z7311,Z331⟩,⟨Z1148,(R Z5183 u120 120),Z1148,Z1148⟩,⟨Z1991,Z5756,Z1991,Z1991⟩,⟨Z2785,Z6416,Z2785,Z2785⟩⟩,⟨⟨Z551,Z4799,Z7547,Z551⟩,⟨(R u123 (R u89 Z1399 89) 123),(R Z5303 u120 120),(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨Z2198,(R Z5868 u127 127),Z2198,Z2198⟩,⟨(R u57 Z3111 57),Z6660,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z706,(R Z4936 u127 127),Z706,Z706⟩,⟨(R u96 Z1557 96),(R Z5417 u127 127),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2360 48),Z6080,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3425,(R Z6949 u98 98),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z186,Z3675,(R Z7202 u74 74),Z186⟩,⟨Z1023,Z5060,Z1023,Z1023⟩,⟨Z1863,(R (R Z5649 u120 120) u127 127),Z1863,Z1863⟩,⟨Z2645,Z6292,Z2645,Z2645⟩⟩,⟨⟨Z352,Z4056,(R Z7401 u98 98),Z352⟩,⟨Z1190,Z5203,Z1190,Z1190⟩,⟨Z2020,Z5780,Z2020,Z2020⟩,⟨(R (R Z2838 u120 120) u127 127),Z6462,(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩,⟨⟨Z611,(R Z4825 u127 127),Z7614,Z611⟩,⟨(R u96 Z1444 96),Z5334,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2248 48),Z5966,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3157 u121 121) u127 127),(R Z6750 u74 74),(R (R Z3157 u121 121) u127 127),(R (R Z3157 u121 121) u127 127)⟩⟩,⟨⟨Z747,Z4956,Z747,Z747⟩,⟨(R u96 Z1599 96),(R Z5469 u120 120),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),Z6122,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3452,(R Z6993 u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3758,(R Z7229 u74 74),(R u65 Z239 65)⟩,⟨Z1070,Z5097,Z1070,Z1070⟩,⟨Z1906,(R Z5706 u127 127),Z1906,Z1906⟩,⟨(R Z2679 u120 120),Z6328,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4576 u120 120),Z7493,(R Z404 u88 88)⟩,⟨(R u32 Z1219 32),Z5232,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),(R Z5812 u120 120),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 Z2988 122),(R Z6542 u98 98),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z646,Z4878,(R Z7740 u98 98),Z646⟩,⟨(R Z1489 u25 25),Z5370,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2286 112),Z6004,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3235,Z6798,Z3235,Z3235⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4981,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1644 96),(R Z5502 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2457 48),Z6166,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3506,(R Z7048 u74 74),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3614,(R Z7133 u98 98),(R u2 (R u1 Z44 1) 2)⟩,⟨(R (R Z958 u17 17) u51 51),Z5014,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5551,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R Z6206 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z298 u66 66),Z3827,(R Z7268 u74 74),(R Z298 u66 66)⟩,⟨Z1121,Z5146,Z1121,Z1121⟩,⟨Z1966,Z5741,Z1966,Z1966⟩,⟨(R (R Z2757 u50 50) u53 53),Z6378,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z4767 u127 127),Z7531,(R (R Z533 u3 3) u9 9)⟩,⟨(R u122 Z1351 122),Z5272,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2145,(R Z5852 u127 127),Z2145,Z2145⟩,⟨(R (R Z3075 u58 58) u59 59),Z6608,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z676,Z4924,Z676,Z676⟩,⟨(R u32 Z1522 32),(R Z5404 u120 120),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2342,Z6052,Z2342,Z2342⟩,⟨Z3341,(R Z6903 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3651,(R Z7187 u74 74),(R u2 Z154 2)⟩,⟨Z990,Z5034,Z990,Z990⟩,⟨Z1821,Z5579,Z1821,Z1821⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z6254 u98 98),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z336,Z3873,Z7319,Z336⟩,⟨Z1159,(R Z5188 u120 120),Z1159,Z1159⟩,⟨Z1998,(R Z5760 u127 127),Z1998,Z1998⟩,⟨Z2796,Z6424,Z2796,Z2796⟩⟩,⟨⟨Z560,Z4805,Z7556,Z560⟩,⟨(R u123 Z1404 123),(R Z5308 u120 120),(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u123 Z2218 123),(R Z5872 u127 127),(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u57 Z3118 57),Z6686,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z724,Z4940,Z724,Z724⟩,⟨(R u96 Z1561 96),Z5426,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2364 48),Z6098,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3432,Z6953,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3701,(R Z7207 u74 74),(R Z190 u66 66)⟩,⟨Z1035,Z5066,Z1035,Z1035⟩,⟨Z1869,Z5669,Z1869,Z1869⟩,⟨(R (R Z2649 u50 50) u51 51),Z6300,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z359,Z4084,Z7415,Z359⟩,⟨Z1194,Z5211,Z1194,Z1194⟩,⟨Z2024,(R (R Z5785 u120 120) u127 127),Z2024,Z2024⟩,⟨Z2844,Z6470,Z2844,Z2844⟩⟩,⟨⟨Z616,(R Z4848 u127 127),(R Z7645 u98 98),Z616⟩,⟨(R u96 Z1451 96),Z5338,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),Z5976,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3180 u58 58),(R Z6756 u74 74),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z764,Z4967,Z764,Z764⟩,⟨(R u96 Z1604 96),Z5473,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2407 48),Z6134,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3458,(R Z6997 u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z261,Z3762,(R Z7234 u74 74),Z261⟩,⟨Z1082,Z5106,Z1082,Z1082⟩,⟨Z1919,Z5712,Z1919,Z1919⟩,⟨(R u113 Z2713 113),Z6336,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4720 u120 120) u127 127),Z7500,(R u65 Z447 65)⟩,⟨(R u89 Z1286 89),Z5239,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u112 Z2067 112),(R Z5816 u127 127),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 Z2992 122),(R Z6552 u98 98),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z651,Z4896,(R Z7744 u98 98),Z651⟩,⟨(R u89 Z1499 89),Z5374,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2312,Z6014,Z2312,Z2312⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6805,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4992,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1650 96),Z5506,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2463 48),(R Z6176 u74 74),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3517,Z7056,Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41870 ok41870)
