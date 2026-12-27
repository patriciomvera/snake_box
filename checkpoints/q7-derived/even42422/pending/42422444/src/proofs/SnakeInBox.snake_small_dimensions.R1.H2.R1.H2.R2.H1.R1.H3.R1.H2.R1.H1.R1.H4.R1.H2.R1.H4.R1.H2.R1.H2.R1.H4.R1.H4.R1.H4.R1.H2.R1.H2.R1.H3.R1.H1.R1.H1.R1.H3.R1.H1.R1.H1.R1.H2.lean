import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s13943 : Store4 := (node (node (node (node (node (lf 1335429) (lf 178125984563269) (lf 3211529) (lf 76968364245004)) (node (lf 46732801187861) (lf 5436416017) (lf 3293515) (lf 108856349114388)) (node (lf 26941055082509) (lf 1621357445551554600) (lf 878304192119652376) (lf 137447141163044)) (node (lf 12416622745) (lf 13724936101522781667380) (lf 1080966176089964602) (lf 1108019656671526962))) (node (node (lf 900812294115631236) (lf 57729259987013) (lf 3440925) (lf 76971317280780)) (node (lf 50031738724379) (lf 1761367) (lf 3490145) (lf 891820483057057812)) (node (lf 3288719401) (lf 1925323) (lf 1080953531236483100) (lf 127550328553510)) (node (lf 104466222637210) (lf 113643749955257345633878072) (lf 1135023665269669972) (lf 104466222637210))) (node (node (lf 7527046280383705464964) (lf 8634004080183119200394) (lf 3309863) (lf 882783596854001678)) (node (lf 270367) (lf 52232909840411) (lf 3342703) (lf 909811792090529818)) (node (lf 3691421747) (lf 132507191861423) (lf 1134999476013858856) (lf 107757643005994)) (node (lf 12685058221) (lf 1144052860663447770) (lf 134149076582420) (lf 12685058221))) (node (node (lf 79724190736521) (lf 44535523139655) (lf 3473729) (lf 1098962979258581012)) (node (lf 57727112241189) (lf 1679517) (lf 3416479) (lf 7453367395972985421850)) (node (lf 16376103093) (lf 7852679219) (lf 918833290969448500) (lf 1098987168514752562)) (node (lf 17114325175) (lf 140204578889967) (lf 74772293779464) (lf 17114325175)))) (node (node (node (lf 106663500660868) (lf 954873085387358340) (lf 3326221) (lf 693631311784656908)) (node (lf 14362787992) (lf 7718215763) (lf 3359055) (lf 130849266024468)) (node (lf 103365905588364) (lf 132506789159081) (lf 1116982327987077144) (lf 1098989367538040868)) (node (lf 16711622809) (lf 136355885252788) (lf 918844286085726280) (lf 909834882371895364))) (node (node (lf 10403045515) (lf 110514274869385) (lf 3359007) (lf 909804096046317580)) (node (lf 981886983952621706) (lf 12618104422856315822162) (lf 3195235) (lf 111056177938452)) (node (lf 7583703085) (lf 16980517037) (lf 810737553727979550) (lf 111056177938470)) (node (lf 4094124085) (lf 136905708437688) (lf 1135026963804553306) (lf 4094124085))) (node (node (lf 1216014783430656015) (lf 44535388921925) (lf 3195179) (lf 1044913185855258638)) (node (lf 29140078370853) (lf 67626072629275) (lf 3178869) (lf 909811792090546202)) (node (lf 7717969971) (lf 1144045712696787118) (lf 981879287706239020) (lf 134148203888682)) (node (lf 1564735) (lf 2072701) (lf 3355754529) (lf 1564735))) (node (node (lf 417813) (lf 61028197523471) (lf 3178821) (lf 3355738132)) (node (lf 101166882300040) (lf 6376087631) (lf 3539325) (lf 9002920919765170602010)) (node (lf 11437260579666835947558) (lf 8255332435) (lf 1080962877555081268) (lf 1071967769371164722)) (node (lf 1564861) (lf 1056893) (lf 1098953083654012936) (lf 1564861)))) (node (node (node (lf 1122313) (lf 179226167279687) (lf 3408145) (lf 76971317166092)) (node (lf 10330573028833030774792) (lf 12470512453668972429395) (lf 3539285) (lf 108856349179924)) (node (lf 25841409253391) (lf 136355079848104) (lf 783715955829489692) (lf 134148203888676)) (node (lf 67624193450027) (lf 140204444672183) (lf 954875282128011340) (lf 1126007667170099268))) (node (node (lf 24740957921293) (lf 1044945627757707400) (lf 3178789) (lf 1107962482066604044)) (node (lf 10478020867438799962124) (lf 5973385289) (lf 3342691) (lf 134148203888660)) (node (lf 11879702673) (lf 131957100478636) (lf 1134996726899245086) (lf 107756703334442)) (node (lf 4094074909) (lf 69827377979483) (lf 7600869301964008489006) (lf 4094074909))) (node (node (lf 783713206245908618) (lf 1679563) (lf 3457325) (lf 1125977980355887118)) (node (lf 30239724216359) (lf 1794261) (lf 3424633) (lf 909811792090578970)) (node (lf 29140480991253) (lf 13577380161131920359472) (lf 837765199141748782) (lf 909834881834975282)) (node (lf 8523341883) (lf 1711438235534524476) (lf 130849266090017) (lf 8523341883))) (node (node (lf 679987) (lf 131405532684431) (lf 3162439) (lf 134148203511828)) (node (lf 32438747504683) (lf 12987084340326780502048) (lf 900809545336029200) (lf 3355754532)) (node (lf 3825639465) (lf 66528306159669) (lf 954863187500105782) (lf 130849266352178)) (node (lf 1548465) (lf 3252619) (lf 74772294025224) (lf 1548465)))) (node (node (node (lf 110511187370117) (lf 117661570228418) (lf 3424537) (lf 76969169731596)) (node (lf 32437673631771) (lf 64327135158293) (lf 3539291) (lf 130849266090004)) (node (lf 104465417232526) (lf 8255266859) (lf 918823944650850332) (lf 107756703334438)) (node (lf 67623924883483) (lf 139654554370230) (lf 1135020366734786638) (lf 1126010965704982602))) (node (node (lf 1207006484530167821) (lf 58829979623499) (lf 3326245) (lf 1098956382188765198)) (node (lf 1302559) (lf 5973286937) (lf 3211631) (lf 1126034055449444372)) (node (lf 16174686381) (lf 13503521126143666798638) (lf 900827139132686376) (lf 130849266090026)) (node (lf 8389107741) (lf 69827243696187) (lf 8657453076) (lf 8389107741))) (node (node (lf 1187857) (lf 13758931085) (lf 3359031) (lf 84665214124052)) (node (lf 1384489) (lf 1745101) (lf 3219847) (lf 909811792090644506)) (node (lf 64324987297813) (lf 132507124957360) (lf 1135002774548742190) (lf 909835981346619442)) (node (lf 12819325103) (lf 2072821) (lf 1098986069003108385) (lf 12819325103))) (node (node (lf 5704687637) (lf 5436465229) (lf 3342663) (lf 5503238164)) (node (lf 1417261) (lf 1925283) (lf 1134996725959720976) (lf 107756703334436)) (node (lf 12416639145) (lf 66528305913909) (lf 927843788759089210) (lf 1099005860212703282)) (node (lf 1630403) (lf 3482023) (lf 1125974681821003784) (lf 1630403))))) (node (node (node (node (lf 1597573) (lf 178126521434181) (lf 3293449) (lf 76969169551372)) (node (lf 12282224793) (lf 7583965201) (lf 3342667) (lf 111055640805396)) (node (lf 11068316686594672508940) (lf 1621361843598065704) (lf 900809545872900120) (lf 107757643005988)) (node (lf 16711622837) (lf 136905641074869) (lf 1116994973108994106) (lf 1126034055449444402))) (node (node (lf 9597722763) (lf 40136939708425) (lf 3473693) (lf 1044912086343630860)) (node (lf 6107389979) (lf 48934106587207) (lf 3514795) (lf 107757643005972)) (node (lf 7583703087) (lf 16846282987) (lf 1116982328255512604) (lf 134148203626534)) (node (lf 137451705696443) (lf 136905775554793) (lf 981902377450422358) (lf 137451705696443))) (node (node (lf 7527046286980775231620) (lf 8634058123378647646346) (lf 3326247) (lf 891790796242960398)) (node (lf 270365) (lf 67626072694859) (lf 3457393) (lf 84667898560538)) (node (lf 3959857203) (lf 1144046262788374734) (lf 810742501865848876) (lf 1098986069003108394)) (node (lf 12685058205) (lf 1144052860663447738) (lf 84671052791834) (lf 12685058205))) (node (node (lf 96766755192972) (lf 61028197556295) (lf 3506497) (lf 1125984577425457172)) (node (lf 57727112241161) (lf 2072733) (lf 3441021) (lf 882790194863439898)) (node (lf 1499191) (lf 8255365235) (lf 954862087988478004) (lf 1107994367903711282)) (node (lf 17114325151) (lf 140204511772862) (lf 1098953083653881864) (lf 17114325151)))) (node (node (node (lf 9463472261) (lf 954875284410613892) (lf 3211535) (lf 693631313932140556)) (node (lf 14362787998) (lf 6107619411) (lf 3277139) (lf 134148203560980)) (node (lf 1433647) (lf 136355549880520) (lf 1134996726496591896) (lf 1126010965704917028)) (node (lf 1531963) (lf 138554908508340) (lf 954873083104755784) (lf 9002920942854914785348))) (node (node (lf 13624270987) (lf 128106595147913) (lf 3408159) (lf 1044912086343893004)) (node (lf 15944730714125) (lf 16577650887) (lf 3228003) (lf 1098989367538040852)) (node (lf 7583703057) (lf 16174915757) (lf 837759151492251678) (lf 1126010965704917030)) (node (lf 4094124077) (lf 136905708339384) (lf 1144034163059310682) (lf 4094124077))) (node (node (lf 1216014783430770703) (lf 42336231399437) (lf 3244331) (lf 1071934784022134798)) (node (lf 160531650773029) (lf 12765696389844703002650) (lf 3195253) (lf 84667898576922)) (node (lf 7718002739) (lf 1974385) (lf 1116987276527599660) (lf 137447141425194)) (node (lf 4228341815) (lf 1711438235534573684) (lf 8657453094) (lf 4228341815))) (node (node (lf 679957) (lf 100949364644900102929465358) (lf 3195205) (lf 107756703219732)) (node (lf 127555698294953) (lf 6376087583) (lf 3383707) (lf 1098962979259039770)) (node (lf 1515577) (lf 8255332403) (lf 1116991674574110772) (lf 1098989367538040882)) (node (lf 1564857) (lf 1056889) (lf 882780298319118344) (lf 1564857)))) (node (node (node (lf 1188989886728896521) (lf 179226167328839) (lf 3457297) (lf 1098955282677268492)) (node (lf 84628054252200188107194376) (lf 1744981) (lf 3359063) (lf 111055640870932)) (node (lf 61026049810471) (lf 7449960523) (lf 810737553593761820) (lf 137447141425188)) (node (lf 32439015923739) (lf 136905775308983) (lf 981896879892283468) (lf 9003083072441500418116))) (node (node (lf 42333143965709) (lf 127556839309448) (lf 3195173) (lf 1125976880844521484)) (node (lf 10478020867438799912972) (lf 8120901717) (lf 3178857) (lf 135247849734164)) (node (lf 16174686383) (lf 138554170245292) (lf 774711505823563816) (lf 108856349179946)) (node (lf 8389107765) (lf 69827377979451) (lf 76969169657868) (lf 8389107765))) (node (node (lf 927828394321764490) (lf 13758980237) (lf 3391797) (lf 1125977980356149262)) (node (lf 161631296618535) (lf 1794253) (lf 3449251) (lf 84667898609690)) (node (lf 64324987412517) (lf 16175194345) (lf 927848737299611694) (lf 107757643006002)) (node (lf 4228309039) (lf 16980599029) (lf 130850541649970) (lf 4228309039))) (node (node (lf 1946361877) (lf 113813011087502) (lf 3211591) (lf 3355754516)) (node (lf 1342130966160048171) (lf 942187) (lf 954852740864573456) (lf 3355787300)) (node (lf 3825639449) (lf 68727329415221) (lf 981884785264377910) (lf 134148203888690)) (node (lf 1515697) (lf 3318163) (lf 1044909887320375304) (lf 1515697)))) (node (node (node (lf 92919001391241) (lf 1646665) (lf 3490073) (lf 1125976880844193804)) (node (lf 50029859676187) (lf 64327135043605) (lf 3318163) (lf 134148203626516)) (node (lf 130854635831471) (lf 7181262891) (lf 927831143905607708) (lf 108856349179942)) (node (lf 94905178124558541550665754) (lf 113643749955258445950943288) (lf 981901277938794580) (lf 1126027458379579474))) (node (node (lf 95118293082253) (lf 1486246156383649867) (lf 3162407) (lf 693632413443768334)) (node (lf 10551960982613844549658) (lf 8120901657) (lf 3244399) (lf 84665214205978)) (node (lf 11879653521) (lf 13503584176538449985582) (lf 918826693899681832) (lf 134148203626538)) (node (lf 12685107381) (lf 69827243499579) (lf 107756703195156) (lf 12685107381))) (node (node (lf 82209907429036952849072140) (lf 13758931085) (lf 3391803) (lf 84665750994964)) (node (lf 26940786663461) (lf 2072789) (lf 3277179) (lf 84667898675226)) (node (lf 93091568025198314593337364) (lf 7986913395) (lf 819754099167117364) (lf 108857154650162)) (node (lf 12819325087) (lf 16980549821) (lf 134148203888673) (lf 12819325087))) (node (node (lf 29139004497941) (lf 5436448841) (lf 3162443) (lf 134148203528212)) (node (lf 26941055131685) (lf 15705063586) (lf 734172511369134104) (lf 111055640870948)) (node (lf 12416639129) (lf 68727329169461) (lf 954865386523361338) (lf 1126027458379579442)) (node (lf 1663171) (lf 3514795) (lf 639588116256112652) (lf 1663171))))) (node (node (node (node (lf 1335435) (lf 178126521466949) (lf 3326217) (lf 76971317035020)) (node (lf 14429708441) (lf 50033618231379) (lf 3391821) (lf 5503270932)) (node (lf 11879686285) (lf 136905372803273) (lf 954852741401444376) (lf 1098986069003108388)) (node (lf 12416524441) (lf 138555110105300) (lf 1135009371618508858) (lf 1126035154961088562))) (node (node (lf 10403029131) (lf 57729259986953) (lf 3490077) (lf 1098955282677383180)) (node (lf 981871590655615114) (lf 52232641470535) (lf 3539297) (lf 1071964470836232212)) (node (lf 3288703017) (lf 16040943819) (lf 1134996726765027356) (lf 107757643005990)) (node (lf 137451571470490) (lf 136905775456441) (lf 1135024764781297750) (lf 137451571470490))) (node (node (lf 1171471) (lf 8634058124478159274122) (lf 3457321) (lf 909805195020877838)) (node (lf 270361) (lf 50033349713947) (lf 3482023) (lf 1125984577425539098)) (node (lf 7717953587) (lf 1144046262788374702) (lf 837764099630121004) (lf 111056177938474)) (node (lf 12684992669) (lf 1135045110511911098) (lf 1125984577425514522) (lf 12684992669))) (node (node (lf 96766755176584) (lf 43435743043599) (lf 3522881) (lf 2550431764)) (node (lf 57727112224777) (lf 1135026967093543068) (lf 3473789) (lf 9002893898167406329882)) (node (lf 34638307680295) (lf 7986896979) (lf 963869287243235380) (lf 111056177938482)) (node (lf 499769) (lf 140204511707326) (lf 693629114908885000) (lf 499769)))) (node (node (node (lf 13221568645) (lf 1630279) (lf 3244303) (lf 9224065668171392303116)) (node (lf 1253401) (lf 7718232147) (lf 3293523) (lf 137447141097492)) (node (lf 26941189349415) (lf 136355549880488) (lf 756694358065217564) (lf 127550328815652)) (node (lf 34638576115755) (lf 2023543) (lf 1117002669690388552) (lf 9224281871739832057924))) (node (node (lf 13624369291) (lf 128106595131529) (lf 3473695) (lf 1071933684510769164)) (node (lf 85835946946058649289785356) (lf 16510542022) (lf 3260771) (lf 127550328815636)) (node (lf 11879702701) (lf 138554573144268) (lf 878304192522305566) (lf 134148203888678)) (node (lf 4094124061) (lf 136905574121656) (lf 1135043456478969976) (lf 4094124061))) (node (node (lf 96217938927759) (lf 1495239061920104460) (lf 3309867) (lf 1098956382189010958)) (node (lf 160532187643941) (lf 12765696389844702937114) (lf 3252619) (lf 1125984577425555482)) (node (lf 1482805) (lf 13577380161132323209264) (lf 1135001675037114412) (lf 1126034055449444394)) (node (lf 4228341807) (lf 14020102025499227619388) (lf 3355787297) (lf 4228341807))) (node (node (lf 417819) (lf 131405532717255) (lf 3293509) (lf 111055640756244)) (node (lf 127555161366664) (lf 6376054815) (lf 810737552788455440) (lf 1125984577425915930)) (node (lf 3825655849) (lf 7718199347) (lf 1135006073083625524) (lf 1126010965704917042)) (node (lf 1564849) (lf 1056881) (lf 891787497708077064) (lf 1564849)))) (node (node (node (lf 1188989886728962057) (lf 113263121064130) (lf 3490065) (lf 76969169698828)) (node (lf 12349284488) (lf 64327135158341) (lf 3359067) (lf 5503336468)) (node (lf 61026049810447) (lf 7449960491) (lf 837759151358033948) (lf 3355787302)) (node (lf 67623924949035) (lf 139654621749462) (lf 1117004868713644108) (lf 1071967769371230282))) (node (node (lf 42334217805837) (lf 1663051) (lf 3227941) (lf 78068681179150)) (node (lf 10537361549) (lf 5973385241) (lf 3211625) (lf 137447141425172)) (node (lf 11879686313) (lf 1957999) (lf 810740302842593320) (lf 111055640870954)) (node (lf 4094009373) (lf 68727731871803) (lf 76974471397388) (lf 4094009373))) (node (node (lf 927837190414786698) (lf 13758980237) (lf 3473717) (lf 84664811470868)) (node (lf 161631833489447) (lf 2072795) (lf 3506553) (lf 1098962979258712090)) (node (lf 64324987412501) (lf 16175194289) (lf 954858789453594670) (lf 1044942872669356082)) (node (lf 8523341855) (lf 16980599029) (lf 137447141163041) (lf 8523341855))) (node (node (lf 3557007381) (lf 130855776895118) (lf 3260743) (lf 107756703236116)) (node (lf 1342130966965354539) (lf 23757471850) (lf 981874338628845584) (lf 134148203560996)) (node (lf 8120639541) (lf 68727597867093) (lf 1135007172595253302) (lf 135247849734194)) (node (lf 104466222612656) (lf 3350935) (lf 1071931485487251464) (lf 104466222612656)))) (node (node (node (lf 110512261177481) (lf 44535120453701) (lf 3375389) (lf 891789696731332620)) (node (lf 3959660571) (lf 12544308436063486623764) (lf 3408225) (lf 135247849472020)) (node (lf 130853696299150) (lf 1958123) (lf 954852741669879836) (lf 111055640870950)) (node (lf 138001394393243) (lf 113643749955258445950812216) (lf 1080980469741125716) (lf 1126034055449444434))) (node (node (lf 6346382602072256233604) (lf 1486246157188956235) (lf 3211559) (lf 78070828793870)) (node (lf 10671579279) (lf 1794139) (lf 3285391) (lf 84665751076890)) (node (lf 16174686377) (lf 140203907735759) (lf 954855490918711336) (lf 135247849472042)) (node (lf 12685107373) (lf 67627683373115) (lf 5503197204) (lf 12685107373))) (node (node (lf 82209907429036952849072136) (lf 1679501) (lf 3350935) (lf 882790193923571732)) (node (lf 31338833174565) (lf 1745053) (lf 3375485) (lf 1098962979258777626)) (node (lf 12617973941) (lf 8255348851) (lf 837768497676632116) (lf 1044943972181000242)) (node (lf 17114325179) (lf 2072765) (lf 74769206771720) (lf 17114325179))) (node (node (lf 46731190542357) (lf 7583965261) (lf 3195211) (lf 3355787284)) (node (lf 33538124898341) (lf 1908841) (lf 810737553325326360) (lf 5503336484)) (node (lf 16711622839) (lf 13724936103172250681428) (lf 963872585778118714) (lf 1099009158747635762)) (node (lf 1613893) (lf 3547567) (lf 639588118403596300) (lf 1613893))))) (node (node (node (node (lf 1597579) (lf 918844288368394372) (lf 3293453) (lf 1098955282677137420)) (node (lf 14362591384) (lf 6107603027) (lf 3457357) (lf 127550328487956)) (node (lf 12684992653) (lf 136905372803241) (lf 981874339165716504) (lf 111056177938468)) (node (lf 16711622825) (lf 138555110105268) (lf 1144016570873266234) (lf 891820483862380612))) (node (node (lf 13624254603) (lf 57729259970569) (lf 3522845) (lf 1125976880844259340)) (node (lf 981886983818403978) (lf 65426781003847) (lf 3162467) (lf 108857154650132)) (node (lf 3288702993) (lf 16846250187) (lf 1144003926019784732) (lf 1098986069003108390)) (node (lf 137451705688218) (lf 136905641238713) (lf 1117012565295038554) (lf 137451705688218))) (node (node (lf 43433863553039) (lf 1679437) (lf 3162411) (lf 78070828908558)) (node (lf 270353) (lf 67626072694811) (lf 3506545) (lf 84665751093274)) (node (lf 3959873587) (lf 1080995317913600174) (lf 954857689941966892) (lf 1098989367538040874)) (node (lf 16980091053) (lf 1144052309766652090) (lf 1125984577896005658) (lf 16980091053))) (node (node (lf 221205) (lf 61028197556239) (lf 3547567) (lf 2818867220)) (node (lf 89464347826477860678565896) (lf 6376087639) (lf 3506557) (lf 9224254827052323602458)) (node (lf 65424633258023) (lf 7986896947) (lf 981883685752750132) (lf 1044946171204288562)) (node (lf 96718788214909369626001440) (lf 140204243271870) (lf 74770146426888) (lf 96718788214909369626001440)))) (node (node (node (lf 13221601413) (lf 179225630408775) (lf 3293455) (lf 76969169682444)) (node (lf 10330573028833030774804) (lf 7718264915) (lf 3490133) (lf 107756703334420)) (node (lf 34637770743847) (lf 131957033337000) (lf 774708756574732316) (lf 130849266352164)) (node (lf 34638576050203) (lf 140204444672215) (lf 1135017068199903304) (lf 1071964470836346948))) (node (node (lf 1155085) (lf 127556839325892) (lf 3522847) (lf 1098955282677645324)) (node (lf 10478020867438799962132) (lf 5973401685) (lf 3309923) (lf 130849266352148)) (node (lf 11879702697) (lf 138554573144236) (lf 981874339568369694) (lf 137447141425190)) (node (lf 4094074925) (lf 2056315) (lf 1144052854756982908) (lf 4094074925))) (node (node (lf 113810124972175) (lf 1495239061920055308) (lf 3326251) (lf 1107963581577969678)) (node (lf 160532187676709) (lf 16846119067) (lf 3408249) (lf 882790193923702810)) (node (lf 33538661834789) (lf 13577380161132323012656) (lf 810743601377476654) (lf 891820483057057842)) (node (lf 4228341791) (lf 1711438235534573628) (lf 137447141097505) (lf 4228341791))) (node (node (lf 679963) (lf 131405532717199) (lf 3342661) (lf 5503221780)) (node (lf 127555698237576) (lf 729169) (lf 837759150552727568) (lf 9224470999834437779482)) (node (lf 8120639543) (lf 2007157) (lf 1144013272338382900) (lf 127550328815666)) (node (lf 1548473) (lf 3219847) (lf 909801896485994504) (lf 1548473)))) (node (node (node (lf 110510650499205) (lf 117661167575234) (lf 3408153) (lf 1098955282677284876)) (node (lf 1269787) (lf 46734814781461) (lf 3391835) (lf 127550328553492)) (node (lf 61026049777679) (lf 8255266891) (lf 900809546141335580) (lf 5503270950)) (node (lf 67623924949019) (lf 139654621749430) (lf 1135019267223158860) (lf 1107996566927065162))) (node (node (lf 1207006484530069517) (lf 50033081294923) (lf 3309861) (lf 78070828662798)) (node (lf 12684861581) (lf 8120901705) (lf 3309929) (lf 1099005860212703252)) (node (lf 11879686289) (lf 62129856929839) (lf 837761900606865448) (lf 5503336490)) (node (lf 8389107757) (lf 69827243696219) (lf 3355713556) (lf 8389107757))) (node (node (lf 927837191354310794) (lf 1679557) (lf 3506485) (lf 84664945688596)) (node (lf 161631833538599) (lf 1794205) (lf 3187075) (lf 1125984577425588250)) (node (lf 31339638464533) (lf 16175145137) (lf 981880387217866798) (lf 1098986069003108402)) (node (lf 12819325111) (lf 2072827) (lf 107757643005985) (lf 12819325111))) (node (node (lf 5704491029) (lf 1071970524325265550) (lf 3293511) (lf 111055640772628)) (node (lf 1342130966965370923) (lf 1925315) (lf 1116982327450206224) (lf 137447141097508)) (node (lf 3825541145) (lf 68727597867061) (lf 918836589504331834) (lf 137447141425202)) (node (lf 1614019) (lf 3449251) (lf 1098953083654127624) (lf 1614019)))) (node (node (node (lf 110512261243017) (lf 48933166964805) (lf 3391773) (lf 909804095509250060)) (node (lf 6107144219) (lf 16443416773) (lf 3440993) (lf 137447141163028)) (node (lf 130854635823246) (lf 2056427) (lf 981874339434151964) (lf 5503336486)) (node (lf 138001528610971) (lf 113643749955258445145505848) (lf 1117009266760155220) (lf 1126035154961088594))) (node (node (lf 7526974222789667537028) (lf 1486246157188972619) (lf 3227943) (lf 78068681359374)) (node (lf 104464276209806) (lf 67626341195859) (lf 3309935) (lf 882790193923653658)) (node (lf 16174686353) (lf 140203907735727) (lf 981877088682983464) (lf 137447141163050)) (node (lf 16980091067) (lf 114248139087094465260372026) (lf 134148203487252) (lf 16980091067))) (node (node (lf 82209907429036952849055752) (lf 1695823) (lf 3408193) (lf 84667898478612)) (node (lf 22542605918217) (lf 2072781) (lf 3391869) (lf 1125984577425653786)) (node (lf 16376070325) (lf 7852679251) (lf 900818892459933748) (lf 1071965570347876402)) (node (lf 12819292335) (lf 2089087) (lf 74770146295816) (lf 12819292335))) (node (node (lf 46732801155093) (lf 5436448785) (lf 3244363) (lf 107756703268884)) (node (lf 24741897609229) (lf 66527500509225) (lf 837759151089598488) (lf 134148203626532)) (node (lf 12416622761) (lf 13724918087124272185396) (lf 981886984287633466) (lf 1126030756914511922)) (node (lf 46734412161093) (lf 3178761) (lf 76968230027276) (lf 46734412161093))))))
set_option maxRecDepth 524288 in
private def p13943 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f1a434c7fb0195134608984d08fcf07dc3f3480984422022218c0ff0861200e1108803041d0eae18e834282fb05f41d54867803e061404a486584360c3a431c4df08bd21860b380d48c5f181414d862e90bf01a4356485d80d61a4242dc2950cf5216603486a2908f099411d4843854e0842241c847090513061fa84c0845b08b4421485782fa0ea242ac21b01b2202221ac0690c090fc61f8843490170af4123880a81830bac06044c584361312429c07b012521463e4884490331eb417a847f08da2062427c21b042920b617a82651059213619184c8909702d4052484980d61a3a423c3f501e5211606f80ca90870034104484180e220fe0358672907b044406b483b80d6180a41cc153019d20de3d681110f5e03ca412c0df0879207e110821090330814143823c902b044407947f380d61a623f0c19d033e07d212cc259041519a61118210898b131410a44eb80d619a2270c0e5019513663e980ca89af0f541e244c983ee0bea262c25f047512d60fc87f28967053406742cb84ca084a060c0c1059502b606180ac8937030c40c449981862052233c0c30fc1117615a882482470fb4091441387d2207a1d0c3eb08250e7e0618498873b0fac1d0439b87d60e7a1a8c3eb073502c606180b0815f030c05740b3818602ca063c3eb0739017e063805e80b7031c02d434d87da0d32062c3ed06a1024e0628092811f031404743cd87d20f321e8c3e907a10f2e1f483ca879f0fa41e7434f87da0d3a213c467084d102622e8408880b117420244078936101a201c49b0805121e262848688a31314228449789c2125a242c4e10909116e270845a892b13ac24a44af89b212d2200c4d90801127e26b84c8893b135c25942f5895e0bd2178c49f05e1118e24e82f083cf118c0f3446188c2079a227c1f7089d02ee06080ba80bb031c02e44a38366128a103c1f7040d09060fd8240841707dc105480b863608f210bc1f9042d08560fc8214848b07ec122424383f6090a252c1f7101511960f382f1094a11923fac1e708ce11923d3c0bd00a51e7e15e87f48f0b09c410c40418046018402044bb81c2035202bc02900ad0d8e1b184bb0f0a0db43cf44bb86d20dac3ba436386ca0d9c1b18776823f0bd43d384ba823b04740f6811e906b083c419c473086510c621880ca894f129c17a446988e2135c2344805900a083a401c80304011fd605e87f48fef002c3f947d982c60a843ec44cd899a035a207c49b081d136e07180d4897b12f426d47ab8f561f7a218c2f50fee10c2418c7a308d520be3fc8204905b11dc109482b817a022a256c4ad05e91f3e3e780d480af02f402b482988fa0cec25cc4d909711f663ec80d6896312c417a44a989520bd2413c2a104252096061807d02ee024a411c13700c520861898339047612fe24084be8247048c1a7481f83720f3a405c00d1015207618e8348885f07fc13d824e87fb030c0d680a1015d0b2e05d82cb07fa10ba40dc0c7006602ca263c0c3036a00c405944a387d20dec1e8446f88de080a20ac4c709461052048c0c50121206624c881307a1205e0fc800d0452081a40ac1b907a202bc409c4e7084b128c212480f8186024c20f80ae88d311a410244d382ea030c15d807b011d11162628444891f0314407441989a610621fdc3fb091d116627584588fd7030c04d82eb0fd602c2408c4d50837128c20d48018056002224cc1b90165104e1bb880087f30fe420943fd87fa1262214c4eb0851203e049841f016520360138008901708b410347b38f660bd2225c2f50316112a3e3c2f50f8e08ea404c20108df11bc065441f883e138420b44c387f2130a016c02d0011201e10888058406200e3dc8470900306cc1e847ff899e137e27084de8ffb1eac07a47fb8f960352237c43708db126c2364439887211bc10247f985ea11a43fbc4d7094d1fd601480a88fe7009400443ff89ae0ffa3f8c02900111fbe0ac80ce8fdb0c1c1d6421983f208623d4c1f705a20b4c105445f88be079a268c2f50f5203ca104c1f7041112961fe84a487ef0fdc26847eb85e2107c270849c815b1f9405644a187f61284178470b8e260b14385445383ce114c270845e8c33065c30c47e9863e0cca3f3c31f05f51f9621281e707f6118a0ebc1d7034110f617a843d01a51f860dc87e0899b012c21f840d899a10321ccc3e107311f8e19182fa8fc30fa40f380b308be12ae270841e892713ac249448989d6122223bc49b08ed112e25583f187e2112a3efc11101ed1f7606980cd0f971f2421d444f80461f2a1fac3f5089d11be1fa846e8fb70c6c11f87bf8f7e03da221c3f508851f66221821307ea11e2205c4d908151f5e23b849b08811f0e3e182f488ff133423f47d587ea10e23e9c7c9088d1e8618a87a0891b126c246448b897a122a3e8c11301e51f3e17a843d887a136425447cd81c203323e5c00f00111f2626b843087e70fcc11e47c78f4e11fa3e2c061004601523e1c4af0f83120411f47bf889a120624d848087e7120417a83f3095d1ef6131823f042611cc23e47bb847a11ee102847b0f73135c23443ef88920fbc21e80d28f6f008c00447b58f4a03da3d9c4a908e71364239444b889603d23d8c2f50f5203da3d7c4cd08951eb625582f48f431e843d5c2f50f53112c3d3c4cd09551e9622487a389b210f23d0c11301ed) (ReplayFast.packedGroup 6 0x138c1fb8419073a0bf417f851704660044048407386de0e7c20f85ad00e606b220fc36f00e604aa1cfc001000a141c28581b907a2139c21280b1012e02840d08302859b169c2d6839f084a139c20983af076a068c2c141ad8186001417c83eb0576107c2cb85a90a8206b41d783c1078a068404b80a5059a09d42cc41ad8b5200140d180a70b0a1b0436481ad01be123a20fc41f073d1cae1d783b50d821b2406f853684eb013c19e8274859b0ba413c82cc8e530ebc1da81a30a291c961a0811a8e170a7c0af4707858a0b0c40980ae8dcf0ebc0d146e385f20b6c2f4c2d90665021e05e80868bcf03fc06745dd8bee179c2f481550bb917de37185f702b2177a371c15302a2178a1e3c323078d176e1ec838a89170b0c3e144758dda065436d423986be0b2c238847508e61ee424584a9040a08e443844c1805613022ecc0bd1056021c0bd80948baf003440045bd86361efa2ddc02b0eb114b606f80cc89ff13fc3ef4501863603ca27fc7a51079125e3e080f288f3044443c44398fde0a6c21c44578222034a22ac11304c6120a09dc221100d019609d806488a306640ca86bc87f707ac19bc1e902b900b60fd802c859b08dc231849705990c3e1a9830e860713fc2808008838b071408442118a5614b400441c38ffe0e720b7c16f0bae16f414d85da82df05bc2dd82990bb105be14a82970b7d04a60e1815c8247038411088030422083c402827d08e211e423987c9093a110c066830301aa034c0d7816f05660de40a0807902b6115422b84c307f6048c14e8337051212a2081c12908a2130c081811302451b8616888a88d97037c3ee46c38d861b2c16282c70f191b2e3c882c90f111b0e37386e305861b82360c6cb0d8a1b0c16186c08d971c2c16482c70e0d1b26364872f0d960b2439446c98e4a0b1c16186c88e4b1cac36646758e5a1c9439382990ce91cb6396885b0cf11cb614d82970e590ffe1ff80df0ebe005238bc1db03451c560b081a303b60292104c7170e29081e10482d9040d1c5e038871689230a5424841178222045c39c432783f60c9a095c3e902551e761b6879c8173002c03080208153012c15e818b017202a23dbc1f90f6d23761e983c091b70384434480183f6200219cc33910c91fa61e987e886170d4c18548d987a60cba432c4730f46083c43280d287930f2407c8332864b0c9417d48d789be0f42190c32105f5235618d83130e71219606c886491a7078c1f348d1827603aa19cc34b0671233e1e083c503ba0682466c3d30715232e08a80f68e570b14395438987460e2416d838687130e8c1c4439587460e52464c271026509061928240918f086c43948c58326065c37b4327864e0bea3bac77506b61dca3c2c2ab0f09124614d8684884f109c2484437886e13162368481098a0802409c8130825222e030803e8f97038408987ca8f8b222c3e2482784be209a1e3c3e1078d230e07088ac8f971f2c43f4495892a0f3a460c2971181181e14b82950c0d1a2e0a981510d15125626e84950599230614a868a8f3b0d841b5879c8f371dbc1b5879a807b018401e48bf8446083a329c64706d6194a328c36906da194245ec29508dd19361af836d0c9918e6111889684db091c417410784da18e40a8864c820b041c08281f48c8b191418d863e9177088c10148b985a20b6412148b7863608fa449c10b01a509b60a981590c690906136824105a6091210bc22b042d21b6155821690970884436449b80d618d224cc025109504ae0dc849a80b704ac02d41f3836e224a077c3e9093103b607781f301d90d0e1918342868f0c741a3423b863608ea3f6c1870fd922d60f183e2882b06241d6430d844e080a12ac3530619016e141805b082a095208cc12d0231077e0ef8118888b07cc0f8815c81cf118422280e689a30c5426848b38f46051c06b48a7863a0d4c1a244c184de229a1a7c4c106750956095834e804f0c8401382550485202607088089163044424144d785a6135a457c8af0ce20a5c38248af852a0a6433548ad81fe032a1f8c2f307e122ae0e0815c91530c7c26b4259801e0962453c3250489229600587b686870f841a147cb8f96032a451c4e707a1227e0dc83cc86230e8c188475f8f721f24101807f019904ce1158214825f04bc099830c84e707e40fd827285e309241784759864a09bc1204269913e1d7c13382690eb11d7e3b482650ebd22860f180be913f192c32182630c892276099832e9137092c100475d844e08023aac75d04461d5244cc267047d225e14d8202912b091c102485190a210ea25bc433108908461108301041e11dc25b408d88e610043d18211002a0354150808d02c602221c9c39310ad224e01a88918162204c1e7488f83120252446c13f00c9107e20f808e868f0d4c1a341a786a60cc20d2c1950332196a0b0c1a503d2069a0afc16103de057a08fc11f06750fc61f880ce9117097c107488987f2108a1f9c2c307e5221e07180d2910b00a43d34041801601023e3c24b0f8d220e18e888183f20bea3dfc7bf047510b61fc842c90ff0384069487d82b2033243dc0ff0fdd120e18d848290f3038406587cb01a5120e241823a90ef0c7417d4875862a03ca439c247040121c61af8295052121be08980d289b3136407a4017802e0192436c7f904051f063e0844c84330aac10c486b8636)) (q (ReplayFast.packedGroup 6 0x1417c82d905a2159c304816105a20b640188513000a06f40ae80a50e2e04a601885610ada06e41d7819d03e6104c2a184e702fe109401780b0815701cc018800505f202ac094829311720b6416881690192054439186c70e3a0e1c14f80a7014a0ccc196831b0e32062c0de81db027203d40d181f5089a0f041d3846d06b21c84101833d0442086c10a871a82d300c400282f90ada144c2b381b907a2139c21280b1005e03fc2a1817f037a05861e2855d014e0ed4366412980620e2c39181510ac604a412b8674825300c41c58001041619d2055c0730062025c09481510326144c2ae80ab02ba0e2c2b1861704b219d20aec16105f20b6416883c103ba06840abc1bd066504a60188001000a0be42e587230b920e2c1c388b905b20b4438f871d06660cb416281390a3e16a42b381b10156055c03d83d10c2a141c26e84e9007e223c0c4845900c204140e487f502d204842b981df0aad01ce039810180da19ca05fc38b0cf5028e17c80bf066619cc042c0f90062064c0a980850aba00bc02740738062001417c8073011e026405f817f037a028c16883c5014e1b34363819502a61572051c36f0062000410580a2817f0dbc01882d904ae028e33a867302a6158a04cc03105f2180407f85430a9a0dec2f48546811f00bc000800504ba010c07c8673010b00c40a9856d0a2606e4059842509ce104c0ca831901ea111c3e4883880e70004002807304ba010c07c8031000a0be433d86570ce60e2c45c82d10cf219dc053836d0636112a039c031000a0be433d865707160b64168833300c7029c027c1bd02fd00c617c80730466057c1c281830daa1b8c018403d8a8203bc28640318daa0b4c094803d010a023c01883b50a3e013c0cb8199015619f2027c6d505a601cc042808f00620ed42cd81290a3e00f40028549014e0a1c0af836f0506095c07782970d9e03fc35f4031811e04a436a82d3050e152401e8085014602fc00280a70afe145401884ef009e094436080ff00c5013e2bf8001000a0be416482c70156026c10888a1009e0914354408f82521b5416982870a9200f404280a3017e0014053800105f2023c04c857f0a2a00c4055809b09de0844450868d009e03fc12286c081330a1c00281290daa0b4c2a480a7007a023c04c806d0e7d02fe00280a70a4e16ac2c380a1076a023a051c08502521b54169854901460ecc1d8857e81470a1c04281b707d200f400281290daa0b4c2a480a7046601cc0af838503060dbc0c083cd09d2023c051857f0a2a02ac34680ff04a21b02051c38505f2074404c82090b9e1bdc08080a30fea147c06e832f006214fc27a830711a1026607f81930e01021601e800502521b541698549014e0a1c11985250b0a16a405080850b5e0eec047c6d701fe1b12042c23300e6168436a82d30b5200140948549014e161429280a105060a142d2815f070a060c1c7833707c500f600281290daa0b4c2a480a7050e08cc039815f070a00f429285a10b0a16a40da80a101620a0c042841d057e0a141dd84290b4a16bc1c783e3116a072405d8530807b04a436a82d30a9201cc047803d0af6166c05083b50109023e00281290daa0b4c2a480a70a2a147c1da825d0c35021600281290daa0b4c2a480a704ba183201ec287036e1b54169823300e6057c1c2818307ca00f40ae81e9010a0ed41d9852f0b56073c04c83e301620e3c20e85a308520bb405d4085846601cc0af838503060f9401e815d03d20a1c0db81290daa0b4c2a4857f0a560ec4175809b0b0e02c41f1841d071a0e3c249857d050a0abc15440638da20b0c369403d87ca0a1c0db800502521b541698549014e08cc039815f070a060c1b78181000211140ae81e9017e018c0428253007a03a40478417095602c405982b50c31023e0bb83b50a0e023c29f42b58142065c0cc850700fa19f20bbc001000a15fc18185370e561172042c1b7010a107a047c07d056a05dc047441f8002001405880b3083e186603e8302810b06dc30c4063800a04a436a82d30a92029c119807302be0e140c1815d03d202fc14381b706de060404a8085007a018c0588619884a228a031c23300e6057c1c2818302ba07a422283e5050e06dc1f4800502521b541698549014e107c2bf857d07620b2416382af0b0e018c314441f883e18621f2c287036e057c1b7889f09ce10941f2461b88ea186a01ec001000a00f2143c6d505a604a4119818100e615342a386e9050d152600285488dd308cc36a807302be0e140c182f90dc7135c0dd815c850f001414385450a9306ec38a42878a92143c002818b01420ed405382870dd91b5611981810c130be41994475883e189c0c9860c883f06640ca860887cb01dc0594129846601cc0af8385030604a21c1c0a107060a5414143cb8b4215ec1fe83b510250a0e23a86d280c7001417c82bd048a0f94137833d00c602fc2c084ef0a560a0c01887ea8707028437786d5032a1b7217fc6e90dd60b0c377423387b2057a0e0c51d03fe146200fc01f01d106b62a380350b2106060af83d9038201cc1c2818302b905fe17c817e80e70be416c82db00e600bc37181c102ff0cb409c810880e70b4438582dd05b60b6417c8005117200040af8333065a0dbc1c188ab038204e40f5816b02fe0604084803f00e6147c29284fb0a1a148c39482bb0796) (q (ReplayFast.packedGroup 6 0xb5428f82f9000a090c28980d907ba0f64198804f01f204d405381090d8600fc0e080cb00b2145c219801d0802004c2ee40458062000400282f9008a0b5416d82df0486082c02685130a3a143428c851f07ae03240b8850f038e013c05385150d9206a406d80e1011e0ca429083ed013e130c23083d902dd027e13e80c4811f0634056404d809a0b541eb808f037e013a047c3d705aa0014053800105b60b7c10582f9000a0b5412183d900c6020c0d280770af615fc17f865d052a197a041c69f02a61ae203bc1a50afe0b2416386a880c705440ac80810ed61e0c36e82c90b35013600082db05be082c01882f9000a0b5412185630ace0134053855d07ae1b0c1ec8382809b0b540df83d7009d011601882f900c601dc16c82d1008a01342b685130a6a06e406180db01ba0384041808f0137055c027408f806215b41f482f9075e0f041e781dd09ca13a426187f5021e153c08d8335067e0d342b440838062144c0f681f1009e01ce0d0809702510136022807705a20b6417c80051172018c02680db01ba03841998001000a0be40de817f009e00bc01f83af078204dc0ee81f503420cb404b80a500e605440a9814f010602c4095841d0842165c2d4848907ee023c1ac88d3071a0e941a885ac811f0cd419f833d0ab2023c2cc408385f20cb429285190a3e0f3c26e84e309120fdc0418359066a0cfc19e85110a36023e088810481070d4c469838d074a0d44291407385f20cb403985250a32147c1f481b3079e137c041835302361444089810f0ba2117a041c3590ece0cf411b851a80e70be419680c3036202c421284ab09ce104c2cb85a900e60d4c19e8767046e1662039c11b0ab2044c08785d308bd013617c85410a1a06cc0268609037a013c1d783c1079e077427381a1084a025c058404f800a1c52026c02f01fe013c299404580ee0b440318031000a0be41e280a7008a14d42a0850d0a6e14fc05083b50dbe05440a98072808b0be416c833301ba036c1688031008a01342b685130aba06e4047818d0105013602282d905a2036c06e8005014e04b42c285150afe15dc0d9804d02a6196c04f8514809b030c1f48001000a0f4409580ef09d200bc019809b0fea13bc108810f104601342a8412d800a0b4405382f9078a06a40418193032a198a041c005014e0be41e280ad01060fa4047851f076a0f3c2ea8862811f0fa4061845f09be12ac2098199015d020e29285a9018602841fe85c30fc9011616c82d101b603740418005014e0be41e288b9006201142b685250b0a16a40a880a10db21b7c16186da808b037406d800505a2029c16c803107d2023c06181b9008a15742b380a1076a104c36f84e9031a1fd2022c3e901c2037406d815102b20f4426e84e509d2122426187f5021e02b42bf85770aa2040408c812d066a01141a685810e4a15e4082c2e904f208dc13540ad831e064436f408f800a0b4405382f9117200c428985150a3e05441da876d0dbe0b143bb408385f20f1401881c903d205fc0178083011e0fa405685130a2a147c0d9815102b20ed42ea886307a102b61f48031018606e422f84df09560f4420980b102b206642ae408f800a029c018856d0a4a16142d481b102a2030c05085c30fca02c2041c005014e0be41e28031010615b429285850b5206c405080ad0b8e06542e14083800a029c01883e908ce144c28a851f03660ed41e784e90fea17540c985c480ef018c01882f9011e01dc04185a10a3a14f42b180db01ba0384064815306e61a5c2a381050796166c169832d06a605762688698820b030c0dc83e9037a02fc04b80af084a139c0f3841303921b9a05fc1d7034215c40ec80d10aa9020e03b808f010602ac34782950d2902ae00082570415020e03b808f00620e2c03181530ada144c29a83e903720dd406d80dd01be15ac055855b0726215c1c885650ade0abc03680c3006202bc407842509fa079c04181d50a5102ae06e80db018606e41f4816503ce109403680ae80ef023c01881590a2601dc2b1408f80c600c404780ab0a6a1434040853c815700c406d80dd01c202ac05f856d0102168205fc0c300620fa40dc83d109ca13a426187f50392043c082806907160be43bc80bf0236040444e41058a9e02042aa4101825a046a05fc33506a60d342b480810b3902ae07080df00620e2c289851d02a217dc3bc822d0eae026614b8772811f00c4000838b00c600142df869b0b8201cc06d80dd01be178c04785130a4a1474064814f0946143c27487f50392043c0c685110a2a046409681bd02120974445408f80620e2c06f80dd01b6170434d85bf011e15b42d080c9029e153404c80af0842109420c81e708ba07240b2810f031a142c2ba85590b0a05ec09681bd020a042204cc097032616140de81a103ae07642ba80d10ab1023e03680ee80e71504286803d0256025c0c9802f01fe14dc29981bd034207b40844063806201cc29a85410a1a018c29e808106f602fa031c03100e614d42a081b30a1a001417c88b905b20b4429d853f00c60f442738425011e0544391871d053e1c6438f824b058a02c2047c03100e614d403181010079018e16882d9000a05640518153011e1b1c031809880e700c403980ab02b215b4289816100ce05720b0c36f0062158c1ba807d0ad613f44478415045a19d20aec0310ada) (ReplayFast.packedGroup 6 0xec1c5856300ee0b84105806480fb233c3604077807600c42b1838b003601dc172807b84ae019203bc01b00021ea4032407388a200f2032c8af0e061c4414d866e807b1c0446286c48077006c018800505f20b4416e803b0aba00f405383c503260654362403b80620b7428982d905a20be401d404d800a0be405383c50d8100f62ae85130ada001417c8567014e0f1405083b50dbd006e02682d105ba0b6c16c82f9000a22e400d801d041200c41968333027201940a881530d161a0c1c3868500e605fc0178077058a0b0c32c868d014e1f840c383a7007a038434340778a3e04ac2d44073800a06f4053806f0cb1019600d80638cfa01ac39b404d8036007400f868b0e76056433e401f8062176a00ec031003e01342ed801c809b00c400f8563015612443a082990cfd007e01882f905b20b6c16e82d10a26007c01dc0630665007e2b385130ada001417c855d078a029c05083b50dad00763a48031000a0be400e88b905b20b6c16e82d10e8e0ccc28985670586018c1e2874c803b00c42b180ab11821d0a00dc0310002001417c801b05ba0b8416b82e30716082c121832d066604e40e2802f007602d400e85630ace007c0268065052e1aac162866080cb1e2c16286e4809b1dcc022c0690d61007e00d82e100620b7416b82e307160be4199832d02720714017803b016a00742b084ed04fe000410585630cea15b41ba856b0fda14d406d80df01c2017c2088485085e093c2af829505360c14356401d85f200141218001041600740ac81530d2a1a3c349865b058a0a542cd401d85f20014121801f008a00743b981510d610076162801c808b19840a886dc803f1aac0a8876a803b16a42cd859309ea06cc1e8827f09ca121c127829700e21a6a00dc01f003a013417c801b05b20b44199804500c70be40de804f0782077403940458062007c00e804d05f2006c1688567000a15b40dc855d078a029c05083b5079e1b7c273842500d202ba00dc01d009a00c400f856d008a0be41c580ab0ac6006c09a8077021201940f481ef01d6018c19685610fda0c241a9856b0abe046c1ba81ff0a9e1c9c089879280c700c4169825100c501de0188563071615b417c802f04ba0cb403b87ed00f5006e018801f0ac60074026838b0ada011417c832f0a86006c3f680ff00f713f42b5807d06ea04aa032c13500c9006e018801f008a219c2af8185012a006c27682810022158c00e804d071615b40dc82f9065e150c3f680ff01f615ac02f837511ae1042032c1bd0211018e2b3800505f215741e280a707061b0a00fc01d009a0114018800505f2007c196832f05b20b4c12e8251026a04241c581bd00ca0f14053806280ef06140008005008600fc09a801b01d1019600282f9065a0cbc16c82d304ba094409a8109037a0f140538083034a01dc2c2857b0afe0dec17f401f803a013402280310002001409e806500f6061400f80e901d6163c00d82fd060e13e42d68387056e01fc0a881590102168416c8597007e00cc312407f82ea13e40d8807f073a133c255881b098e165c195854c80ff13e4000800502a60de42d082d90b2e00fc019860280f700740268065008a04f40d8850b02e601ec03f80e901d6004417e83070b5a0aec4078093091e0d4c20d80ff09aa15341cd839d065602141ad815d014501fe00e8065009a142c03d8173006201140f78179030e15d42d68387057601fc34d867b02ce134c40880c680ff0aec03d817303620be40a9837906e219cc2d082d9066603e40bf84d1005e1a642478353002203b2032c045027a0074026803105f2019417e80eb03d607bc0c38185070e023c048837706f6167c16c82d1066601fc1664091825603bc34d802f01fe025c0c9810903421512047c2f902b201ec040850505b20b44199839f00ff00bc0bf4065808a04f400e804d006201940758187070e01fc0a881590ef101fe35b81530d2d01961f48045027a00740d8804d00620c1c184838700fe1634047809109c613942738419090e1094032859505b2167c19580810a9603fc0594065884a06c4061827b0942019412680b1085e0b042cf82d10b4d0196017803309ee0194008801b0a1205cc429409185f2128c209859f075e0b6416885a7076a026c2c1408f803a06c4026804501b20bbc15882b90b3e142416882d9030a169c2ca80e90022006c27b808f08260ebc1da85830c1206f4027408f8066139427383f9090e109402f824d0162049c18d80a109b101fe0d88001000a0e841bb808f09ce0adc15d82b3084a140c2c5818505b203a42c4801b007e13c4019881b02a2189200ec0450062144c00e80ad0a4a01fc17e83070612148c28b82b7011d01fe022801d015a01fc168851f0062144c29281b3013e04f407580ed03d605ac0c3818500221ca429184fb079e0aec2718419012101fe292813d0062144c1c5851d0fda128c29184e302ea0acc20c808f05fa03ac0768185002213ec03f8092815b011400e809f0002001416a82df0652010c28783d701fe013c05384750a29027e09e80310a2607bc07582fd060e0c242918517056e023c1ee8524811f05d41d08377038500760188513008a001417c801d0a4a0cb419782d905a6094412e81350716147428f810906f606f41e280a70a2a0bfc1da81930f05007602283d700020b6c16f820b0062)))) (q (q (ReplayFast.packedGroup 6 0xb6000802c8347000426441a1800222920cec0010fed066e00087f08333000425a41978002113a048c11304c6024209bc12310f100fe18d83e106a600fc453825f02162194224847d01ee04dc11f409189720ce2010c0210121064600081f710ed063e3e987d0831b00043f3411f800221da01ec3170226098c08f803d07720ef419d84bf116d00f61318113062e00f407b83b7069d047e08983170f621f0c1dd811e831303e40c2c30f118e05020c1c24b105d05f6123817c8123024436d418181be1f3a0bfc293000505f607c814082f7000444041698ff218e209fc30d1062221a098c00103f60c82061c3e1007d0306000813e80130004004404580e2011205dc19506d605a2053c0ff0185005e3f8802900ae014c0988016806b0c6c0888035107a13fc26681ab0882073c24088b705d602ec060842b00e2029a09cc36d027105e6036806780ce1a520bbc001064d05d6035807100de196a0b9c0e3060100160fd8241000a21da0b8c6b500d21dda0b7c5bb05a613020b5c2a70595047e189811e824f20ec310410381c2044421e40e581ae097c0858056802b089c072843d096212a417a84050faa110c257846d0026005442284db06021d74093827f02e606bc08181d308c10256091809482d30c643d541678632059c0ca84fe82c300043f1415d82ba0924178846307ee137c0b0839b03ca05d41e7838082c30dfc1be81b3079d05761f483eb06f9055e1258437115904fe005813e82ab0e2c1998293112904f61a3814104be04f20a0c31d034d04fe0fd880c827b091c11d413986be0da43c14137831604d615e83c6825b0004441412b801a08a41034129852a08e2090c6e1000503ae1b780ea821b0c4c3de40ad84ce02b2027c317009d04260fd8324820b0c54465410184e20852077c31b092d03ae05b829905361d4a074c0df011703fc05f40899066032a010c07100d6196a001c3d3070a23340c188ab063e1fa426b808b0fd2032407781e3063e0f4c197838503f203a40fb8003119a060c0dd81f506ae0d5409e813f045e234c01083910111022e1e983850fd20c7c19780c903f203a404580eb01df0b4c05940eb83c20e440be835307cd03a616980b3071e0ab2073c1170aa5032618f80c780020bea062c00b0f6d030e08883ef102902fe43787a50135007e0fb81f9003d02de34a869b052a1a3a05ac221112d0226447808881670c7c46e404d862e0132058c057104e20aa056c313105202ae1898898814f116c0cd405f80be10b405d40a5845a0b6440b40a384b61292050c265041d009e013800f0f51027e07f85008137044c43a4095844a20d4270408182920514040409381c2021625484a70f461f2404280d4812301a432f401d88660072047c06900e201b432f408582820332041c0df02ce02063fd80cc80fb01a403886a680f701a4038866e80ef01a403886a880e701a403886a2808f034c023801280cb0f84191834480b71234240829105e608f2003c0070f4d013e1b483f2809b0da4245404380e201bc36c403f86a60eaa01ec26302261f6a01dc3650f66210a01ac0d70f4a1402019c3bf01ee0f7c085881c8063177c03585f0803f007c2f585ed044217ca00fc755044a089c3a7401d819a0514254401b8222044c02d400185f2007c16d82d900360ccc17c8005003e22e416e82db05b20b4400e8001037a013c196817f075e0f04017803f03ba068404b80a5006209d4019851b0a4a146411b82e903661252019c031003e0b6c16c801d036202c42118425090e139c20985970b3208dc13c824c8063007c16e82db05a200742d4851f0366224200dc2f9000a007c45c82dd05b60b4400d80a7078a01342bf8073007a1bcc0cb86ba803f006c000800505f200c416f82d505c6082c121801f00ca166c0198547038e0f5c0028076806700c416f801b0002082c171801f00ca164428e800501f200d40218082806300c41c5801b006619c403486fe806701f401d803304ba0b9201dc03100360e2c019825900ca007401d807b0af6020404286fd00de1af2042c15503261952040c01d003600c403e838b0066096403285a103661474017809701621094273807b0af600ec209819500ff13ac37e407b80020014019807d05a6010c018807b00360e2c12c8065003a16841bb859f0a3a030c0d983e9005e00ec17c81bd065a1fb429e8171017e025c16780b1034610940e481d903ce04342aa407b803a006c37881550cc900ce018800100fa02041c5801d00360be403d82d30f5201942d0851d0b2206b41f481b306ee030c019817f065a167c27981e903de06f43f6888d075a15ec29e801105fa0d4c0b881010aaa073409080e680f700c403e838b003a006c172807f00f6168428e81b304a2021433787070cd9021603a801c80f7006c03d407f8b520dec2cd407d80620e2c00e801b00020b84105807d0df21c140aa866a80fb0b5c00082e1041600c41c5801b00fe01942c8859b049601f4041c0810c2501f617c800505ae0b84121801b016e02d403e4081803a006c2ff81550c1d01fe17c800505ae0b8412180310716007400d86fb0e120554336403b80620e2c00e801b0de61bd40aa8666803b01fc01d801c80ff006c0188001000a0be416f82d505b60b8c10582430ace158c03283d507b601de360804f014d00ee00d80310002) (q (ReplayFast.packedGroup 6 0x1a1418d81450d5e007406987a310c21aca041c6a90e8a05440dd80830d96097c08980c2819301a4064409b80d21782022c03b006a1d4c09d800303d617c406f82230d2a0ffc238843b0cd2035401fc2a102c620aa01dc071109200d4022814f00e2014c06f822300360c6c0a2803b00d600fa029c06b0bbd011601a80030276071c038806b0d2207e42ef80df0bb20aac34e83650386058434c4035827604bc04d8035000600a404b831b00a6039c0348605017a06740308051021603dc1b383610d66011408d838881ef12a445987b081cf014c18d80290c42067403080bd000e014412f810b01ce112423e80f7047e062c3cf40e78216097c18d809110ca0d043b84053863600a4038806b0c0602f4030805304be02941b2828f035600fa052c4a90f8611cc1458212807f1a7401f8698812f071c0e74035814a039c42c8097039a00d402dc06900b5039e3a987370d2a092c07f81b708721dc43b9832306a6039a052c0711092092c00d831b10320a2414787ba813704bc00180a50136000c0a68069018b1d6c0628620813700bc0aa809b0f0e1d0435188c902a2063c3c7409b839a01a407f831b04961a9c46484c501361aba0aac7530eb61cdc464813304be04d2052c12f00060294038800300d6054e30180c50d21029605280ff02a601ac34786a106da232426886a482a701c4035824b01fe0c6c34888c9098a026c34c40a582a61cc403480a482a701ac340867d119204cc1b6868904be0c4c3e3412f82ee053c0a9411b874600a405e800700a2097c08583fb025e07741f0811a829f05dc0a741538d5201a43b2414f80d601c4349414d8d4e031430241478c3e21ec3b5414584c6077c437413b82ea05e401041358ee21884089824b01fe120a044c3470366050201ac0ff029605141f840038112000c01a81bc80b70c6c25882f508121f54236805a811301c40014035811205dc0018077000607141d78035000601a403880c981921a9a08bc0690d51030e3cb80c30f290226001806580e2073201ac265006a0c6c0888149028e1ec202dc0ff0496033c01c82050402054c0a780af0562109c14e400380ca05dc0f2805b0c8e1924070831f0c7e191404481170c9a04b400181a30c860a4c320828d0275045e21882f5094e17ec23687c9019a032c0a680f9020e0c7c1e987e902aa096c320408981c2192c3e5811301f2022408b81290c9a070a094c31f0fd22364123834b1041045e12f821904d1022632581d70385016e0f2806500b61dbc070811701120f840c8815d0e6e044443f843b0f9204a2044c73702220c6c23c810310fe03e4220843f09021ebc07b818b01121dd208bc76f01c2235408b887f10f2110421d843f01f212043e487af0e6e03dc0c5808902531dcc43e8694811322a440587e880b70794094813500b60f840c8815d01120c6c081835f00d61a6a044c05b032204b4044415d863e04b41e983c303160224088831b03c1022639880890e65016e07088d5022e10f443f887906be110407c848105120a34147805b0156091c3f4877c826b019408c412983ca019408c801b02220c6c23c810310fe03e40ed8289051a0a3c22087e9048e016a08cc06b0d2d031e24d8646814721743ad406583ca05dc06380a300ca191c39b80b384ca0d4c088831b10ca112423e816a80cb0d4c18f82fd075e04641c683e1007e068c0328343016618fc2e687310216097c39d829510ca0d7c094846b09960a8c152815d040904661a981190c9e075c32281350076086c0c34135863e000c1e981a705260cb4136864082330d4c132811903b2112423e813502220c6c0b5c0f302fa08ea09ac73d0e760a9c09481a70e610466132831f00060f4c0d388d905260cb407c824711621cf4398846902d5028e18f80a302f6190a051c31f03d205dc0e2802103ca031c1a9831f0146047c1f081a300ca0d0c0bd874f0216097c39980b30ec20a540c28247028203e408c80ef033e04d20c2c47b047502ce18f83d301660b4c19640e780060f4c16c832c814705dc0f280c7063e05ec0e0873302220c6c41281d5106e0bd421e80a301f211b406c81850e9d031e07380c904ee09a418f80c70c96047431f81130aa5039e0f3820d04ee099418f80c7023a039a0f3c31f03ce07a20f5c31f03d305ec3ad41e7863e05ec42e41e582ee078e0f1876482330464139834683c701ac34941e18f6a21fa0efc7d7117d029634080a50cfd022607082650442048c04480a083bb0e8c1ca87d9072d076e1b2835f0f01028e30e80a30bd907662398187043602820c3c30f0616061c1d4418981b206220ebc36506da193a0eac31b01fe20da064c1f90191074e006802c83a301a433741cf8e6e07360348684839303fc06f885108ad071e03580710cf9026e226809a803701ac33e40138036004a02ac10b00a9011e06f88bf0446011a0e2c06f02f1070e0898315087907061b2836d0ec506fe18a8113104906f60348636831f0c5407f818f019d06e62f281b90c7506ee11188bf07fe11c20dcc1a10c1506de12580ff08a906d607f84d0836703e40858500835f097402040d38f4611cc1f0832301aa034c0b1810b0732209c1a4400983ee003400441ad8f9214b20d5c263012211f445b40178512080a000c001002d031600080c4834f00044264109800204220d2c0010bad) (ReplayFast.packedGroup 6 0x57c019801b0d261dac43e889702d202d40ac80d9043617bc3b3830f017209a43b48277023a044c2d8401b801201fc01b8033094e127c3e487ad0f5e0bd423684a9005204ec425882f11760264123801b05ee013402280830112097c052401b805e067403f84a70f92000c06985f700361f3405985f28037002403f84a70f920bd4236800301a617dc3e680cf00360332019c4a70f9200cc0148183024d00e625487a30f5a1ebc17a840f08ee044441b8265018a02843ef883d08ae027c07e80fb00960bac10f821d039605b42da85b308c900b6013802c8037062400d403780fe000c039402b80561eb43d782f5080e09bc2dd8247105e00e407f803700aa03ca01cc6070c5d00b625387c90f5a1ebc17a840701fe10c43e3824b006e00e40288845019e036c130805d013a06c444480ae804f03fc125803900ea033a004c08d01460024032802d004e04ec09381d3039200c2016c065001200b4081800303c6099404c80b3008a00f40528776805b0194055810901020036006802c815707dc0328003014e047c03dc04500f60352004c0c700ca023405180ab034a05bc06b81970011020604080d78ee217c406f808b004e1882055c0030322035c03d80aa801304ec022806b024e002407485de80f7029c03d807881af000c3b2877101ab00f43bb40ab827601ac00480230bbd020600180808047037c2548181087a11cc011405f89521f3c23987a301b2035c05c810b04361f12011c163004500fe23980ab007e19a2027c75b009e17c2024c31b0f5a11fc3d784a90f46102c2398111106e20f43ef80c5105a099442380a108ae05940c982e70092012c13d812500bd034e2fc85ed007a17d2064c25f110900b6016813a8187189c1b4862081030da4040400183f204041388000816301c421a405380e2014a055c4730f46039445f406f86d601ba054c31902e201ac03880c28037006c32440a781520db4055409181be029a011c10b0161002e0058022809f08d4027404d8626024200ec2c306320da425884ad009a0fd425e801c818b09943e1405b80b61eb2061c69f063219f202dc40d00b502fe07f8126816f041c06740ab86d61e6203cc0790ee102a63b283690ed901ce09c8072813304643b740958be20da42fc409383221dc2046c8490ea5021e0038052810b030431040838ee600a434a81590fde0f241c0407b851a0a3c086407986da0da43bf40738f3a1ddc1ae877280b71ebc23f805a80cb01ec03f40598fbe1e9422b405580b2015202dc0ab04ce04540548104800f001c0f1804f8256001c02d81c50042019403980790496013c00ac015010301ac34f4079909201ca032c06500e707e40ce87530dfa1884001824b0eee0c5c39b80ff01061dbc09984c504be113409a88151192191a033c83f0e3d016e420805a80cb07e40ce883a80b71c7c003c071022e04ac0388006806b052c0a484fe800f019418d807300c6071403c80070102092c03380350e261c340ca813304be16f408881130c7a2324387403580b60d8c3cd879d04560c4406c803480cf020c389836b00cd020e070803481031844319836b032a1e8431680810c56085c46482ab0bfa059c318408186d6024a03cc1c503f20674010406f80d21ad2033c24b06360bd4435846d04be213c44d406380e2015e034867880a303fc07a402380460b4c16b888a8067051c349401d84be0072014c1fd00c5007618c8032803307e40cd82ab10da021c00c85d8802b000c275401381c6089c443801302e5001e00181d10df9000e0038003002a007442f4007802a05dc01480070d5100a60038003002a1a14070831b0075001e03480038052005400e80030ede038439b80670c42065c3a9822100a2001c2f88695012a0ffc12f843b1126015a028c01500a1019e00a81770eca0c6c00e876f01c2230c07f808b086210cc26c877101a6062c090877480a3019c0104029805200543ad8043825a1dc2014c015003a000c01481130ede1f2c07f80c50c4217c40cb87530d2a1b2c03c813e80531cdc00ac0710029006e31181a10be5005e0ad85b90b6e114a00ac003002e00540cb883a802b006c0148015000603fc46188db10f210cc0b1810b08e601bc0588020802f21240148043002a000c110806f0042006c18d801708e61e8c40f803f0975005e23580170951010e00a801d000605dc39a87670ea2038411080830c3e010c00385ef0102023414b846b1175001e05e802303420184003805104be042c09b404382ee010a041c75101fe22f4237817f0ed500560c680148053007408c40098052002200ac06b0d1e020400e8003002a1a5c348867d01c208643c2803504be1a640a981130f96177c09f80f90252018a00ac0810106037c00e86970cfa16e42db869d06360d9421884a7002a06b2041c081003a000c34b867d0d3a177c070831b06ca10c40a9408182ee1a4a031c0b701d60262022c7f30ee100ee0408084803b0114001813b00520074004817700c6020c08b831b0136037c034819700761812041c063039a0112031c071008b00740318045000604ec014800903ee17c406f81970c42022c0b08770808b000c0cb8003027600a4004805301be01ac30180ff017e069c34c403b81fe10c40a48868806b0c6c0ab4001817a000200ec0350076011442c81770192026c041806901be))) (q (ReplayFast.packedGroup 5 0x179c0a180128017002c3a5800f0041005605d8000801f01b400040038006019c00180628013037c007400180120002009c00900a1003e004803a801b0024258400b833a0014003c009001a002c003808e801b000404b400b812e00bc00880090002000c0058035006d002e004800103f207ec03b807d00d201c4024863680130014004800380060192004c0a9012d00164208004800f02f4005400580ae1c7a000c009001a0014003800100fe01ac0078013037e0112009c6030182177a007c00d0012001403f80070065003603f800709621f5400080030012021c06f81bf108a10f403580f103c61a7c00e8698800f00041b48014800301fc004800700021d940028771037e06d404285f0800301fc0008007094e127425884430faa0bd424084030012083402780df037e2114218843d0ee203e4009810b027a1dba003c00702621d92003c00900fe001c323811100061ddc106804f01be01641dc83bd015a010a003c00306c6006409d4001811a0024007800902560004006807f00d6049c02980910c6900060048001034a001a000c00d00fe00240ba812700a6000406f808b00890036004800d0c42003e007819902750036004820d002e013c2f8800d0ec9005e03f80df0116024a004c0170012217200bc75b0013002403f801b06de007c00b8023004a12a43d182f5080611dc060802700a601ac0238634804f17c40238646804b049c07f8837018d008e1b7801703f600940d08023027500961b78017024e06d40b78044802f005c09d8027004a078c063810300b602640598044804f129c3e482f5080e078c09380390059005e00b813b004e03e401180610082091c0f180c910d5008e0118030804f129c3e487ad0f5e211406580f301a2017c0184017817e129c3e487ad0f5e0bd420380cb019e03cc3fe80dd01b6043c0d481e3024e009c00b401f826201fc0048029003e04ea014c003007a029c01b82650052048c059802a8053000c053803704ca044401e847901de0a3c059879a803f01fc0018009007a00a402580f9023e06bc00181fd012a007c111803f028211ac439404b800602f402580950017002c24c404b807e12da01ec07b014d007e0018095046203b400f80df0a7100a600d807f0052002201bc6510ca500a60148003018603fc1b1803701e621e404c84470f9212cc1c4403783f6044c08f80788053000c05380c3049603fc22a880900f200a4015c79b06d21dea014c36307460c2c42a82548037006c004807f006e00ac17a846d005222ec0608030805700ac05f84a70f9220dc05b402b8056049c019c1b50089006e004807f006e129c3e482f508da) (q (ReplayFast.packedGroup 1 0x1c0018015033a01b40dc40038006002c002400d8002000c009800f00de0032007c00100ca025c00780b0802701c4000c0050002025a007c7d507ea) (ReplayFast.packedGroup 0 0x65000a000400480010026026c002809700020044009800d005e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13943 : (runProg 6 (evenMask 217) (s13943,get4 s13943 0) p13943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h67 h74 h75 h82 h83 h85 h89 h105 h110 h114 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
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
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s13943 := ⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z1735 u2 2) u33 33) u50 50),Z3352,(R (R Z6904 u74 74) u83 83)⟩,⟨Z478,(R u48 Z2048 48),Z3668,(R (R Z7229 u74 74) u85 85)⟩,⟨Z1107,(R (R Z2651 u50 50) u51 51),Z4080,(R (R Z7521 u82 82) u89 89)⟩,⟨(R u96 Z1451 96),(R Z2971 u50 50),Z4538,(R Z7730 u89 89)⟩⟩,⟨⟨(R Z190 u67 67),Z1821,Z3454,(R (R Z6985 u89 89) u105 105)⟩,⟨Z628,Z2189,Z3762,(R Z7248 u74 74)⟩,⟨(R u32 Z1206 32),(R u118 (R u113 Z2713 113) 118),Z4174,(R (R Z7582 u83 83) u89 89)⟩,⟨(R (R Z1513 u85 85) u89 89),Z3078,Z4666,(R (R Z1513 u85 85) u89 89)⟩⟩,⟨⟨Z296,Z1920,Z3505,(R Z7118 u89 89)⟩,⟨(R u48 (R u32 Z787 32) 48),Z2310,Z3825,(R Z7403 u82 82)⟩,⟨(R u9 Z1257 9),Z2823,Z4306,(R (R Z7645 u85 85) u105 105)⟩,⟨(R u96 Z1556 96),(R Z3152 u121 121),(R Z6223 u74 74),(R u96 Z1556 96)⟩⟩,⟨⟨Z380,Z1978,Z3617,(R Z7199 u74 74)⟩,⟨Z993,(R u112 (R u110 Z2389 110) 112),Z3875,Z7445⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R u49 Z2902 49),Z4434,(R Z7702 u89 89)⟩,⟨(R u96 Z1605 96),Z3248,(R (R Z6757 u74 74) u105 105),(R u96 Z1605 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),(R Z1762 u114 114),Z3380,(R Z6935 u89 89)⟩,⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R u9 Z2093 9),Z3680,(R (R Z7234 u74 74) u85 85)⟩,⟨(R (R Z1142 u82 82) u85 85),Z2673,Z4110,(R Z7543 u82 82)⟩,⟨(R u96 Z1458 96),(R (R Z2996 u114 114) u121 121),Z4554,(R Z7741 u105 105)⟩⟩,⟨⟨(R u65 Z231 65),Z1848,Z3460,(R Z7009 u105 105)⟩,⟨(R Z670 u73 73),(R Z2212 u11 11),Z3767,(R (R Z7265 u74 74) u105 105)⟩,⟨(R u32 Z1216 32),(R u118 Z2775 118),Z4202,(R (R Z7605 u83 83) u105 105)⟩,⟨(R u32 Z1520 32),(R (R Z3101 u108 108) u128 128),Z4702,(R u32 Z1520 32)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z1925,Z3519,(R Z7122 u89 89)⟩,⟨Z894,Z2315,Z3842,(R Z7415 u83 83)⟩,⟨(R u9 Z1270 9),(R Z2839 u115 115),Z4350,(R (R Z7670 u85 85) u105 105)⟩,⟨Z1572,Z3158,(R (R Z6405 u83 83) u89 89),Z1572⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z1996,Z3632,(R (R (R Z7204 u74 74) u82 82) u89 89)⟩,⟨(R (R Z1036 u82 82) u83 83),(R u48 Z2403 48),Z3879,Z7465⟩,⟨(R Z1381 u11 11),(R u49 Z2910 49),Z4454,(R Z7708 u89 89)⟩,⟨(R u96 Z1643 96),(R u48 (R u32 Z3280 32) 48),(R Z6803 u82 82),(R u96 Z1643 96)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3393,(R (R Z6952 u82 82) u105 105)⟩,⟨(R Z590 u11 11),(R Z2104 u33 33),Z3715,(R (R Z7239 u74 74) u89 89)⟩,⟨Z1160,(R (R Z2678 u114 114) u115 115),Z4134,(R (R Z7549 u82 82) u105 105)⟩,⟨Z1481,Z3032,Z4594,(R Z7753 u105 105)⟩⟩,⟨⟨Z261,(R Z1867 u104 104),Z3488,(R Z7020 u105 105)⟩,⟨(R Z695 u46 46),(R u48 Z2253 48),Z3774,(R (R Z7275 u74 74) u105 105)⟩,⟨(R u96 Z1235 96),(R u118 (R Z2783 u114 114) 118),Z4246,(R (R Z7633 u85 85) u89 89)⟩,⟨(R u32 Z1531 32),Z3108,Z5513,(R u32 Z1531 32)⟩⟩,⟨⟨(R Z347 u67 67),(R u118 (R u110 Z1958 110) 118),Z3531,(R Z7127 u89 89)⟩,⟨Z941,(R u112 (R u110 Z2375 110) 112),Z3860,(R Z7426 u85 85)⟩,⟨Z1315,(R Z2866 u54 54),Z4378,(R Z7689 u89 89)⟩,⟨(R u32 Z1576 32),(R (R Z3184 u46 46) u54 54),(R Z6517 u89 89),(R u32 Z1576 32)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z2022,Z3642,(R (R Z7212 u74 74) u82 82)⟩,⟨Z1044,(R u48 (R Z2471 u46 46) 48),Z4010,(R (R (R Z7490 u82 82) u83 83) u89 89)⟩,⟨(R u32 Z1424 32),Z2950,Z4486,(R (R Z7714 u89 89) u105 105)⟩,⟨(R u96 Z1649 96),Z3322,(R (R Z6832 u89 89) u105 105),(R u96 Z1649 96)⟩⟩⟩,⟨⟨⟨Z182,(R (R Z1817 u67 67) u115 115),Z3434,(R (R Z6971 u85 85) u89 89)⟩,⟨Z621,Z2146,Z3741,(R (R Z7244 u74 74) u89 89)⟩,⟨(R (R Z1195 u83 83) u85 85),(R u49 Z2699 49),Z4154,(R (R Z7578 u83 83) u89 89)⟩,⟨Z1486,(R (R Z3051 u115 115) u121 121),Z4642,(R Z7802 u105 105)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z1879,Z3496,(R Z7050 u74 74)⟩,⟨Z724,(R u48 Z2260 48),Z3820,(R Z7291 u74 74)⟩,⟨(R u96 Z1242 96),(R Z2810 u51 51),Z4276,(R (R Z7639 u85 85) u89 89)⟩,⟨(R u32 Z1535 32),Z3118,(R (R Z6191 u74 74) u89 89),(R u32 Z1535 32)⟩⟩,⟨⟨Z353,(R u110 Z1968 110),Z3572,(R (R Z7190 u74 74) u85 85)⟩,⟨Z989,(R u112 (R u110 Z2385 110) 112),Z3868,(R Z7436 u89 89)⟩,⟨Z1327,(R (R Z2891 u104 104) u128 128),Z4414,(R Z7697 u89 89)⟩,⟨(R u96 Z1600 96),(R u118 (R u110 Z3201 110) 118),Z6557,(R u96 Z1600 96)⟩⟩,⟨⟨(R u9 Z469 9),(R u48 Z2032 48),Z3651,(R (R (R Z7220 u74 74) u83 83) u105 105)⟩,⟨Z1095,(R u113 Z2517 113),Z4042,(R (R Z7512 u82 82) u89 89)⟩,⟨(R u96 Z1444 96),Z2962,Z4522,(R Z7720 u89 89)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3335,(R Z6838 u89 89),(R u113 (R u65 Z1701 65) 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z1736 u2 2) u33 33) u50 50),Z3357,(R (R Z6906 u74 74) u89 89)⟩,⟨(R u75 Z544 75),(R u48 Z2050 48),Z3670,(R (R Z7230 u74 74) u85 85)⟩,⟨(R Z1119 u54 54),(R (R Z2652 u50 50) u51 51),Z4082,(R (R Z7524 u82 82) u105 105)⟩,⟨(R u96 Z1452 96),Z2988,Z4542,(R Z7731 u89 89)⟩⟩,⟨⟨(R u65 Z221 65),Z1822,Z3455,(R Z6986 u89 89)⟩,⟨(R u9 Z637 9),Z2191,Z3763,(R (R Z7250 u74 74) u105 105)⟩,⟨(R u32 Z1210 32),(R u113 Z2718 113),Z4178,(R (R Z7585 u83 83) u89 89)⟩,⟨(R (R Z1514 u85 85) u89 89),Z3080,Z4674,(R (R Z1514 u85 85) u89 89)⟩⟩,⟨⟨Z298,Z1922,Z3506,(R Z7119 u89 89)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2312,Z3829,(R (R Z7404 u82 82) u105 105)⟩,⟨(R u9 Z1260 9),(R Z2834 u115 115),Z4318,(R Z7649 u85 85)⟩,⟨(R u96 Z1557 96),(R Z3153 u121 121),(R Z6307 u89 89),(R u96 Z1557 96)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z1989,Z3618,(R Z7201 u74 74)⟩,⟨Z999,(R u112 (R u110 Z2390 110) 112),Z3876,(R Z7446 u105 105)⟩,⟨Z1360,(R u49 Z2904 49),Z4442,(R Z7703 u89 89)⟩,⟨(R u96 Z1608 96),(R (R Z3260 u111 111) u128 128),(R Z6761 u74 74),(R u96 Z1608 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1763 u114 114),Z3384,(R Z6939 u105 105)⟩,⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R u9 Z2096 9),Z3703,(R (R Z7235 u74 74) u85 85)⟩,⟨Z1148,(R (R Z2675 u114 114) u115 115),Z4114,(R Z7545 u82 82)⟩,⟨Z1466,(R (R Z2997 u114 114) u121 121),Z4562,Z7745⟩⟩,⟨⟨(R u65 Z233 65),Z1854,Z3462,(R Z7016 u105 105)⟩,⟨Z676,(R u75 Z2235 75),Z3769,(R Z7269 u74 74)⟩,⟨(R u32 Z1221 32),(R u118 Z2776 118),Z4210,(R Z7611 u83 83)⟩,⟨(R u32 Z1521 32),(R (R Z3103 u108 108) u128 128),Z4706,(R u32 Z1521 32)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z1931,Z3521,(R Z7124 u89 89)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z2318 u46 46),Z3843,(R (R Z7416 u83 83) u105 105)⟩,⟨(R u9 Z1273 9),Z2840,Z4358,(R (R Z7672 u85 85) u105 105)⟩,⟨(R u32 Z1573 32),(R (R Z3179 u46 46) u54 54),(R (R Z6407 u83 83) u89 89),(R u32 Z1573 32)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z2001,Z3633,(R (R Z7205 u74 74) u82 82)⟩,⟨(R (R Z1037 u82 82) u83 83),(R u48 Z2405 48),Z3881,(R Z7471 u105 105)⟩,⟨Z1413,(R u49 Z2911 49),Z4458,(R Z7709 u89 89)⟩,⟨(R u96 Z1644 96),(R u48 (R u32 Z3283 32) 48),(R Z6829 u89 89),(R u96 Z1644 96)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R (R Z1791 u3 3) u33 33) u51 51),Z3395,(R Z6956 u82 82)⟩,⟨Z591,Z2136,Z3716,(R (R Z7240 u74 74) u89 89)⟩,⟨Z1161,(R u49 Z2693 49),Z4138,(R (R Z7551 u82 82) u105 105)⟩,⟨Z1483,Z3035,Z4602,Z7763⟩⟩,⟨⟨Z262,(R (R Z1870 u104 104) u108 108),Z3489,(R Z7021 u105 105)⟩,⟨(R Z697 u46 46),(R u48 Z2254 48),Z3793,(R (R Z7276 u74 74) u105 105)⟩,⟨(R u96 Z1236 96),(R u118 (R Z2785 u114 114) 118),Z4254,(R (R Z7634 u85 85) u89 89)⟩,⟨(R u32 Z1532 32),Z3109,(R Z6057 u89 89),(R u32 Z1532 32)⟩⟩,⟨⟨(R Z348 u67 67),(R u110 Z1959 110),Z3564,(R Z7157 u105 105)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u112 (R u110 Z2376 110) 112),Z3861,(R (R Z7427 u85 85) u105 105)⟩,⟨Z1316,(R u118 Z2867 118),Z4392,(R (R Z7690 u89 89) u105 105)⟩,⟨(R u32 Z1577 32),(R u118 Z3189 118),(R Z6519 u89 89),(R u32 Z1577 32)⟩⟩,⟨⟨(R u9 Z460 9),(R (R Z2025 u104 104) u111 111),Z3644,(R (R (R Z7216 u74 74) u83 83) u89 89)⟩,⟨(R (R Z1065 u5 5) u17 17),(R u49 Z2499 49),Z4022,(R (R (R Z7501 u82 82) u85 85) u89 89)⟩,⟨(R u32 Z1425 32),Z2953,Z4494,(R (R Z7715 u89 89) u105 105)⟩,⟨(R u96 Z1652 96),Z3326,(R Z6833 u89 89),(R u96 Z1652 96)⟩⟩⟩,⟨⟨⟨Z184,Z1818,Z3437,(R Z6981 u85 85)⟩,⟨Z622,Z2156,Z3756,(R (R Z7245 u74 74) u89 89)⟩,⟨(R (R Z1196 u83 83) u85 85),(R u49 Z2700 49),Z4158,(R (R Z7579 u83 83) u89 89)⟩,⟨Z1489,Z3074,Z4654,(R Z7822 u105 105)⟩⟩,⟨⟨Z287,(R (R Z1894 u5 5) u33 33),Z3498,(R Z7075 u105 105)⟩,⟨(R Z747 u11 11),(R u48 Z2261 48),Z3821,(R (R Z7399 u82 82) u85 85)⟩,⟨(R u96 Z1244 96),(R Z2813 u51 51),Z4278,(R (R Z7640 u85 85) u89 89)⟩,⟨(R u96 Z1546 96),Z3121,(R Z6193 u74 74),(R u96 Z1546 96)⟩⟩,⟨⟨Z377,(R u118 Z1969 118),Z3591,(R (R Z7191 u74 74) u89 89)⟩,⟨Z990,(R u112 (R u110 Z2386 110) 112),Z3870,(R (R Z7437 u89 89) u105 105)⟩,⟨Z1330,(R u49 Z2895 49),Z4422,(R (R Z7698 u89 89) u105 105)⟩,⟨(R u96 Z1601 96),(R u110 Z3203 110),(R Z6641 u105 105),(R u96 Z1601 96)⟩⟩,⟨⟨Z471,(R u48 Z2041 48),Z3661,(R (R Z7224 u74 74) u83 83)⟩,⟨Z1096,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),Z4050,(R (R Z7514 u82 82) u89 89)⟩,⟨(R u96 Z1445 96),Z2965,Z4526,(R Z7722 u89 89)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3337,(R Z6890 u89 89),(R u113 (R u65 Z1704 65) 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z1737 u2 2) u33 33) u50 50),Z3359,(R (R Z6910 u74 74) u105 105)⟩,⟨(R u75 Z545 75),Z2084,Z3672,(R (R (R Z7231 u74 74) u85 85) u105 105)⟩,⟨(R u118 Z1137 118),Z2671,Z4094,(R Z7528 u82 82)⟩,⟨(R u96 Z1456 96),(R (R Z2993 u114 114) u121 121),Z4546,(R Z7732 u89 89)⟩⟩,⟨⟨(R u65 Z225 65),Z1828,Z3456,(R Z6989 u89 89)⟩,⟨(R Z666 u73 73),Z2200,Z3764,(R Z7253 u74 74)⟩,⟨(R u32 Z1212 32),(R u113 Z2719 113),Z4182,(R (R Z7590 u83 83) u105 105)⟩,⟨(R (R Z1517 u85 85) u89 89),Z3087,Z4686,(R (R Z1517 u85 85) u89 89)⟩⟩,⟨⟨Z300,Z1923,Z3512,(R Z7120 u89 89)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2313,Z3830,(R Z7410 u82 82)⟩,⟨(R u9 Z1264 9),(R Z2835 u115 115),Z4326,(R (R Z7660 u85 85) u105 105)⟩,⟨(R u96 Z1559 96),(R Z3156 u121 121),Z6345,(R u96 Z1559 96)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z1990,Z3619,(R (R (R Z7202 u74 74) u82 82) u83 83)⟩,⟨Z1005,(R u110 Z2399 110),Z3877,Z7450⟩,⟨Z1371,(R u49 Z2907 49),Z4446,(R (R Z7705 u89 89) u105 105)⟩,⟨(R u32 Z1632 32),(R (R Z3261 u111 111) u128 128),(R Z6786 u105 105),(R u32 Z1632 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1765,Z3385,Z6945⟩,⟨Z565,(R u9 Z2099 9),Z3704,(R (R Z7237 u74 74) u85 85)⟩,⟨Z1149,(R (R Z2676 u114 114) u115 115),Z4126,(R (R Z7546 u82 82) u105 105)⟩,⟨Z1477,Z2999,Z4578,Z7747⟩⟩,⟨⟨(R u65 Z238 65),Z1860,Z3464,(R Z7018 u105 105)⟩,⟨Z692,(R (R (R Z2236 u105 105) u108 108) u111 111),Z3771,(R (R Z7272 u74 74) u105 105)⟩,⟨(R u96 Z1229 96),(R u118 (R Z2781 u114 114) 118),Z4212,(R (R Z7615 u83 83) u105 105)⟩,⟨(R u32 Z1522 32),(R (R Z3104 u108 108) u128 128),Z4722,(R u32 Z1522 32)⟩⟩,⟨⟨Z334,(R (R Z1948 u46 46) u54 54),Z3524,(R Z7125 u89 89)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z2319 u46 46),Z3854,(R Z7422 u83 83)⟩,⟨Z1307,(R Z2862 u54 54),Z4362,(R Z7686 u85 85)⟩,⟨(R u32 Z1574 32),(R Z3181 u46 46),(R (R Z6449 u85 85) u89 89),(R u32 Z1574 32)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z2015,Z3639,(R (R Z7207 u74 74) u82 82)⟩,⟨(R (R Z1038 u82 82) u83 83),(R u48 Z2408 48),Z3998,(R Z7473 u105 105)⟩,⟨(R u32 Z1418 32),(R u49 Z2913 49),Z4462,(R Z7711 u89 89)⟩,⟨(R u96 Z1645 96),(R u48 (R u32 Z3284 32) 48),(R Z6830 u89 89),(R u96 Z1645 96)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R Z1814 u67 67) u115 115),Z3397,(R (R Z6960 u83 83) u89 89)⟩,⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z2144,Z3733,(R (R (R Z7241 u74 74) u89 89) u105 105)⟩,⟨Z1164,(R u49 Z2694 49),Z4146,(R (R (R Z7567 u83 83) u85 85) u89 89)⟩,⟨Z1484,(R (R Z3046 u115 115) u121 121),Z4610,(R Z7799 u105 105)⟩⟩,⟨⟨Z267,Z1871,Z3491,(R (R Z7042 u74 74) u89 89)⟩,⟨(R u110 Z706 110),(R u48 Z2255 48),Z3794,(R (R Z7277 u74 74) u105 105)⟩,⟨(R u96 Z1238 96),Z2787,Z4262,(R (R Z7635 u85 85) u89 89)⟩,⟨(R u32 Z1533 32),Z3115,(R Z6059 u89 89),(R u32 Z1533 32)⟩⟩,⟨⟨(R Z349 u67 67),(R u118 Z1960 118),Z3568,(R (R Z7188 u74 74) u82 82)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 (R u110 Z2377 110) 112),Z3863,(R Z7431 u85 85)⟩,⟨Z1317,(R u118 Z2870 118),Z4394,(R Z7691 u89 89)⟩,⟨(R u32 Z1582 32),(R u110 Z3190 110),(R Z6529 u89 89),(R u32 Z1582 32)⟩⟩,⟨⟨(R u9 Z465 9),(R (R Z2027 u104 104) u111 111),Z3647,(R (R Z7217 u74 74) u83 83)⟩,⟨(R (R Z1067 u5 5) u17 17),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z4030,(R (R Z7509 u82 82) u85 85)⟩,⟨(R u32 Z1426 32),Z2958,Z4506,(R (R Z7716 u89 89) u105 105)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3328,(R Z6835 u89 89),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩⟩,⟨⟨⟨Z186,Z1819,Z3451,(R Z6983 u89 89)⟩,⟨(R u9 Z624 9),(R Z2159 u46 46),Z3759,(R (R Z7246 u74 74) u89 89)⟩,⟨(R (R Z1197 u83 83) u85 85),(R u118 (R u113 Z2708 113) 118),Z4162,(R (R Z7580 u83 83) u89 89)⟩,⟨Z1502,Z3075,Z4658,(R Z7831 u105 105)⟩⟩,⟨⟨Z294,(R (R Z1896 u5 5) u33 33),Z3500,(R (R Z7088 u82 82) u105 105)⟩,⟨(R u75 Z761 75),Z2295,Z3823,(R (R Z7400 u82 82) u89 89)⟩,⟨(R u96 Z1245 96),Z2821,Z4286,(R (R Z7641 u85 85) u89 89)⟩,⟨(R u96 Z1547 96),Z3124,(R (R Z6205 u74 74) u105 105),(R u96 Z1547 96)⟩⟩,⟨⟨Z378,(R u118 (R u110 Z1970 110) 118),Z3613,(R Z7192 u74 74)⟩,⟨Z991,(R u112 (R u110 Z2387 110) 112),Z3873,(R Z7441 u89 89)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R u49 Z2898 49),Z4426,(R Z7699 u89 89)⟩,⟨(R u96 Z1602 96),(R u118 (R u110 Z3204 110) 118),(R (R Z6750 u74 74) u82 82),(R u96 Z1602 96)⟩⟩,⟨⟨Z472,(R u48 Z2044 48),Z3663,(R (R (R Z7227 u74 74) u85 85) u89 89)⟩,⟨Z1100,Z2628,Z4070,(R (R (R Z7515 u82 82) u89 89) u105 105)⟩,⟨(R u96 Z1446 96),(R Z2967 u50 50),Z4530,(R Z7727 u89 89)⟩,⟨Z1712,Z3339,(R Z6894 u105 105),Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z1761 u114 114),Z3378,(R Z6914 u74 74)⟩,⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R u9 Z2090 9),Z3675,(R (R Z7232 u74 74) u85 85)⟩,⟨(R u118 Z1141 118),Z2672,Z4102,(R (R Z7539 u82 82) u105 105)⟩,⟨(R u96 Z1457 96),(R (R Z2994 u114 114) u121 121),Z4550,(R Z7734 u105 105)⟩⟩,⟨⟨(R u65 Z227 65),Z1834,Z3458,(R Z6991 u89 89)⟩,⟨(R Z669 u73 73),Z2203,Z3765,(R (R Z7258 u74 74) u105 105)⟩,⟨(R u32 Z1215 32),(R u113 Z2724 113),Z4186,(R Z7594 u83 83)⟩,⟨(R (R Z1518 u85 85) u89 89),Z3093,Z4698,(R (R Z1518 u85 85) u89 89)⟩⟩,⟨⟨Z310,Z1924,Z3517,(R (R Z7121 u89 89) u105 105)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2314,Z3831,(R (R Z7412 u83 83) u89 89)⟩,⟨(R u9 Z1266 9),(R Z2836 u115 115),Z4342,(R Z7664 u85 85)⟩,⟨(R u96 Z1560 96),(R Z3157 u121 121),Z6347,(R u96 Z1560 96)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z1993,Z3620,(R (R (R Z7203 u74 74) u82 82) u85 85)⟩,⟨Z1015,(R u48 Z2402 48),Z3878,Z7452⟩,⟨Z1375,(R u49 Z2908 49),Z4450,(R Z7706 u89 89)⟩,⟨(R u32 Z1642 32),(R (R Z3262 u111 111) u128 128),(R (R Z6795 u82 82) u89 89),(R u32 Z1642 32)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z1788 u3 3) u33 33) u51 51),Z3388,(R (R Z6948 u82 82) u89 89)⟩,⟨(R Z588 u11 11),(R u9 Z2102 9),Z3713,(R (R Z7238 u74 74) u89 89)⟩,⟨Z1159,(R (R Z2677 u114 114) u115 115),Z4130,(R (R Z7548 u82 82) u105 105)⟩,⟨Z1480,Z3031,Z4582,(R Z7750 u105 105)⟩⟩,⟨⟨Z247,(R (R Z1865 u104 104) u108 108),Z3467,(R Z7019 u105 105)⟩,⟨(R Z694 u46 46),(R u48 Z2243 48),Z3773,(R (R Z7274 u74 74) u105 105)⟩,⟨(R u96 Z1232 96),(R u118 (R Z2782 u114 114) 118),Z4234,(R (R Z7617 u83 83) u105 105)⟩,⟨(R u32 Z1530 32),Z3105,Z4730,(R u32 Z1530 32)⟩⟩,⟨⟨Z335,(R (R Z1950 u46 46) u54 54),Z3525,(R Z7126 u89 89)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u110 Z2331 110),Z3859,(R Z7424 u85 85)⟩,⟨Z1312,(R Z2864 u54 54),Z4370,(R Z7688 u89 89)⟩,⟨(R u32 Z1575 32),(R (R Z3182 u46 46) u54 54),(R Z6489 u85 85),(R u32 Z1575 32)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z2019,Z3641,(R (R (R Z7208 u74 74) u82 82) u105 105)⟩,⟨(R (R Z1039 u82 82) u83 83),(R u48 Z2465 48),Z4006,Z7487⟩,⟨(R u32 Z1420 32),Z2946,Z4466,(R (R Z7712 u89 89) u105 105)⟩,⟨(R u96 Z1648 96),Z3320,(R Z6831 u89 89),(R u96 Z1648 96)⟩⟩⟩,⟨⟨⟨Z180,(R (R Z1815 u67 67) u115 115),Z3433,(R Z6968 u83 83)⟩,⟨Z618,Z2145,Z3735,(R (R Z7242 u74 74) u89 89)⟩,⟨Z1167,(R u49 Z2698 49),Z4150,(R (R (R Z7571 u83 83) u85 85) u105 105)⟩,⟨Z1485,(R (R Z3047 u115 115) u121 121),Z4614,(R Z7801 u105 105)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1873,Z3495,(R (R Z7046 u74 74) u105 105)⟩,⟨(R u110 Z717 110),(R u48 Z2259 48),Z3799,(R Z7280 u74 74)⟩,⟨(R u96 Z1241 96),Z2791,Z4270,(R (R (R Z7636 u85 85) u89 89) u105 105)⟩,⟨(R u32 Z1534 32),Z3117,(R (R Z6189 u74 74) u89 89),(R u32 Z1534 32)⟩⟩,⟨⟨(R Z352 u67 67),(R u118 (R u110 Z1967 110) 118),Z3569,(R (R Z7189 u74 74) u83 83)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 (R u110 Z2378 110) 112),Z3866,(R Z7433 u85 85)⟩,⟨Z1321,(R u118 Z2879 118),Z4402,(R Z7694 u89 89)⟩,⟨(R u96 Z1599 96),(R u118 (R u110 Z3192 110) 118),(R Z6541 u105 105),(R u96 Z1599 96)⟩⟩,⟨⟨(R u9 Z466 9),(R Z2029 u111 111),Z3649,(R (R Z7219 u74 74) u83 83)⟩,⟨(R (R Z1068 u5 5) u17 17),(R u113 Z2516 113),Z4038,(R (R Z7511 u82 82) u85 85)⟩,⟨(R u32 Z1430 32),Z2959,Z4518,(R (R Z7717 u89 89) u105 105)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3333,(R Z6836 u89 89),(R u113 (R u65 Z1695 65) 113)⟩⟩⟩,⟨⟨⟨Z187,Z1820,Z3452,(R Z6984 u89 89)⟩,⟨(R u9 Z625 9),(R u110 Z2179 110),Z3760,(R (R Z7247 u74 74) u89 89)⟩,⟨(R (R Z1200 u83 83) u85 85),(R u118 (R u113 Z2712 113) 118),Z4170,(R (R (R Z7581 u83 83) u89 89) u105 105)⟩,⟨Z1508,Z3077,Z4662,(R Z7832 u105 105)⟩⟩,⟨⟨Z295,(R (R Z1897 u5 5) u33 33),Z3501,(R (R Z7107 u85 85) u89 89)⟩,⟨(R (R Z774 u80 80) u111 111),Z2307,Z3824,(R Z7401 u82 82)⟩,⟨(R u96 Z1247 96),Z2822,Z4294,(R (R Z7642 u85 85) u89 89)⟩,⟨(R u96 Z1549 96),Z3131,(R Z6221 u74 74),(R u96 Z1549 96)⟩⟩,⟨⟨Z379,Z1977,Z3615,(R (R Z7195 u74 74) u105 105)⟩,⟨Z992,(R u112 (R u110 Z2388 110) 112),Z3874,(R Z7443 u89 89)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R u49 Z2901 49),Z4430,(R Z7701 u89 89)⟩,⟨(R u96 Z1603 96),Z3211,(R (R Z6753 u74 74) u89 89),(R u96 Z1603 96)⟩⟩,⟨⟨Z475,(R u48 Z2045 48),Z3665,(R (R Z7228 u74 74) u85 85)⟩,⟨Z1101,Z2648,Z4078,(R (R Z7519 u82 82) u89 89)⟩,⟨(R u96 Z1450 96),(R Z2970 u50 50),Z4534,(R Z7729 u89 89)⟩,⟨Z1723,Z3351,(R (R Z6903 u74 74) u82 82),Z1723⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13943 ok13943)
