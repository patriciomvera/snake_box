import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s39024 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3539313) (lf 909805195020763150) (lf 1138821)) (node (lf 7449468943) (lf 7379517371482252951582) (lf 1044946171204288562) (lf 7449468943)) (node (lf 61028197556295) (lf 9298276019115222040654) (lf 61028197556295) (lf 61028197556295)) (node (lf 61579698176040) (lf 909835985037639750) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 96217938927759) (lf 6420241635954756255760) (lf 1098959680723779604) (lf 96217938927759)) (node (lf 12416639157) (lf 8855419032465845207080) (lf 12416639157) (lf 12416639157)) (node (lf 8929206034056095482002) (lf 141304022384648) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662547) (lf 945833992576417800) (lf 16443662547) (lf 16443662547))) (node (node (lf 13745439023113) (lf 9297969744653746339864) (lf 891820483057057814) (lf 13745439023113)) (node (lf 12819292319) (lf 9372062976718496792620) (lf 12819292319) (lf 12819292319)) (node (lf 5973385241) (lf 141297176690708) (lf 5973385241) (lf 5973385241)) (node (lf 136905641238713) (lf 1126007667169984520) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 52231030431771) (lf 7379535384781250838556) (lf 8560235090792355086362) (lf 52231030431771)) (node (lf 40136939708425) (lf 9372062982216054931510) (lf 40136939708425) (lf 40136939708425)) (node (lf 14832804045) (lf 1071945232335880218) (lf 14832804045) (lf 14832804045)) (node (lf 2105597) (lf 1071933684510392332) (lf 2105597) (lf 2105597)))) (node (node (node (lf 581655) (lf 3383707) (lf 8781532962685419290638) (lf 581655)) (node (lf 11879702673) (lf 8855337962174994251806) (lf 7748542345840383574084) (lf 11879702673)) (node (lf 131406606491851) (lf 9372081014206750490710) (lf 131406606491851) (lf 131406606491851)) (node (lf 16040943819) (lf 1157555959674814538) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907429036952849072140) (lf 8043618164838932889616) (lf 7453376399873705295892) (lf 82209907429036952849072140)) (node (lf 8254906427) (lf 9371729710346070769708) (lf 8254906427) (lf 8254906427)) (node (lf 134704738771155) (lf 891801246301208588) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104933028069) (lf 84664140349448) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 50031738740763) (lf 9298239960631389061144) (lf 1071967769371164694) (lf 50031738740763)) (node (lf 1548473) (lf 9150512897748741242926) (lf 1548473) (lf 1548473)) (node (lf 51133398212635) (lf 1157560354097512468) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204578791643) (lf 1071984262045827080) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 270361) (lf 8043699236229295472668) (lf 909834881834975268) (lf 270361)) (node (lf 972891882211819716) (lf 8043735281518988918842) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 14967070927) (lf 111059332055076) (lf 14967070927) (lf 14967070927)) (node (lf 3424537) (lf 9076689873965052117004) (lf 3424537) (lf 3424537)))) (node (node (node (lf 42334217707533) (lf 878300894926897196) (lf 8781695092272004923406) (lf 42334217707533)) (node (lf 29140480991253) (lf 8855419026968287068190) (lf 9002920943954426413126) (lf 29140480991253)) (node (lf 5436448841) (lf 141302814277665) (lf 5436448841) (lf 5436448841)) (node (lf 69276749652046) (lf 1157560359734657128) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 46732801187861) (lf 6862891440528599253016) (lf 9224470996535902896148) (lf 46732801187861)) (node (lf 4094124061) (lf 9371783753541599313964) (lf 4094124061) (lf 4094124061)) (node (lf 9003002018649834406036) (lf 141296773808142) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69827109511255) (lf 909811792090447880) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8043492070650799079562) (lf 9150296715071022415900) (lf 84665751076890) (lf 8043492070650799079562)) (node (lf 46734412161093) (lf 7822320306140008218676) (lf 46734412161093) (lf 46734412161093)) (node (lf 121510733439131) (lf 141300800765974) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 9076437672385918910476) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1384489) (lf 7379454321087469649950) (lf 1071967769371164708) (lf 1384489)) (node (lf 120410416439435) (lf 8855365006862502707272) (lf 120410416439435) (lf 120410416439435)) (node (lf 1827033) (lf 141303753916452) (lf 1827033) (lf 1827033)) (node (lf 3375425) (lf 7231790287708884205582) (lf 3375425) (lf 3375425)))) (node (node (node (lf 112711552966797) (lf 7600761199080276983824) (lf 1098959680723664916) (lf 112711552966797)) (node (lf 65425170161715) (lf 9371765736944066543656) (lf 9076897073632771997770) (lf 65425170161715)) (node (lf 5772050515) (lf 17247272968) (lf 5772050515) (lf 5772050515)) (node (lf 1144045712696787118) (lf 76969169485832) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 117110136283269) (lf 9371657641756916432920) (lf 111055640756246) (lf 117110136283269)) (node (lf 16980091037) (lf 8855392013067104190508) (lf 16980091037) (lf 16980091037)) (node (lf 122609976631495) (lf 1157540562485264398) (lf 122609976631495) (lf 122609976631495)) (node (lf 1117028513516011702) (lf 107756703334408) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 121506572230805) (lf 6862972507520915324956) (lf 1098962979258777626) (lf 121506572230805)) (node (lf 7822338331541218279556) (lf 9372026952319524274228) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9224371956933029609626) (lf 84671052677146) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138711704186097745982) (lf 1071933684510277644) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 3020201997) (lf 7600842271570151194654) (lf 1126034055449444388) (lf 3020201997)) (node (lf 5167947789) (lf 8855401037858544992332) (lf 5167947789) (lf 5167947789)) (node (lf 1876163) (lf 141303753916466) (lf 1876163) (lf 1876163)) (node (lf 3424599) (lf 1044913185855029262) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 1098956382188896270) (lf 1597579)) (node (lf 12819226767) (lf 9371765731446508404766) (lf 1126010965704917042) (lf 12819226767)) (node (lf 61028197556239) (lf 9371927890719907987540) (lf 61028197556239) (lf 61028197556239)) (node (lf 136904835899561) (lf 1044943976006484038) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113811198828687) (lf 7600833256674315042832) (lf 891794094777843732) (lf 113811198828687)) (node (lf 12416622761) (lf 9150666016837537234984) (lf 12416622761) (lf 12416622761)) (node (lf 48933972369429) (lf 1157506477490077708) (lf 48933972369429) (lf 48933972369429)) (node (lf 1126035163149394130) (lf 1125977980355592200) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 84628054252200188107210772) (lf 9371765728147973521432) (lf 1071964470836232214) (lf 84628054252200188107210772)) (node (lf 17114325151) (lf 8043618181331607306286) (lf 17114325151) (lf 17114325151)) (node (lf 14564384981) (lf 909808493555621908) (lf 14564384981) (lf 14564384981)) (node (lf 9445854496202495295672) (lf 1098987168514752520) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 86441664369572614550798358) (lf 7896044218846057807900) (lf 9076870025646728658970) (lf 86441664369572614550798358)) (node (lf 57729259970569) (lf 8043681238323460374586) (lf 57729259970569) (lf 57729259970569)) (node (lf 14832738461) (lf 1107974029354909722) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 945832893065084940) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40133852274697) (lf 3506559) (lf 7748524301755060109326) (lf 40133852274697)) (node (lf 16174686381) (lf 8855355976573503766558) (lf 9076743947946906239044) (lf 16174686381)) (node (lf 122609439662223) (lf 9298276025712291807322) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389533741) (lf 1157552661676752978) (lf 8389533741) (lf 8389533741))) (node (node (lf 936836693155233932) (lf 8043681215233716191248) (lf 9002902902068126203924) (lf 936836693155233932)) (node (lf 67623924949019) (lf 8855247897879028072492) (lf 67623924949019) (lf 67623924949019)) (node (lf 121510330785941) (lf 1157552656979132428) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905641074869) (lf 108856348950536) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 102815008792731) (lf 6346391615862070296604) (lf 1044950569250865174) (lf 102815008792731)) (node (lf 1515697) (lf 9298140893534214635566) (lf 1515697) (lf 1515697)) (node (lf 52232909840411) (lf 141297579147286) (lf 52232909840411) (lf 52232909840411)) (node (lf 9372081034555501134010) (lf 1126034055449444360) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1319065) (lf 8043735265026314502172) (lf 1098986069003108388) (lf 1319065)) (node (lf 50033081294923) (lf 8855419042361449857082) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114587351) (lf 141301337702436) (lf 17114587351) (lf 17114587351)) (node (lf 3375389) (lf 9002920912068589207564) (lf 3375389) (lf 3375389)))) (node (node (node (lf 95117487743115) (lf 1144052856904466556) (lf 9224443971639603740686) (lf 95117487743115)) (node (lf 64324987297813) (lf 9150666011339979096094) (lf 9224317901636362715206) (lf 64324987297813)) (node (lf 14027448525) (lf 141304022384673) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735787) (lf 1157559260625666158) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108257235091) (lf 8043483061248158040088) (lf 882790193923571734) (lf 117108257235091)) (node (lf 4094009373) (lf 9371846803936382615596) (lf 4094009373) (lf 4094009373)) (node (lf 1761367) (lf 141296773922830) (lf 1761367) (lf 1761367)) (node (lf 69277286588502) (lf 1107970178647539720) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 8043618172539877081226) (lf 7379454319987958022172) (lf 945840589646364698) (lf 8043618172539877081226)) (node (lf 5637767237) (lf 9298077846437966217268) (lf 5637767237) (lf 5637767237)) (node (lf 122610245066955) (lf 141302814277654) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153060609606975676) (lf 7231790286609372577804) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 57728185999369) (lf 6862963501421172195358) (lf 1044950569250865188) (lf 57728185999369)) (node (lf 8634004080183119200394) (lf 8855419050058031251528) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1810649) (lf 141300398063666) (lf 1810649) (lf 1810649)) (node (lf 3506497) (lf 8559955861018387841038) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7527046286980976582794) (lf 6420178585559972954128) (lf 693635709831168020) (lf 7527046286980976582794)) (node (lf 16577405111) (lf 9150422822457658785832) (lf 9224416987425234813010) (lf 16577405111)) (node (lf 118211795902611) (lf 108862456250376) (lf 118211795902611) (lf 118211795902611)) (node (lf 7584210993) (lf 945832893064773640) (lf 7584210993) (lf 7584210993))) (node (node (lf 7822230218758660702340) (lf 6862963498122637312024) (lf 134148203511830) (lf 7822230218758660702340)) (node (lf 4228341791) (lf 8855401020266358947884) (lf 4228341791) (lf 4228341791)) (node (lf 9076798002144061571270) (lf 1157559254183215118) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440393833) (lf 127550328553480) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 103914386137229) (lf 8043564128240474112028) (lf 7453367395972985421850) (lf 103914386137229)) (node (lf 1630279) (lf 9297996782744185028662) (lf 1630279) (lf 1630279)) (node (lf 6241869901) (lf 882794047985975322) (lf 6241869901) (lf 6241869901)) (node (lf 140204578824383) (lf 693631310845132812) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 4094009381) (lf 9297942726354516951070) (lf 945863679390810162) (lf 4094009381)) (node (lf 112713566560397) (lf 9150666036628746534988) (lf 112713566560397) (lf 112713566560397)) (node (lf 133056612303042) (lf 1157533969039278148) (lf 133056612303042) (lf 133056612303042)) (node (lf 3490139) (lf 1125977980355657742) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 13221601413) (lf 3375485) (lf 891790796242960398) (lf 13221601413)) (node (lf 3288719401) (lf 7822257243650597011486) (lf 1099005860212703282) (lf 3288719401)) (node (lf 131405666967755) (lf 9372081013107238862932) (lf 131405666967755) (lf 131405666967755)) (node (lf 132506789159081) (lf 1157559257941311558) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 927837191354318991) (lf 9297933711458680799248) (lf 1125981278890770452) (lf 927837191354318991)) (node (lf 16711622825) (lf 9372062974519473537064) (lf 16711622825) (lf 16711622825)) (node (lf 46734814781461) (lf 1157509776025010188) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528305913909) (lf 882786895388639240) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118757994471572) (lf 7822320290746845429784) (lf 909835981346619414) (lf 118757994471572)) (node (lf 1056831) (lf 7600959373956556062766) (lf 1056831) (lf 1056831)) (node (lf 14564368585) (lf 945844442366623764) (lf 14564368585) (lf 14564368585)) (node (lf 68727731871803) (lf 1044946171204288520) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 122606218076303) (lf 9297996768450533867548) (lf 111055640870948) (lf 122606218076303)) (node (lf 99135754527527676485861384) (lf 8043699252721969889338) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8523604059) (lf 10804936740) (lf 8523604059) (lf 8523604059)) (node (lf 3383707) (lf 9002893890470824935436) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10403029131) (lf 878304192388087836) (lf 8560199055398266290190) (lf 10403029131)) (node (lf 31889461510195) (lf 8855364983772758523934) (lf 9224416979728653418564) (lf 31889461510195)) (node (lf 8191291231262545068174) (lf 9372063014101892137072) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8322416684) (lf 1098993768604794962) (lf 8322416684) (lf 8322416684))) (node (node (lf 10403094675) (lf 9371900831738748370960) (lf 8560199058696801173524) (lf 10403094675)) (node (lf 104466222637210) (lf 9371765739143089799212) (lf 104466222637210) (lf 104466222637210)) (node (lf 134704738771141) (lf 1157560353560641548) (lf 134704738771141) (lf 134704738771141)) (node (lf 134705544077493) (lf 130849265860616) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 102814874558603) (lf 6862900449926877265948) (lf 1071984262045827094) (lf 102814874558603)) (node (lf 2105521) (lf 9298276001523035996206) (lf 2105521) (lf 2105521)) (node (lf 67626072694811) (lf 17247387670) (lf 67626072694811) (lf 67626072694811)) (node (lf 9372076526007534436538) (lf 5682236762817187397644) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 2953117733) (lf 8855419025868775440412) (lf 945864778902454308) (lf 2953117733)) (node (lf 6040436811) (lf 9150666026733141884986) (lf 6040436811) (lf 6040436811)) (node (lf 17114587295) (lf 130852689133604) (lf 17114587295) (lf 17114587295)) (node (lf 3490077) (lf 9076870017950147264524) (lf 3490077) (lf 3490077)))) (node (node (node (lf 112711552835723) (lf 7379382255796850196496) (lf 81366276554772) (lf 112711552835723)) (node (lf 103366442524820) (lf 9372080983420424912926) (lf 8560235117180634153034) (lf 103366442524820)) (node (lf 14027432137) (lf 88520215609352) (lf 14027432137) (lf 14027432137)) (node (lf 132507191861423) (lf 1157560360539963508) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 86321931657349) (lf 6641539518842936737816) (lf 1044919782924828694) (lf 86321931657349)) (node (lf 12685107373) (lf 8043699245025388494892) (lf 12685107373) (lf 12685107373)) (node (lf 65426781003847) (lf 141296774037518) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672215) (lf 108856349065224) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 33537051025421) (lf 6862963500321660567580) (lf 1107970178647621658) (lf 33537051025421)) (node (lf 125908377215173) (lf 8855392017465150701620) (lf 125908377215173) (lf 125908377215173)) (node (lf 122610245001371) (lf 134151224066070) (lf 122610245001371) (lf 122610245001371)) (node (lf 69827243729007) (lf 693631310174011404) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 127555698294953) (lf 8043555122140730982430) (lf 1126015363751493668) (lf 127555698294953)) (node (lf 5436448843) (lf 9372062992111659581512) (lf 5436448843) (lf 5436448843)) (node (lf 1777873) (lf 115459526115378) (lf 1777873) (lf 1777873)) (node (lf 3457353) (lf 9224038647673139658766) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2080514063) (lf 7526983229984559317008) (lf 9224065672569438814228) (lf 2080514063)) (node (lf 3825655833) (lf 8043681228427855724584) (lf 9224480053213180903534) (lf 3825655833)) (node (lf 133605361377491) (lf 115459526115336) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192074449) (lf 1125976880843948040) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 30238650343447) (lf 9371720692151699734552) (lf 108856349179926) (lf 30238650343447)) (node (lf 4228243487) (lf 8855419034664868462636) (lf 4228243487) (lf 4228243487)) (node (lf 1108007568621101254) (lf 1157562552718147598) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 66528440295481) (lf 137447141163016) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8117414157133615939724) (lf 8043591149838238384156) (lf 7748524308352129875994) (lf 8117414157133615939724)) (node (lf 47284235075655) (lf 7896125297933001785398) (lf 47284235075655) (lf 47284235075655)) (node (lf 8389369941) (lf 891797397272313882) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099197104318) (lf 7748326142271943819276) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11812577420) (lf 7600869293167915466782) (lf 909835981346619442) (lf 11812577420)) (node (lf 8117504253868195217548) (lf 9372081008709192351820) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 134155989721284) (lf 1157552660737228868) (lf 134155989721284) (lf 134155989721284)) (node (lf 3440993) (lf 7748326143371455447054) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 188425) (lf 3473789) (lf 1071934784022134798) (lf 188425)) (node (lf 7583703085) (lf 9150422816960100646942) (lf 1126034055449444402) (lf 7583703085)) (node (lf 131405666967695) (lf 9150666042126304673878) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080992018976014504) (lf 945866983227408458) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 26939175854093) (lf 7822230214356251344912) (lf 8781532965983954173972) (lf 26939175854093)) (node (lf 67624059232283) (lf 7600842279266732589100) (lf 67624059232283) (lf 67624059232283)) (node (lf 64327135043605) (lf 88520081686540) (lf 64327135043605) (lf 64327135043605)) (node (lf 65978550091828) (lf 1071938082556772360) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 1269787) (lf 8855355973274968883224) (lf 1107994367903711254) (lf 1269787)) (node (lf 1564857) (lf 8855355985369596788782) (lf 1564857) (lf 1564857)) (node (lf 16711884953) (lf 1071945231933227028) (lf 16711884953) (lf 16711884953)) (node (lf 69277487677498) (lf 1126010965704917000) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 999903581619609742) (lf 8855337961075482624028) (lf 134148203626532) (lf 999903581619609742)) (node (lf 128107132035271) (lf 8043708259921224646714) (lf 128107132035271) (lf 128107132035271)) (node (lf 8523604047) (lf 141300398063652) (lf 8523604047) (lf 8523604047)) (node (lf 3457297) (lf 7748524300655548481548) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13624369291) (lf 927848736225869854) (lf 9224281842053018107918) (lf 13624369291)) (node (lf 1482805) (lf 8043735266125826129950) (lf 9076897070334237114436) (lf 1482805)) (node (lf 5436465229) (lf 88520619204628) (lf 5436465229) (lf 5436465229)) (node (lf 69826572574799) (lf 1157562557281550418) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1220629) (lf 9372080975723843518480) (lf 9003056024455457079316) (lf 1220629)) (node (lf 137451571470490) (lf 8043618180232095678508) (lf 137451571470490) (lf 137451571470490)) (node (lf 121510330671253) (lf 725160913396727822) (lf 121510330671253) (lf 121510330671253)) (node (lf 9150688575524852891828) (lf 84664811470856) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 120407194820755) (lf 7822131141761518780444) (lf 1126030756914511894) (lf 120407194820755)) (node (lf 1630403) (lf 9371765743541136310324) (lf 1630403) (lf 1630403)) (node (lf 104576584825608357357895706) (lf 141300398063638) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615709) (lf 7453124193896525578252) (lf 8389615709) (lf 8389615709))) (node (node (lf 12215238824) (lf 9298239962830412316700) (lf 1107994367903711268) (lf 12215238824)) (node (lf 129207314784459) (lf 9372062984415078187066) (lf 129207314784459) (lf 129207314784459)) (node (lf 1056857) (lf 134149076582436) (lf 1056857) (lf 1056857)) (node (lf 3424553) (lf 666610811652964366) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112711552868493) (lf 6346382602065745772560) (lf 909808493555531796) (lf 112711552868493)) (node (lf 134153036538004) (lf 8855211866882985787432) (lf 9076843030437243453514) (lf 134153036538004)) (node (lf 14027399313) (lf 10804707336) (lf 14027399313) (lf 14027399313)) (node (lf 1144046262788374734) (lf 639588113840177160) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 117110136316053) (lf 8043492068447412797464) (lf 1125984577425457174) (lf 117110136316053)) (node (lf 12685058205) (lf 9371864818334892130348) (lf 12685058205) (lf 12685058205)) (node (lf 103367511432038939215151126) (lf 1157533965415399438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805995245751) (lf 130849265975304) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 85837127663781805736280076) (lf 8855211860285916020764) (lf 909811792090644506) (lf 85837127663781805736280076)) (node (lf 117111747289221) (lf 9298122882434240004148) (lf 117111747289221) (lf 117111747289221)) (node (lf 138003407790235) (lf 137449758998550) (lf 138003407790235) (lf 138003407790235)) (node (lf 69826975227967) (lf 891789696731103244) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 475180) (lf 9371720695450234617886) (lf 1099009158747635748) (lf 475180)) (node (lf 5167996941) (lf 7896161338824648720460) (lf 5167996941) (lf 5167996941)) (node (lf 1712289) (lf 130852689133618) (lf 1712289) (lf 1712289)) (node (lf 3391829) (lf 882783596853772302) (lf 3391829) (lf 3391829)))) (node (node (node (lf 43432789811215) (lf 9150296708473952649232) (lf 909808493555646484) (lf 43432789811215)) (node (lf 8120639541) (lf 9298077839840896450600) (lf 8120639541) (lf 8120639541)) (node (lf 8929206034056162730178) (lf 134151224066056) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9445818464106941382832) (lf 78068681129992) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3691241495) (lf 7527082313574408159256) (lf 130849266090006) (lf 3691241495)) (node (lf 12819325103) (lf 9150666019036560490540) (lf 12819325103) (lf 12819325103)) (node (lf 8120901719) (lf 1157509776561881108) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445145505848) (lf 1044942872669356040) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 34636696870935) (lf 7379517370382741323804) (lf 9076689881661633511450) (lf 34636696870935)) (node (lf 117661167575234) (lf 9298122883533751631926) (lf 117661167575234) (lf 117661167575234)) (node (lf 14832853205) (lf 945844442769276954) (lf 14832853205) (lf 14832853205)) (node (lf 1056893) (lf 891789696731217932) (lf 1056893) (lf 1056893))) (node (node (lf 1433647) (lf 8855247890182446678046) (lf 1098987168514752562) (lf 1433647)) (node (lf 44535523139655) (lf 9371927887421373104206) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129453998121) (lf 1157560357318737988) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539297) (lf 9224065669270903930894) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 1204357) (lf 3375481) (lf 945833992576598030) (lf 1204357)) (node (lf 11142328850567662002190) (lf 8043600158137004769310) (lf 1071967769371164722) (lf 11142328850567662002190)) (node (lf 43435743043599) (lf 9372062995410194464846) (lf 43435743043599) (lf 43435743043599)) (node (lf 65977744687144) (lf 1157536168196784198) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 113810124972175) (lf 6641602564839673528336) (lf 1107966880112738324) (lf 113810124972175)) (node (lf 12416639145) (lf 9150566937645734903848) (lf 12416639145) (lf 12416639145)) (node (lf 1744981) (lf 725157614727577612) (lf 1744981) (lf 1744981)) (node (lf 16846348531) (lf 1044913185854963720) (lf 16846348531) (lf 16846348531))) (node (node (lf 31337759301641) (lf 7379517368183718068248) (lf 909834881834975254) (lf 31337759301641)) (node (lf 17114325175) (lf 9372080991117006307372) (lf 17114325175) (lf 17114325175)) (node (lf 8120901705) (lf 882794047583322132) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302812360920) (lf 909835981346619400) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 34636696838159) (lf 7527109337371195686940) (lf 9002956948562189631514) (lf 34636696838159)) (node (lf 57729796874311) (lf 9372080996614564446262) (lf 57729796874311) (lf 57729796874311)) (node (lf 16980353237) (lf 1157555956453589018) (lf 16980353237) (lf 16980353237)) (node (lf 2105593) (lf 1098955282677268492) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1677860873) (lf 3408255) (lf 9002893891570336563214) (lf 1677860873)) (node (lf 16174686383) (lf 7600977379558972555294) (lf 9224281871739832057924) (lf 16174686383)) (node (lf 122609439694991) (lf 9150666044325327929434) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846250187) (lf 1157559258209747018) (lf 16846250187) (lf 16846250187))) (node (node (lf 82209907429036952849072136) (lf 9371783738148436525072) (lf 7748524305053594992660) (lf 82209907429036952849072136)) (node (lf 67624193450011) (lf 6862999537914772619308) (lf 67624193450011) (lf 67624193450011)) (node (lf 119311307530389) (lf 1157533965281181708) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104933028053) (lf 2416099336) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 49481915793435) (lf 9372026936926361485336) (lf 1098989367538040854) (lf 49481915793435)) (node (lf 1548465) (lf 9298086850338686091310) (lf 1548465) (lf 1548465)) (node (lf 67626206978075) (lf 1125988427461771284) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578791611) (lf 1099009158747635720) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 270353) (lf 8855355975473992138780) (lf 945863679390810148) (lf 270353)) (node (lf 1044953874766045382) (lf 8043744288718243676218) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 17114587355) (lf 141300800765988) (lf 17114587355) (lf 17114587355)) (node (lf 3473689) (lf 9224263826554996965388) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42334217805837) (lf 1144021519950659638) (lf 9076842997451894620174) (lf 42334217805837)) (node (lf 64324987412517) (lf 9150566932148176764958) (lf 9076707920249398837318) (lf 64324987412517)) (node (lf 7583965257) (lf 141303216980001) (lf 7583965257) (lf 7583965257)) (node (lf 69276749652014) (lf 1126027460996972648) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 46182978256917) (lf 7379400274593406222360) (lf 9224480003735157653524) (lf 46182978256917)) (node (lf 8389107771) (lf 7527172396562072010796) (lf 8389107771) (lf 8389107771)) (node (lf 9002984002601856041108) (lf 725164211931660302) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69827109511223) (lf 945840589646282760) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8043618172539944263826) (lf 9297870667660967264284) (lf 882790193923653658) (lf 8043618172539944263826)) (node (lf 46184589230149) (lf 9298059832039456702516) (lf 46184589230149) (lf 46184589230149)) (node (lf 138003542139083) (lf 115459526115350) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245789) (lf 9224011624975863758860) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 57727649128485) (lf 8043537107742221467678) (lf 1098989367538040868) (lf 57727649128485)) (node (lf 129207314768011) (lf 9150512912042392404040) (lf 129207314768011) (lf 129207314768011)) (node (lf 1827025) (lf 137449758998564) (lf 1827025) (lf 1827025)) (node (lf 3408193) (lf 7305577264003856629774) (lf 3408193) (lf 3408193)))) (node (node (node (lf 6346382602072256233604) (lf 8043483056850111528976) (lf 1107966880112623636) (lf 6346382602072256233604)) (node (lf 65424633258007) (lf 7379535391378320605224) (lf 9224471026222716846154) (lf 65424633258007)) (node (lf 6040485971) (lf 10804936712) (lf 6040485971) (lf 6040485971)) (node (lf 1974385) (lf 882782497342062600) (lf 1974385) (lf 1974385))) (node (node (lf 6641530511650192507012) (lf 7379454317788934766616) (lf 115454224138262) (lf 6641530511650192507012)) (node (lf 9298010295745849426076) (lf 9150539918246993887276) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 135804653068499) (lf 1157552657113350158) (lf 135804653068499) (lf 135804653068499)) (node (lf 1144050661371592886) (lf 108856349179912) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 103914386186381) (lf 7379481341585722294300) (lf 1107970178647736346) (lf 103914386186381)) (node (lf 8412634141899923931268) (lf 9372080995515052818484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224362949183415074970) (lf 141297579229210) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 115457138711701987074490430) (lf 1098955282677153804) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 368677) (lf 8043564129339985739806) (lf 1126035154961088548) (lf 368677)) (node (lf 114912724082885) (lf 9298122895628379537484) (lf 114912724082885) (lf 114912724082885)) (node (lf 1990891) (lf 137449758998578) (lf 1990891) (lf 1990891)) (node (lf 3539287) (lf 1071934784021905422) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1597587) (lf 3473785) (lf 1107963581577854990) (lf 1597587)) (node (lf 16040583343) (lf 7379535385880762466334) (lf 1044950569250865202) (lf 16040583343)) (node (lf 61028197523471) (lf 9150666041026793046100) (lf 61028197523471) (lf 61028197523471)) (node (lf 128108474212521) (lf 1157552660871446598) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 783713206245908618) (lf 7822194185559232315408) (lf 909808493555761172) (lf 783713206245908618)) (node (lf 12416622745) (lf 9298239969427482083368) (lf 12416622745) (lf 12416622745)) (node (lf 51132995625029) (lf 88520081457164) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 81365337014280) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107210760) (lf 7379535382582227583000) (lf 1098986069003108374) (lf 84628054252200188107210760)) (node (lf 516157) (lf 8855274920576303972398) (lf 516157) (lf 516157)) (node (lf 14564384969) (lf 909815645347594260) (lf 14564384969) (lf 14564384969)) (node (lf 2056315) (lf 1107994367903711240) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614550798350) (lf 8043618171436002656284) (lf 9224443978236673507354) (lf 86441664369572614550798350)) (node (lf 99135754527527676485877828) (lf 8855337977568157040698) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16980353181) (lf 1157560354500165658) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 1107962482066341900) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926016521) (lf 3539327) (lf 9002902898769591320590) (lf 40134926016521)) (node (lf 11879653521) (lf 9150503881753393463326) (lf 9224317900536851087428) (lf 11879653521)) (node (lf 131405532684431) (lf 9372063002007264231514) (lf 131405532684431) (lf 131405532684431)) (node (lf 7583932461) (lf 1071972167417741345) (lf 7583932461) (lf 7583932461))) (node (node (lf 7674638256168252850316) (lf 7600977371862391160848) (lf 9076689878363098628116) (lf 7674638256168252850316)) (node (lf 8254873627) (lf 9150395803058917769260) (lf 8254873627) (lf 8254873627)) (node (lf 134704470319301) (lf 1157555955514064908) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 111055640641544) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 120407194837147) (lf 6420178592157042720796) (lf 1071972167417741334) (lf 120407194837147)) (node (lf 1515681) (lf 9150666020136072118318) (lf 1515681) (lf 1515681)) (node (lf 67626341195803) (lf 10804822038) (lf 67626341195803) (lf 67626341195803)) (node (lf 9372081034555501002938) (lf 1126035154961088520) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1319057) (lf 9371900838335818137628) (lf 1107993268392067108) (lf 1319057)) (node (lf 49483258363979) (lf 9150566947541339553850) (lf 49483258363979) (lf 49483258363979)) (node (lf 14967038111) (lf 127550328438817) (lf 14967038111) (lf 14967038111)) (node (lf 3391773) (lf 8781596011980690964492) (lf 3391773) (lf 3391773)))) (node (node (node (lf 112709673787531) (lf 5756068777307456864272) (lf 9076897040647423164430) (lf 112709673787531)) (node (lf 93091568025198314593337364) (lf 9298239963929923944478) (lf 9224444002425929318470) (lf 93091568025198314593337364)) (node (lf 14027448521) (lf 137449759055994) (lf 14027448521) (lf 14027448521)) (node (lf 132507192090799) (lf 1157560360137310318) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626131) (lf 9297861658262689251352) (lf 891797393312530454) (lf 99516339626131)) (node (lf 8389107757) (lf 7600977387255553949740) (lf 8389107757) (lf 8389107757)) (node (lf 48934106587207) (lf 78068681285646) (lf 48934106587207) (lf 48934106587207)) (node (lf 69277286588470) (lf 1125984577425457160) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 1286173) (lf 8043537106642709839900) (lf 1044919782924910618) (lf 1286173)) (node (lf 117111747322053) (lf 7822347327737772490804) (lf 117111747322053) (lf 117111747322053)) (node (lf 138003676356819) (lf 130852689133590) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153060609606779068) (lf 7305577262904345001996) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10920940896786848227336) (lf 7379472335485979164702) (lf 1071972167417741348) (lf 10920940896786848227336)) (node (lf 8634058123378647646346) (lf 9298239987019668127816) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1810641) (lf 108862456250418) (lf 1810641) (lf 1810641)) (node (lf 3522881) (lf 8781316789903305113614) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7527046286980775231620) (lf 6641539514444890226704) (lf 7231817312605183361044) (lf 7527046286980775231620)) (node (lf 16577454263) (lf 9297996775047603634216) (lf 9003083080138081812562) (lf 16577454263)) (node (lf 133605361361107) (lf 141300532297736) (lf 133605361361107) (lf 133605361361107)) (node (lf 7584161873) (lf 1071933684510195720) (lf 7584161873) (lf 7584161873))) (node (node (lf 7822230220957683957892) (lf 7527046284777389129752) (lf 135247849357334) (lf 7822230220957683957892)) (node (lf 8523341883) (lf 9150548925446248644652) (lf 8523341883) (lf 8523341883)) (node (lf 999917878962176198) (lf 1107974028549603342) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 66528440393817) (lf 130849266089992) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 121506572181645) (lf 6862999529118679597084) (lf 7748515301152875118618) (lf 121506572181645)) (node (lf 47834058006599) (lf 9298059833138968330294) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389369947) (lf 1157532866709061658) (lf 8389369947) (lf 8389369947)) (node (lf 9445881521099734106334) (lf 693631311784656908) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3020201997) (lf 9371729702649489375262) (lf 1071964470836232242) (lf 3020201997)) (node (lf 121509793849485) (lf 9298239989218691383372) (lf 121509793849485) (lf 121509793849485)) (node (lf 16443580645) (lf 1157536168062566468) (lf 16443580645) (lf 16443580645)) (node (lf 3539291) (lf 693632410356760590) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 13221666949) (lf 3391869) (lf 909805195020877838) (lf 13221666949)) (node (lf 3288719377) (lf 7896044219945569435678) (lf 1099009158747635762) (lf 3288719377)) (node (lf 114912858300559) (lf 8855419057754612645974) (lf 114912858300559) (lf 114912858300559)) (node (lf 136904835670185) (lf 1157560357452955718) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 927837191354310794) (lf 9371720687753653223440) (lf 7305793440084505690132) (lf 927837191354310794)) (node (lf 16711622809) (lf 9372080988917983051816) (lf 16711622809) (lf 16711622809)) (node (lf 64327135158293) (lf 76968230133772) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329169461) (lf 891794094777597960) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 972878685320454292) (lf 7896107267041817853976) (lf 945864778902454294) (lf 972878685320454292)) (node (lf 466993) (lf 8855337970971087274030) (lf 466993) (lf 466993)) (node (lf 14564368537) (lf 1157540562887917588) (lf 14564368537) (lf 14564368537)) (node (lf 69827243499579) (lf 1071967769371164680) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 999887088878043278) (lf 9371783744745506291740) (lf 115454224252964) (lf 999887088878043278)) (node (lf 114912455614661) (lf 8855355991966666555450) (lf 114912455614661) (lf 114912455614661)) (node (lf 6376087583) (lf 17247387684) (lf 6376087583) (lf 6376087583)) (node (lf 3375377) (lf 9076680866765797359628) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13624254603) (lf 981891931620196380) (lf 8781559984283183562766) (lf 13624254603)) (node (lf 3624304691) (lf 9150512888952648220702) (lf 9003083072441500418116) (lf 3624304691)) (node (lf 8781650092566125297806) (lf 9372081028500401651824) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7516815404) (lf 1157559258746617938) (lf 7516815404) (lf 7516815404))) (node (node (lf 14161191059) (lf 9371909838938003128336) (lf 9002920916466635718676) (lf 14161191059)) (node (lf 137451705696443) (lf 7527109346167288709164) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311307415701) (lf 1125988426924900364) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298276040563618513108) (lf 134148203397128) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 120407060603019) (lf 7379409283991684235292) (lf 1099005860212703254) (lf 120407060603019)) (node (lf 2105505) (lf 9372062977818008420398) (lf 2105505) (lf 2105505)) (node (lf 67626072629275) (lf 107756703195158) (lf 67626072629275) (lf 67626072629275)) (node (lf 2072701) (lf 639588115316588556) (lf 2072701) (lf 2072701))) (node (node (lf 3489988645) (lf 9150566931048665137180) (lf 1044943972181000228) (lf 3489988645)) (node (lf 120410416455883) (lf 9298239979323086733370) (lf 120410416455883) (lf 120410416455883)) (node (lf 778329) (lf 141303216980004) (lf 778329) (lf 778329)) (node (lf 3522845) (lf 9076897039547911536652) (lf 3522845) (lf 3522845)))) (node (node (node (lf 86321394720901) (lf 7526956208386795044880) (lf 81367216078868) (lf 86321394720901)) (node (lf 134153036562613) (lf 7379472340983537303592) (lf 9002956974950468698186) (lf 134153036562613)) (node (lf 16174948557) (lf 141296773742600) (lf 16174948557) (lf 16174948557)) (node (lf 140203773485263) (lf 1157562559563251828) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 99516339658901) (lf 6862900447727854010392) (lf 1071941381091704854) (lf 99516339658901)) (node (lf 12685107357) (lf 8855355984270085161004) (lf 12685107357) (lf 12685107357)) (node (lf 47834326425623) (lf 882794047180668942) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204444672183) (lf 111055640756232) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 51129237069837) (lf 7527046286976412385308) (lf 1125984577425539098) (lf 51129237069837)) (node (lf 117111478853765) (lf 9150539922645040398388) (lf 117111478853765) (lf 117111478853765)) (node (lf 138003407855819) (lf 134149076582422) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827243728991) (lf 76968230043660) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 3959808045) (lf 8855211861385427648542) (lf 1071984262045827108) (lf 3959808045)) (node (lf 5167996997) (lf 9372081006510169096264) (lf 5167996997) (lf 5167996997)) (node (lf 2105561) (lf 141301337702450) (lf 2105561) (lf 2105561)) (node (lf 3490121) (lf 693632409685639182) (lf 3490121) (lf 3490121)))) (node (node (node (lf 3154255887) (lf 7600770206279531741200) (lf 81367216193556) (lf 3154255887)) (node (lf 8120639543) (lf 9298059825442386935848) (lf 8120639543) (lf 8120639543)) (node (lf 120410953375891) (lf 141301337702408) (lf 120410953375891) (lf 120410953375891)) (node (lf 132506789224625) (lf 666610811518697480) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 47830836387863) (lf 7379481339386699038744) (lf 111055640870934) (lf 47830836387863)) (node (lf 8523341871) (lf 9150566939844758159404) (lf 8523341871) (lf 8523341871)) (node (lf 1108007568553951430) (lf 88520618328084) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077785) (lf 891820483057057800) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8117414157133615890572) (lf 8855247889082935050268) (lf 8560181047596826542106) (lf 8117414157133615890572)) (node (lf 118211393167559) (lf 9298077847537477845046) (lf 118211393167559) (lf 118211393167559)) (node (lf 6241820701) (lf 1157533966220705818) (lf 6241820701) (lf 6241820701)) (node (lf 9445881518900173848766) (lf 9224065668171392303116) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 103365905588364) (lf 7822230222052832739358) (lf 945864778902454322) (lf 103365905588364)) (node (lf 990906280989769868) (lf 8855392031758801862734) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1908841) (lf 1157555959272161348) (lf 1908841) (lf 1908841)) (node (lf 3473761) (lf 8559982882616152113166) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 581641) (lf 3506557) (lf 1098956382189010958) (lf 581641)) (node (lf 3288670225) (lf 9297996769550045495326) (lf 7453376426261984362564) (lf 3288670225)) (node (lf 122609439695047) (lf 9298239994716249522262) (lf 122609439695047) (lf 122609439695047)) (node (lf 1117020815994978472) (lf 1157540566511796298) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 44531361898509) (lf 9371765723749927010320) (lf 9002893894868871446548) (lf 44531361898509)) (node (lf 4228341811) (lf 8043564137036567134252) (lf 4228341811) (lf 4228341811)) (node (lf 102762974726248130400632852) (lf 141296639819788) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68177573347380) (lf 1098959680723648520) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 32437673631771) (lf 9298077831044803428376) (lf 1126008766681628694) (lf 32437673631771)) (node (lf 1564849) (lf 9298077843139431333934) (lf 1564849) (lf 1564849)) (node (lf 1794139) (lf 1157555956050935828) (lf 1794139) (lf 1794139)) (node (lf 140204713140459) (lf 1071972167417741320) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1318945) (lf 9371846795140289593372) (lf 135247849472036) (lf 1318945)) (node (lf 128107668906183) (lf 8855364999165921312826) (lf 128107668906183) (lf 128107668906183)) (node (lf 6375989279) (lf 108856349065249) (lf 6375989279) (lf 6375989279)) (node (lf 3490065) (lf 8560181039900245147660) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1155085) (lf 981891931754414110) (lf 8560235084195285319694) (lf 1155085)) (node (lf 64325255864371) (lf 8043744273325080887326) (lf 9224471022924181962820) (lf 64325255864371)) (node (lf 5436465225) (lf 88521021857818) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574767) (lf 1157555961688080488) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004497941) (lf 5829873772398985314328) (lf 9076843000750429503508) (lf 29139004497941)) (node (lf 137451705688218) (lf 8855274919476792344620) (lf 137451705688218) (lf 137451705688218)) (node (lf 134704470204565) (lf 666610818833612814) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298262528114529304756) (lf 84665750994952) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 120409073901723) (lf 7895918118056491204636) (lf 1108019656671526934) (lf 120409073901723)) (node (lf 1663171) (lf 7822257255745224917044) (lf 1663171) (lf 1663171)) (node (lf 104576584816600607743361050) (lf 108862456250390) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8389615677) (lf 7748272099076415275020) (lf 8389615677) (lf 8389615677))) (node (node (lf 1425576) (lf 9372026939125384740892) (lf 1126008766681628708) (lf 1425576)) (node (lf 120410282221707) (lf 9372080998813587701818) (lf 120410282221707) (lf 120410282221707)) (node (lf 729121) (lf 141303619682340) (lf 729121) (lf 729121)) (node (lf 3359023) (lf 5682263785514463297550) (lf 3359023) (lf 3359023)))) (node (node (node (lf 95118293049477) (lf 6420169578360718196752) (lf 945837291111366676) (lf 95118293049477)) (node (lf 1098981675520925844) (lf 9150359772062875484200) (lf 9224416983027188301898) (lf 1098981675520925844)) (node (lf 1728595) (lf 17247158280) (lf 1728595) (lf 1728595)) (node (lf 1144046262788374702) (lf 76967290437640) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 99516339626117) (lf 8855148807692109463576) (lf 3355738134) (lf 99516339626117)) (node (lf 16980091061) (lf 8855364991469339918380) (lf 16980091061) (lf 16980091061)) (node (lf 119311441748167) (lf 909815644944941070) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310192311) (lf 134148203511816) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 85837127663781805736230924) (lf 9297933718055750565916) (lf 945840589646479386) (lf 85837127663781805736230924)) (node (lf 125907840311429) (lf 8855419039062914973748) (lf 125907840311429) (lf 125907840311429)) (node (lf 9224371956933029675210) (lf 141304022384662) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138711704186634747998) (lf 909804095509020684) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 475182) (lf 6641611579735509680158) (lf 1108016358136594468) (lf 475182)) (node (lf 5436448837) (lf 8855392030659290234956) (lf 5436448837) (lf 5436448837)) (node (lf 9445732885817342951584) (lf 141303216980018) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424597) (lf 891790796242731022) (lf 3424597) (lf 3424597)))) (node (node (node (lf 43433863553039) (lf 9297870661063897497616) (lf 945837291111481364) (lf 43433863553039)) (node (lf 3825541145) (lf 8855364989270316662824) (lf 3825541145) (lf 3825541145)) (node (lf 8043744303020015894674) (lf 141303619682312) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011328954544) (lf 882783596853706760) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 5838725143) (lf 7822230218754297856024) (lf 134148203626518) (lf 5838725143)) (node (lf 12819325087) (lf 9298239971626505338924) (lf 12819325087) (lf 12819325087)) (node (lf 5973401625) (lf 88520618442772) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955257345633878072) (lf 1071964470836232200) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 52228882915351) (lf 7896026204447548293148) (lf 8560199061995336056858) (lf 52228882915351)) (node (lf 117661570228418) (lf 9298140897932261146678) (lf 117661570228418) (lf 117661570228418)) (node (lf 14832853197) (lf 1157540563290570778) (lf 14832853197) (lf 14832853197)) (node (lf 1056889) (lf 909804095509135372) (lf 1056889) (lf 1056889))) (node (node (lf 3288719375) (lf 9150395795362336374814) (lf 1107994367903711282) (lf 3288719375)) (node (lf 61028331806795) (lf 9150666037728258162766) (lf 61028331806795) (lf 61028331806795)) (node (lf 66527500509225) (lf 1126007669787672644) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457393) (lf 78068681310222) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 1597573) (lf 3408249) (lf 1044913185855143950) (lf 1597573)) (node (lf 11879702671) (lf 8855256897381701435422) (lf 1098989367538040882) (lf 11879702671)) (node (lf 61029271330891) (lf 9372081009808703979598) (lf 61029271330891) (lf 61029271330891)) (node (lf 132506789388457) (lf 945864784204152902) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 113811198713999) (lf 6862963493724590800912) (lf 1125981278890655764) (lf 113811198713999)) (node (lf 12416639129) (lf 9298140890235679752232) (lf 12416639129) (lf 12416639129)) (node (lf 48933972369477) (lf 1157503178955145228) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880275) (lf 1071934784021839880) (lf 16577880275) (lf 16577880275))) (node (node (lf 48929945346057) (lf 7896026202248525037592) (lf 945863679390810134) (lf 48929945346057)) (node (lf 12819226783) (lf 7822230230848925761582) (lf 12819226783) (lf 12819226783)) (node (lf 5973286937) (lf 1157532866306408468) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812229816) (lf 945864778902454280) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 52228882882575) (lf 7600896313666168111132) (lf 9224317877447106904090) (lf 52228882882575)) (node (lf 57729259986953) (lf 7600959380553625829434) (lf 57729259986953) (lf 57729259986953)) (node (lf 14832803997) (lf 1098966830100152346) (lf 14832803997) (lf 14832803997)) (node (lf 2105585) (lf 891789696731332620) (lf 2105585) (lf 2105585)))) (node (node (node (lf 2751602697) (lf 3441023) (lf 9224254820455253835790) (lf 2751602697)) (node (lf 11879686313) (lf 7822338308443889827870) (lf 8781596042767016542276) (lf 11879686313)) (node (lf 131405532717199) (lf 9298239996915272777818) (lf 131405532717199) (lf 131405532717199)) (node (lf 137454927306954) (lf 1157560357721391178) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 82209907429036952849055752) (lf 7822320286348798918672) (lf 8560181044298291658772) (lf 82209907429036952849055752)) (node (lf 3959840795) (lf 7527082324569524437036) (lf 3959840795) (lf 3959840795)) (node (lf 121510330785989) (lf 945844441829752844) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028021) (lf 3355623432) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 49481915809819) (lf 9372080980121890029592) (lf 1107996566926999574) (lf 49481915809819)) (node (lf 1548449) (lf 9371873826633658515502) (lf 1548449) (lf 1548449)) (node (lf 52232909905995) (lf 1157562553120800788) (lf 52232909905995) (lf 52232909905995)) (node (lf 138004481663163) (lf 1108016358136594440) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1319071) (lf 9298077833243826683932) (lf 1044942872669356068) (lf 1319071)) (node (lf 1044953874766045380) (lf 9298122885732774887482) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 14967070879) (lf 115454224138273) (lf 14967070879) (lf 14967070879)) (node (lf 3490073) (lf 7748542315054057996300) (lf 3490073) (lf 3490073)))) (node (node (node (lf 41784394776589) (lf 981891933633462330) (lf 9003083042754686468110) (lf 41784394776589)) (node (lf 64324987412501) (lf 9298140884738121613342) (lf 9224281872839343685702) (lf 64324987412501)) (node (lf 5436416017) (lf 141303619682337) (lf 5436416017) (lf 5436416017)) (node (lf 61580100878382) (lf 1157562558757945448) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 86321931657363) (lf 7526974227183351070744) (lf 84664811470870) (lf 86321931657363)) (node (lf 4094074909) (lf 7896107278036934131756) (lf 4094074909) (lf 4094074909)) (node (lf 9003002017000365523092) (lf 1157509776159227918) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528440148023) (lf 1071941381091704840) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8043618172539944263818) (lf 9371657643955939688476) (lf 891797393312612378) (lf 8043618172539944263818)) (node (lf 5100863557) (lf 7822338320538517733428) (lf 5100863557) (lf 5100863557)) (node (lf 121510733373595) (lf 141301337702422) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245757) (lf 666609712141336588) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 57728185999397) (lf 6420241643651337650206) (lf 1107996566926999588) (lf 57728185999397)) (node (lf 8634058124478226456770) (lf 9371873840927309676616) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2105567) (lf 141304022384676) (lf 2105567) (lf 2105567)) (node (lf 3440961) (lf 7453151216593801478158) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7526974222789667537028) (lf 9371648630159615164432) (lf 1125981278890541076) (lf 7526974222789667537028)) (node (lf 65425170161687) (lf 8043618178033072422952) (lf 9224480033421971603530) (lf 65425170161687)) (node (lf 6040502355) (lf 107762944606216) (lf 6040502355) (lf 6040502355)) (node (lf 7584211049) (lf 891789696731021320) (lf 7584211049) (lf 7584211049))) (node (node (lf 7822122132367603810436) (lf 8855193843688383250456) (lf 127550328438806) (lf 7822122132367603810436)) (node (lf 4228341815) (lf 9298113870836938735660) (lf 4228341815) (lf 4228341815)) (node (lf 135804116164807) (lf 1157555955648282638) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050111280234678) (lf 111055640870920) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 121506572230797) (lf 7527055294175667142684) (lf 1125984577425653786) (lf 121506572230797)) (node (lf 8412670170696942895236) (lf 7379535399074901999670) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224371956382669815962) (lf 88521021210650) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204578889967) (lf 1107962482066112524) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 499757) (lf 8855220868584682405918) (lf 891820483057057842) (lf 499757)) (node (lf 114912724082829) (lf 8855419052257054507084) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925315) (lf 141304022384690) (lf 1925315) (lf 1925315)) (node (lf 3359067) (lf 1098956382188781582) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 106662426919044) (lf 3506553) (lf 1125977980355772430) (lf 106662426919044)) (node (lf 16040452239) (lf 7527109338470707314718) (lf 1071972167417741362) (lf 16040452239)) (node (lf 100949364644900102929432590) (lf 9298239993616737894484) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905372803273) (lf 1157555959406379078) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 927828394321764490) (lf 7895981161854204739600) (lf 1044916484390141972) (lf 927828394321764490)) (node (lf 16711622837) (lf 9372026945722454507560) (lf 16711622837) (lf 16711622837)) (node (lf 64327672045651) (lf 141296639590412) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 81366276538376) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84628054252200188107194376) (lf 7527109335172172431384) (lf 1107993268392067094) (lf 84628054252200188107194376)) (node (lf 516153) (lf 9297996778346138517550) (lf 516153) (lf 516153)) (node (lf 16711885015) (lf 909808497246945300) (lf 16711885015) (lf 16711885015)) (node (lf 69827377979483) (lf 1126008766681628680) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 86441664369572614550765582) (lf 8855274910680699322396) (lf 107756703334436) (lf 86441664369572614550765582)) (node (lf 99135164195684672269221896) (lf 9371846811632964010042) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6376087639) (lf 1125988427864424474) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 7748515293456293724172) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926082057) (lf 878288798419763216) (lf 9224263827654508593166) (lf 40134926082057)) (node (lf 16174686377) (lf 9298077834343338311710) (lf 8781695121958818873412) (lf 16174686377)) (node (lf 131406606491791) (lf 9372081016405773746266) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389238829) (lf 1071972168693039186) (lf 8389238829) (lf 8389238829))) (node (node (lf 936845490254913678) (lf 9298077826646756917264) (lf 9224263830953043476500) (lf 936845490254913678)) (node (lf 138001394393243) (lf 9297969755648862617644) (lf 138001394393243) (lf 138001394393243)) (node (lf 117112149942421) (lf 1098966829160628236) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461493) (lf 115454224023560) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 102814874558611) (lf 6641539521041959993372) (lf 1098993765584617494) (lf 102814874558611)) (node (lf 2105529) (lf 9298239972726016966702) (lf 2105529) (lf 2105529)) (node (lf 67626072694859) (lf 17247272982) (lf 67626072694859) (lf 67626072694859)) (node (lf 9372081034554964132026) (lf 5460875833932270125068) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 29140078370853) (lf 8043744272225569259548) (lf 1126007667169984548) (lf 29140078370853)) (node (lf 5235114059) (lf 9298140900131284402234) (lf 5235114059) (lf 5235114059)) (node (lf 17114587343) (lf 127552006717476) (lf 17114587343) (lf 17114587343)) (node (lf 3440925) (lf 9002956940865608237068) (lf 3440925) (lf 3440925)))) (node (node (node (lf 95118293049483) (lf 5829855753602429288464) (lf 9224480000436622770190) (lf 95118293049483)) (node (lf 134702591025301) (lf 9372026940224896368670) (lf 9224471024023693590598) (lf 134702591025301)) (node (lf 16174948559) (lf 88520081375240) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735759) (lf 1126030759531855982) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108525670547) (lf 9371648634557661675544) (lf 909811792090447894) (lf 117108525670547)) (node (lf 8389107741) (lf 7822338316140471222316) (lf 8389107741) (lf 8389107741)) (node (lf 65427317907539) (lf 88520215904270) (lf 65427317907539) (lf 65427317907539)) (node (lf 65978684325942) (lf 3355738120) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 15944730714125) (lf 8855193845887406506012) (lf 1071941381091786778) (lf 15944730714125)) (node (lf 125907840344261) (lf 7896161325630509187124) (lf 125907840344261) (lf 125907840344261)) (node (lf 122610245066907) (lf 141303216979990) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153060609204125884) (lf 7453151215494289850380) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 15637815465) (lf 7527046288075924013086) (lf 1098993765584617508) (lf 15637815465)) (node (lf 8634058124478159274122) (lf 9372026963314640552008) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2105565) (lf 141300532297778) (lf 2105565) (lf 2105565)) (node (lf 3547567) (lf 9002677718788222386190) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7527046286980976582788) (lf 6862900443329807499280) (lf 7748326146669990330388) (lf 7527046286980976582788)) (node (lf 135252682408119) (lf 9371783751342576058408) (lf 9076870056433054236754) (lf 135252682408119)) (node (lf 120410819158163) (lf 111061479538696) (lf 120410819158163) (lf 120410819158163)) (node (lf 7584161841) (lf 1098955282677071880) (lf 7584161841) (lf 7584161841))) (node (node (lf 7822230220957885309060) (lf 7822194189957278826520) (lf 137447141048342) (lf 7822230220957885309060)) (node (lf 4228309023) (lf 9298122878036193493036) (lf 4228309023) (lf 4228309023)) (node (lf 1108007568621101266) (lf 1157560353694859278) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 66528440393785) (lf 134148203626504) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8117288054694580748428) (lf 7527082315773431414812) (lf 9224254827052323602458) (lf 8117288054694580748428)) (node (lf 5839069255) (lf 9371846809433940754486) (lf 5839069255) (lf 5839069255)) (node (lf 6241869853) (lf 891797393312587802) (lf 6241869853) (lf 6241869853)) (node (lf 9445881521099734106302) (lf 7231817308207136849932) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 103365905588364) (lf 6862999530218191224862) (lf 1107993268392067122) (lf 103365905588364)) (node (lf 121509793800333) (lf 9372026965513663807564) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638241477) (lf 945863684692525124) (lf 15638241477) (lf 15638241477)) (node (lf 3375457) (lf 693632411296284686) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 107762072780933) (lf 3416479) (lf 945833992576712718) (lf 107762072780933)) (node (lf 3288703017) (lf 8043618172535514284062) (lf 1126030756914511922) (lf 3288703017)) (node (lf 131405666967751) (lf 9298140915524447191126) (lf 131405666967751) (lf 131405666967751)) (node (lf 1117024664621449416) (lf 1126008769299300422) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1187857) (lf 7527055287578597376016) (lf 7453367392674450538516) (lf 1187857)) (node (lf 1531963) (lf 6862972516317008347180) (lf 1531963) (lf 1531963)) (node (lf 64327403610181) (lf 88520081571852) (lf 64327403610181) (lf 64327403610181)) (node (lf 68177774944340) (lf 909808493555515400) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 118759605141657) (lf 8043681219631762702360) (lf 1044943972181000214) (lf 118759605141657)) (node (lf 96718788214909369626001440) (lf 9371846805035894243374) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16711885001) (lf 1044923634168954900) (lf 16711885001) (lf 16711885001)) (node (lf 69277555056698) (lf 1098989367538040840) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 999903581619609754) (lf 7527172387765978988572) (lf 127550328553508) (lf 999903581619609754)) (node (lf 119310502125765) (lf 9150503897146556252218) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523604055) (lf 107756703219745) (lf 8523604055) (lf 8523604055)) (node (lf 3408145) (lf 9224254819355742208012) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10403045515) (lf 878297595452440606) (lf 9002920913168100835342) (lf 10403045515)) (node (lf 3892740147) (lf 9298086841542593069086) (lf 9076870048736472842308) (lf 3892740147)) (node (lf 8781650092566125265038) (lf 9372081032898448162936) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8322121772) (lf 1157560358258262098) (lf 8322121772) (lf 8322121772))) (node (node (lf 14161240211) (lf 9372026932528314974224) (lf 9224281845351552991252) (lf 14161240211)) (node (lf 1126004373065261210) (lf 7600896322462261133356) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 134704738771093) (lf 1157562552583929868) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298276040563618513076) (lf 135247849242632) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 120409073885339) (lf 7526983236581629083676) (lf 1099009158747635734) (lf 120409073885339)) (node (lf 9445588753034933305504) (lf 9372080992216517935150) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 104576584825608357357961290) (lf 107762944606230) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615733) (lf 639588116256112652) (lf 8389615733) (lf 8389615733))) (node (node (lf 3490021413) (lf 9298140883638609985564) (lf 1071965570347876388) (lf 3490021413)) (node (lf 129206509478091) (lf 9372026955618059157562) (lf 129206509478091) (lf 129206509478091)) (node (lf 778321) (lf 134148203511841) (lf 778321) (lf 778321)) (node (lf 3359007) (lf 9224470992137856385036) (lf 3359007) (lf 3359007)))) (node (node (node (lf 112709673787525) (lf 9371630615761105649680) (lf 882786895388655636) (lf 112709673787525)) (node (lf 1098981675520925844) (lf 7822194198753371848744) (lf 9224317903835385970762) (lf 1098981675520925844)) (node (lf 14027432081) (lf 88520618311688) (lf 14027432081) (lf 14027432081)) (node (lf 140203773485231) (lf 1126035157578367094) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525703317) (lf 7379409281792660979736) (lf 1098962979258581014) (lf 117108525703317)) (node (lf 16980091067) (lf 9150503889449974857772) (lf 16980091067) (lf 16980091067)) (node (lf 65426781003799) (lf 1157532865903755278) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775308983) (lf 115454224138248) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 85835946946058649289785356) (lf 7822194192156302082076) (lf 882790193923768346) (lf 85835946946058649289785356)) (node (lf 125907571875973) (lf 9298113875234985246772) (lf 125907571875973) (lf 125907571875973)) (node (lf 120410684874907) (lf 141303619682326) (lf 120410684874907) (lf 120410684874907)) (node (lf 69827243663455) (lf 76969169567756) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 3892690988) (lf 9150359766565317345310) (lf 1099005860212703268) (lf 3892690988)) (node (lf 42336231399437) (lf 8855365009061525962828) (lf 42336231399437) (lf 42336231399437)) (node (lf 1777825) (lf 127554154201138) (lf 1777825) (lf 1777825)) (node (lf 3539273) (lf 78067741671438) (lf 3539273) (lf 3539273)))) (node (node (node (lf 5301739535) (lf 8043492064049366286352) (lf 882786895388770324) (lf 5301739535)) (node (lf 3825639465) (lf 9371846801737359360040) (lf 3825639465) (lf 3825639465)) (node (lf 133605092909203) (lf 141302814277640) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153054011731804368) (lf 78066802081800) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3691192343) (lf 6862999526919656341528) (lf 115454224252950) (lf 3691192343)) (node (lf 8523341855) (lf 9298140892434703007788) (lf 8523341855) (lf 8523341855)) (node (lf 5973401685) (lf 141297176461332) (lf 5973401685) (lf 5973401685)) (node (lf 66528305946681) (lf 909834881834975240) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1302559) (lf 9297969746852769595420) (lf 8781541976481743814682) (lf 1302559)) (node (lf 963883583378350274) (lf 9371864823832450269238) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 8389369933) (lf 909815645750247450) (lf 8389369933) (lf 8389369933)) (node (lf 2105473) (lf 76969169682444) (lf 2105473) (lf 2105473))) (node (node (lf 12617883788) (lf 7896017198347805163550) (lf 1044943972181000242) (lf 12617883788)) (node (lf 990906280989720716) (lf 8855419053356566134862) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 66528037642313) (lf 1098986072023400516) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490145) (lf 8781343811501069385742) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 188431) (lf 3539325) (lf 7453367389375915655182) (lf 188431)) (node (lf 7583703057) (lf 9371783745845017919518) (lf 8560181070686570725444) (lf 7583703057)) (node (lf 131405532717255) (lf 9372026971011221946454) (lf 131405532717255) (lf 131405532717255)) (node (lf 1117024664621220008) (lf 1044946175029739594) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 44533509398537) (lf 7527109330774125920272) (lf 9076680871163843870740) (lf 44533509398537)) (node (lf 34638576115739) (lf 8855220876281263800364) (lf 34638576115739) (lf 34638576115739)) (node (lf 102762974726248130400518164) (lf 882794047046451212) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664576213) (lf 1107966880112607240) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 50029859676187) (lf 9298122867041077215256) (lf 945866977925742614) (lf 50029859676187)) (node (lf 1564833) (lf 8043708253324154880046) (lf 1564833) (lf 1564833)) (node (lf 51133398278219) (lf 1098966829697499156) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067163867) (lf 1098993765584617480) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 270367) (lf 7822338307344378200092) (lf 137447141163044) (lf 270367)) (node (lf 128107132035269) (lf 9298086856935755857978) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523603999) (lf 108862456250404) (lf 8523603999) (lf 8523603999)) (node (lf 3522833) (lf 8781541968785162420236) (lf 3522833) (lf 3522833)))) (node (node (node (lf 24740957921293) (lf 1080971123556745246) (lf 9002956941965119864846) (lf 24740957921293)) (node (lf 33538661834789) (lf 8855401012569777553438) (lf 9224480030123436720196) (lf 33538661834789)) (node (lf 7583965263) (lf 141300398063649) (lf 7583965263) (lf 7583965263)) (node (lf 62129856700463) (lf 1099005863232700520) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 46731190542357) (lf 6346382606463792283672) (lf 9076870022348193775636) (lf 46731190542357)) (node (lf 4094124085) (lf 9150422824656682041388) (lf 4094124085) (lf 4094124085)) (node (lf 9003002018649834406084) (lf 1157506477624295438) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298276040562678857908) (lf 882790193923571720) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 120409073868947) (lf 8043492070646436053020) (lf 1126034055449444374) (lf 120409073868947)) (node (lf 1728707) (lf 7896044232040197341236) (lf 1728707) (lf 1728707)) (node (lf 121510733439179) (lf 141300532297750) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389566557) (lf 8781289767206029213708) (lf 8389566557) (lf 8389566557))) (node (node (lf 1491112) (lf 9372080982320913285148) (lf 945866977925742628) (lf 1491112)) (node (lf 129206375243915) (lf 8855355999663247949896) (lf 129206375243915) (lf 129206375243915)) (node (lf 106390194915959185433296928) (lf 135247849357345) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391797) (lf 666610812592488462) (lf 3391797) (lf 3391797)))) (node (node (node (lf 112710479093893) (lf 6862891436130552741904) (lf 1044916484389912596) (lf 112710479093893)) (node (lf 1499191) (lf 9297933724652820332584) (lf 9003083075740035301450) (lf 1499191)) (node (lf 50033618231379) (lf 88521021014024) (lf 50033618231379) (lf 50033618231379)) (node (lf 1080995317913600174) (lf 693631310173929480) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 117108525670533) (lf 9150296712871999160344) (lf 107756703219734) (lf 117108525670533)) (node (lf 12684992669) (lf 9298086849239174463532) (lf 12684992669) (lf 12684992669)) (node (lf 135804250415315) (lf 1157536164438687758) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050661371822294) (lf 135247849357320) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 86322065875085) (lf 9371720694350722990108) (lf 1044919782925025306) (lf 86322065875085)) (node (lf 125908377182341) (lf 9150666023434607001652) (lf 125908377182341) (lf 125908377182341)) (node (lf 8191345281055680184474) (lf 84664811528218) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138711704186634747966) (lf 945832893064855564) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1417261) (lf 6862972508620426952734) (lf 1126030756914511908) (lf 1417261)) (node (lf 44535388872717) (lf 9150539935839179931724) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925349) (lf 134151224066098) (lf 1925349) (lf 1925349)) (node (lf 3539285) (lf 909805195020648462) (lf 3539285) (lf 3539285)))) (node (node (node (lf 5301985295) (lf 9371657637358869921808) (lf 1044916484390027284) (lf 5301985295)) (node (lf 8120639529) (lf 9150512894450206359592) (lf 8120639529) (lf 8120639529)) (node (lf 8929188018558074372242) (lf 141303753916424) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 891790796242665480) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 7896017195049270280216) (lf 135247849472022) (lf 47832447049751)) (node (lf 17114325179) (lf 9372026947921477763116) (lf 17114325179) (lf 17114325179)) (node (lf 5973385289) (lf 141297176576020) (lf 5973385289) (lf 5973385289)) (node (lf 136905775554793) (lf 1098986069003108360) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 34636696870927) (lf 8043600157037493141532) (lf 9002920919765170602010) (lf 34636696870927)) (node (lf 1646665) (lf 9298239977124063477814) (lf 1646665) (lf 1646665)) (node (lf 16980353243) (lf 1044923634571608090) (lf 16980353243) (lf 16980353243)) (node (lf 1056881) (lf 945832893064970252) (lf 1056881) (lf 1056881))) (node (node (lf 7449485359) (lf 9297969747952281223198) (lf 1126008766681628722) (lf 7449485359)) (node (lf 44535523139599) (lf 9298239990318203011150) (lf 44535523139599) (lf 44535523139599)) (node (lf 65978214719560) (lf 1157562556342026308) (lf 65978214719560) (lf 65978214719560)) (node (lf 3482023) (lf 882783596853886990) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 1204363) (lf 3424633) (lf 1071934784022020110) (lf 1204363)) (node (lf 16040468655) (lf 9297978755151535980574) (lf 1107996566926999602) (lf 16040468655)) (node (lf 52232104534031) (lf 9298140914424935563348) (lf 52232104534031) (lf 52232104534031)) (node (lf 136904835899593) (lf 1157540566243360838) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113811198697611) (lf 7527046280379342618640) (lf 882786895388885012) (lf 113811198697611)) (node (lf 16711622839) (lf 9371927866530652176424) (lf 16711622839) (lf 16711622839)) (node (lf 64327403610195) (lf 725160913262510092) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315731) (lf 1098956382188716040) (lf 16846315731) (lf 16846315731))) (node (node (lf 48932092846101) (lf 9297978751853001097240) (lf 1044942872669356054) (lf 48932092846101)) (node (lf 17114325167) (lf 7600896323561772761134) (lf 17114325167) (lf 17114325167)) (node (lf 8120901657) (lf 1157533965818052628) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302006923448) (lf 1071965570347876360) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 52231030431767) (lf 7822257242551085383708) (lf 9224416956638909235226) (lf 52231030431767)) (node (lf 57729796874309) (lf 7896107285733515526202) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980353229) (lf 1157559254988521498) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 909804095509250060) (lf 3416479) (lf 3416479)))) (node (node (node (lf 22541666230281) (lf 3473791) (lf 7453376396575170412558) (lf 22541666230281)) (node (lf 11879686289) (lf 8043699237328807100446) (lf 9002956971651933814852) (lf 11879686289)) (node (lf 131406606491847) (lf 9372026973210245202010) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389533773) (lf 1157562556744679498) (lf 8389533773) (lf 8389533773))) (node (node (lf 97316511015053) (lf 7896107262643771342864) (lf 8781541973183208931348) (lf 97316511015053)) (node (lf 8254873651) (lf 7822230229749414133804) (lf 8254873651) (lf 8254873651)) (node (lf 134705007206611) (lf 1157540562351046668) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641205973) (lf 107756703105032) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 87421711769747) (lf 6198817663272125448220) (lf 1126010965704917014) (lf 87421711769747)) (node (lf 2105533) (lf 8855419035764380090414) (lf 2105533) (lf 2105533)) (node (lf 52232909905947) (lf 88521021014038) (lf 52232909905947) (lf 52232909905947)) (node (lf 9372081034555501134042) (lf 1126030756914511880) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1319069) (lf 8043708243428550230044) (lf 1071964470836232228) (lf 1319069)) (node (lf 1663051) (lf 9371909862027747311674) (lf 1663051) (lf 1663051)) (node (lf 14967038159) (lf 115457378631716) (lf 14967038159) (lf 14967038159)) (node (lf 3522841) (lf 8560199054298754662412) (lf 3522841) (lf 3522841)))) (node (node (node (lf 41784394874893) (lf 1144046259834699888) (lf 9076870019049658892302) (lf 41784394874893)) (node (lf 64325524299813) (lf 9371927861033094037534) (lf 9076743949046417866822) (lf 64325524299813)) (node (lf 7583965201) (lf 141303753916449) (lf 7583965201) (lf 7583965201)) (node (lf 69276682272814) (lf 1099009161767583854) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 99516071190675) (lf 7895909108658213191704) (lf 84665750994966) (lf 99516071190675)) (node (lf 8389107765) (lf 9298059827641410191404) (lf 8389107765) (lf 8389107765)) (node (lf 9003002018649834291348) (lf 88520215789582) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826975031351) (lf 1098962979258581000) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8043618171440365453450) (lf 6862945485923151052828) (lf 909811792090529818) (lf 8043618171440365453450)) (node (lf 5637734469) (lf 8855355988668131672116) (lf 5637734469) (lf 5637734469)) (node (lf 138003542139035) (lf 127554154201110) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153060609606975708) (lf 666609713080860684) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 57727112224777) (lf 6641602572536254922782) (lf 1126010965704917028) (lf 57727112224777)) (node (lf 8043708269824413548682) (lf 9298113886230101524552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1826977) (lf 107762944606258) (lf 1826977) (lf 1826977)) (node (lf 3473729) (lf 7748299121773691174926) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7527046280383705464964) (lf 6346391609265000529936) (lf 693635708891643924) (lf 7527046280383705464964)) (node (lf 93696104730989123407855638) (lf 8855274917277769089064) (lf 8781695129655400267858) (lf 93696104730989123407855638)) (node (lf 120410953392339) (lf 141300398063624) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584211025) (lf 909804095508938760) (lf 7584211025) (lf 7584211025))) (node (node (lf 7822230220957885309074) (lf 6641602569237720039448) (lf 130849265975318) (lf 7822230220957885309074)) (node (lf 4228341807) (lf 9371900847131911159852) (lf 4228341807) (lf 4228341807)) (node (lf 135804653068487) (lf 1098966829294845966) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 115454224252936) (lf 2039929) (lf 2039929))) (node (node (lf 121508719730843) (lf 7600842270470639566876) (lf 7305793443383040573466) (lf 121508719730843)) (node (lf 8412670172895966150788) (lf 8043618185729653817398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6241869909) (lf 141297579343898) (lf 6241869909) (lf 6241869909)) (node (lf 140204578824415) (lf 1125976880844029964) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 368653) (lf 9150368773764572102686) (lf 909834881834975282) (lf 368653)) (node (lf 121509793849541) (lf 9298140910026889052236) (lf 121509793849541) (lf 121509793849541)) (node (lf 1990851) (lf 891820489163980868) (lf 1990851) (lf 1990851)) (node (lf 3391835) (lf 1107963581577740302) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 10000375941) (lf 3539321) (lf 882783596854001678) (lf 10000375941)) (node (lf 1071961176731410574) (lf 7600896314765679738910) (lf 1126015363751493682) (lf 1071961176731410574)) (node (lf 114912858300615) (lf 9372026969911710318676) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905372803241) (lf 1098987171535028294) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 927837190414786698) (lf 8043555114444149587984) (lf 1098959680723894292) (lf 927837190414786698)) (node (lf 12416524441) (lf 9298275998224501112872) (lf 12416524441) (lf 12416524441)) (node (lf 64327135158341) (lf 725164211797442572) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867061) (lf 81367216062472) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 101165808427156) (lf 8043618169236979400728) (lf 1126007667169984534) (lf 101165808427156)) (node (lf 516145) (lf 9371783754641110941742) (lf 516145) (lf 516145)) (node (lf 14564384921) (lf 1157536164841340948) (lf 14564384921) (lf 14564384921)) (node (lf 69827377979451) (lf 945866977925742600) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 105014032031887) (lf 9150422815860589019164) (lf 108856349179940) (lf 105014032031887)) (node (lf 99135754527527676485877768) (lf 7822338323837052616762) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6376087631) (lf 1157562553523453978) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 8560172032700990390284) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597722763) (lf 878288799225069596) (lf 7748542316153569624078) (lf 9597722763)) (node (lf 32439284441139) (lf 8043708244528061857822) (lf 9076843027138708570180) (lf 32439284441139)) (node (lf 8781650092566125297862) (lf 9298276037806919712880) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8322416716) (lf 1157555960211685458) (lf 8322416716) (lf 8322416716))) (node (node (lf 936845490254913676) (lf 8855364976076177129488) (lf 7748542319452104507412) (lf 936845490254913676)) (node (lf 138001528610971) (lf 9371756731943835041836) (lf 138001528610971) (lf 138001528610971)) (node (lf 134704470319253) (lf 1157559254048997388) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664330421) (lf 127550328324104) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120407060603027) (lf 6715326497336932417564) (lf 1126015363751493654) (lf 120407060603027)) (node (lf 1450145) (lf 9372026949020989390894) (lf 1450145) (lf 1450145)) (node (lf 50033349713947) (lf 10804936726) (lf 50033349713947) (lf 50033349713947)) (node (lf 9298289549712696230074) (lf 639588114377064460) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 28590255439909) (lf 8855401011470265925660) (lf 909835981346619428) (lf 28590255439909)) (node (lf 6040420427) (lf 9371927876426256826426) (lf 6040420427) (lf 6040420427)) (node (lf 14966972575) (lf 141302814277668) (lf 14966972575) (lf 14966972575)) (node (lf 3473693) (lf 9224317869750525509644) (lf 3473693) (lf 3473693)))) (node (node (node (lf 112710479093899) (lf 6346364587667236257808) (lf 693635708220522516) (lf 112710479093899)) (node (lf 134702859460757) (lf 9298275992726942973982) (lf 9224480031222948347974) (lf 134702859460757)) (node (lf 14027448465) (lf 141296639508488) (lf 14027448465) (lf 14027448465)) (node (lf 140203907735727) (lf 1157562559160598638) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136283283) (lf 6420178589958019465240) (lf 945840589646282774) (lf 117110136283283)) (node (lf 12685107381) (lf 7896125292435443646508) (lf 12685107381) (lf 12685107381)) (node (lf 52232641470487) (lf 78073983025166) (lf 52232641470487) (lf 52232641470487)) (node (lf 69277219209270) (lf 107756703219720) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 51129237069845) (lf 6641602571436743295004) (lf 1098962979258662938) (lf 51129237069845)) (node (lf 112713432342661) (lf 8043735278220454035508) (lf 112713432342661) (lf 112713432342661)) (node (lf 138003676356811) (lf 134148203487254) (lf 138003676356811) (lf 138003676356811)) (node (lf 2089087) (lf 7748299120674179547148) (lf 2089087) (lf 2089087))) (node (node (lf 15637881001) (lf 7822194193255813709854) (lf 1108000964973576228) (lf 15637881001)) (node (lf 1679437) (lf 9298276015816687157320) (lf 1679437) (lf 1679437)) (node (lf 1810593) (lf 141300800766002) (lf 1810593) (lf 1810593)) (node (lf 3424585) (lf 9076464695083194810382) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1171471) (lf 7379409277394614468624) (lf 9002704743684521541652) (lf 1171471)) (node (lf 1515577) (lf 7600959370658021179432) (lf 9076897090125446414440) (lf 1515577)) (node (lf 133604958691475) (lf 141300800765960) (lf 133604958691475) (lf 133604958691475)) (node (lf 111225898279995991730552880) (lf 1107962482066030600) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 2080579607) (lf 9297933715856727310360) (lf 107756703334422) (lf 2080579607)) (node (lf 8523341879) (lf 9371909854331165917228) (lf 8523341879) (lf 8523341879)) (node (lf 1108004270019068102) (lf 1125988427059118094) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 66528440295513) (lf 135247849472008) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 8117414157133615939732) (lf 7822230220953321111580) (lf 7453376403172240179226) (lf 8117414157133615939732)) (node (lf 5839118407) (lf 7822338321638029361206) (lf 5839118407) (lf 5839118407)) (node (lf 6241820749) (lf 891801247240732698) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099733975230) (lf 7305604284502109274124) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12617908397) (lf 7527082316872943042590) (lf 1126007667169984562) (lf 12617908397)) (node (lf 990906280989769924) (lf 9298276018015710412876) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16443547845) (lf 1157540566109143108) (lf 16443547845) (lf 16443547845)) (node (lf 3408225) (lf 7231817309306648477710) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 122889) (lf 3441021) (lf 1044913185855258638) (lf 122889)) (node (lf 3288702993) (lf 8855274911780210950174) (lf 1108019656671526962) (lf 3288702993)) (node (lf 114912858267791) (lf 9371927891819419615318) (lf 114912858267791) (lf 114912858267791)) (node (lf 1117024664621449384) (lf 1157562556476244038) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 9346855575561) (lf 7527082309176361648144) (lf 7748515297854340235284) (lf 9346855575561)) (node (lf 4094124059) (lf 7527055302971760164908) (lf 4094124059) (lf 4094124059)) (node (lf 64327672045637) (lf 141296639705100) (lf 64327672045637) (lf 64327672045637)) (node (lf 68177774944308) (lf 945837291111350280) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 972878685320454292) (lf 8855337958876459368472) (lf 1071965570347876374) (lf 972878685320454292)) (node (lf 1564861) (lf 7600977388355065577518) (lf 1564861) (lf 1564861)) (node (lf 14564270233) (lf 1157552657516003348) (lf 14564270233) (lf 14564270233)) (node (lf 68177976049722) (lf 1107996566926999560) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 8191210140627843104910) (lf 8043681221830785957916) (lf 130849266090020) (lf 8191210140627843104910)) (node (lf 128106595147973) (lf 9298077849736501100602) (lf 128106595147973) (lf 128106595147973)) (node (lf 6376054815) (lf 107762944606244) (lf 6376054815) (lf 6376054815)) (node (lf 3440913) (lf 7453376395475658784780) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13624270987) (lf 878304192522305566) (lf 9076707889463073259534) (lf 13624270987)) (node (lf 3892756531) (lf 9371873817837565493278) (lf 9224444001326417690692) (lf 3892756531)) (node (lf 1712209) (lf 88520216551438) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1126015366369067090) (lf 1957999) (lf 1957999))) (node (node (lf 115459056894099) (lf 9298275985030361579536) (lf 8560235087493820203028) (lf 115459056894099)) (node (lf 1126004373065261210) (lf 7896044227642150830124) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 134705007206597) (lf 666610812391161870) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618382004) (lf 137447140933640) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 102815008776339) (lf 7600770212876601507868) (lf 1108016358136594454) (lf 102815008776339)) (node (lf 1614019) (lf 7822239241346715402292) (lf 1614019) (lf 1614019)) (node (lf 104576584825608357357961242) (lf 107760797122582) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084797) (lf 7231763265011608305676) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12282355881) (lf 9371927859933582409756) (lf 1098987168514752548) (lf 12282355881)) (node (lf 113813212455051) (lf 9298276008120105762874) (lf 113813212455051) (lf 113813212455051)) (node (lf 761945) (lf 134151224066084) (lf 761945) (lf 761945)) (node (lf 3490079) (lf 9224479999337111142412) (lf 3490079) (lf 3490079)))) (node (node (node (lf 112710479126669) (lf 5829873768000938803216) (lf 891794094777614356) (lf 112710479126669)) (node (lf 134152768102548) (lf 8043555127638289121320) (lf 8781695125257353756746) (lf 134152768102548)) (node (lf 16174948553) (lf 141297176444936) (lf 16174948553) (lf 16174948553)) (node (lf 140203773255855) (lf 1157562559697469558) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117108257235077) (lf 7600770210677578252312) (lf 1107970178647539734) (lf 117108257235077)) (node (lf 12685058221) (lf 9298077842039919706156) (lf 12685058221) (lf 12685058221)) (node (lf 65426780905495) (lf 891801246435426318) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 127550328438792) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 85837127663781805736280084) (lf 8043555121041219354652) (lf 891797393312727066) (lf 85837127663781805736280084)) (node (lf 125908377247941) (lf 9371900851529957670964) (lf 125908377247941) (lf 125908377247941)) (node (lf 138003407855771) (lf 141303753916438) (lf 138003407855771) (lf 138003407855771)) (node (lf 69826975227999) (lf 882782497342144524) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 376876) (lf 9297933719155262193694) (lf 1108013059601661988) (lf 376876)) (node (lf 6241755211) (lf 9298086866831360507980) (lf 6241755211) (lf 6241755211)) (node (lf 2105553) (lf 141302814277682) (lf 2105553) (lf 2105553)) (node (lf 3359055) (lf 78068681195534) (lf 3359055) (lf 3359055)))) (node (node (node (lf 25840603766799) (lf 8855148803294062952464) (lf 891794094777729044) (lf 25840603766799)) (node (lf 3825639449) (lf 8855355982071061905448) (lf 3825639449) (lf 3825639449)) (node (lf 133605361344659) (lf 141303216979976) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153054011731607728) (lf 78067741605896) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 47832447000599) (lf 7379508360984463310872) (lf 127550328553494) (lf 47832447000599)) (node (lf 12819325111) (lf 9371927868729675431980) (lf 12819325111) (lf 12819325111)) (node (lf 5973401673) (lf 725164212334313492) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955258445950812216) (lf 945863679390810120) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 17044242358287) (lf 6863008536317934354460) (lf 9002902905366661087258) (lf 17044242358287)) (node (lf 113263121064130) (lf 9371900852629469298742) (lf 113263121064130) (lf 113263121064130)) (node (lf 8389369885) (lf 1157536165243994138) (lf 8389369885) (lf 8389369885)) (node (lf 1056895) (lf 882782497342259212) (lf 1056895) (lf 1056895))) (node (node (lf 103365905588364) (lf 8043591150937750011934) (lf 1071965570347876402) (lf 103365905588364)) (node (lf 1695823) (lf 9298140911126400680014) (lf 1695823) (lf 1695823)) (node (lf 66528037642281) (lf 1157559257807093828) (lf 66528037642281) (lf 66528037642281)) (node (lf 3514795) (lf 9002704740385986658318) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 581647) (lf 3359103) (lf 7748515294555805351950) (lf 581647)) (node (lf 11879702697) (lf 8043681222930297585694) (lf 9002902928456405270596) (lf 11879702697)) (node (lf 113813078204559) (lf 9298276023513268551766) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846282987) (lf 1157552661139882058) (lf 16846282987) (lf 16846282987))) (node (node (lf 82209907356971112272592904) (lf 7822257235954015617040) (lf 9224254823753788719124) (lf 82209907356971112272592904)) (node (lf 4228341787) (lf 9297942734051098345516) (lf 4228341787) (lf 4228341787)) (node (lf 119311307530437) (lf 1157532865769537548) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664576181) (lf 1125981278890524680) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 50031738724379) (lf 9371927857734559154200) (lf 1044946171204288534) (lf 50031738724379)) (node (lf 2105535) (lf 8855364992568851546158) (lf 2105535) (lf 2105535)) (node (lf 67626206978123) (lf 1157559254585868308) (lf 67626206978123) (lf 67626206978123)) (node (lf 140204578857179) (lf 1126015363751493640) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 270365) (lf 7896125283639350624284) (lf 891820483057057828) (lf 270365)) (node (lf 8560262142083443769540) (lf 9371873833230728282170) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 14967070935) (lf 141300532297764) (lf 14967070935) (lf 14967070935)) (node (lf 3408153) (lf 9002902897670079692812) (lf 3408153) (lf 3408153)))) (node (node (node (lf 42333143965709) (lf 1135014319085289502) (lf 9224317870850037137422) (lf 42333143965709)) (node (lf 64325524299827) (lf 9298122870339612098590) (lf 7748542346939895201862) (lf 64325524299827)) (node (lf 5436465169) (lf 141300800765985) (lf 5436465169) (lf 5436465169)) (node (lf 69826438094895) (lf 1157559260223012968) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46732801155093) (lf 6715317487938654404632) (lf 9224443974938138624020) (lf 46732801155093)) (node (lf 4094124077) (lf 9297996777246626889772) (lf 4094124077) (lf 4094124077)) (node (lf 8117540287063797563540) (lf 88520215674894) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 891797393312530440) (lf 2023543) (lf 2023543))) (node (node (lf 6862900449933387776138) (lf 8855148809891132719132) (lf 1126035154961088534) (lf 6862900449933387776138)) (node (lf 1613893) (lf 8043618184630142189620) (lf 1613893) (lf 1613893)) (node (lf 138003542139091) (lf 111061479538710) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389566525) (lf 9002650696090946486284) (lf 8389566525) (lf 8389566525))) (node (node (lf 1491118) (lf 6862945487022662680606) (lf 1044946171204288548) (lf 1491118)) (node (lf 129207314800843) (lf 9298077857433082495048) (lf 129207314800843) (lf 129207314800843)) (node (lf 1827037) (lf 135248588226596) (lf 1827037) (lf 1827037)) (node (lf 3359031) (lf 666610813532012558) (lf 3359031) (lf 3359031)))) (node (node (node (lf 112711552835717) (lf 7379400270195359711248) (lf 1071938082556788756) (lf 112711552835717)) (node (lf 65424767508531) (lf 8855247895680004816936) (lf 9076870052035007725642) (lf 65424767508531)) (node (lf 49483795300435) (lf 10804822024) (lf 49483795300435) (lf 49483795300435)) (node (lf 1144046262788145326) (lf 76968229961736) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 117110136348821) (lf 9297870665461944008728) (lf 108856349065238) (lf 117110136348821)) (node (lf 16980091053) (lf 9371873825534146887724) (lf 16980091053) (lf 16980091053)) (node (lf 135804250415303) (lf 945844441963970574) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050661371822262) (lf 137447141048328) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 103914386186389) (lf 6715398554930970476572) (lf 1071941381091901466) (lf 103914386186389)) (node (lf 8412670172896167502018) (lf 9298239976024551850036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9224371956933029675162) (lf 88521021095962) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138711704186634616894) (lf 1044912086343401484) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 401453) (lf 7379481342685233922078) (lf 1108019656671526948) (lf 401453)) (node (lf 6241755205) (lf 9298113888429124780108) (lf 6241755205) (lf 6241755205)) (node (lf 1990885) (lf 141303619682354) (lf 1990885) (lf 1990885)) (node (lf 3359063) (lf 945833992576483342) (lf 3359063) (lf 3359063)))) (node (node (node (lf 43433863667727) (lf 8855193839290336739344) (lf 1071938082556903444) (lf 43433863667727)) (node (lf 8120639513) (lf 8855392010868080934952) (lf 8120639513) (lf 8120639513)) (node (lf 8929206032956583854226) (lf 137449758998536) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846332147) (lf 909805195020582920) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838921751) (lf 8855247886883911794712) (lf 137447141163030) (lf 5838921751)) (node (lf 12819292335) (lf 9298276000423524368428) (lf 12819292335) (lf 12819292335)) (node (lf 8120901717) (lf 88520618557460) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554777) (lf 1107993268392067080) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 52228882915343) (lf 9371765730346996776988) (lf 9224281848650087874586) (lf 52228882915343)) (node (lf 57729259987013) (lf 9372026953419035902006) (lf 57729259987013) (lf 57729259987013)) (node (lf 14832853149) (lf 1157552657918656538) (lf 14832853149) (lf 14832853149)) (node (lf 2105599) (lf 1044912086343516172) (lf 2105599) (lf 2105599))) (node (node (lf 7449600047) (lf 6863008537417445982238) (lf 945866977925742642) (lf 7449600047)) (node (lf 52232104534087) (lf 9372026966613175435342) (lf 52232104534087) (lf 52232104534087)) (node (lf 65978214719528) (lf 909835981346619425) (lf 65978214719528) (lf 65978214719528)) (node (lf 3506545) (lf 891790796242845710) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p39024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e145bf8783170229845b685f50a061e045c18a090c4e226c02c8b749087174c199832d0225031e3bf878516fe1e0c5c08a6116da17d43c08b8310862ddc34680c71562299c95e4ab186ca4bec2f78e3e818f1dfc5bb85cd0bae1dfc3c08b830f0a2dfc5308b6d0c4e2dd41fa803b07de00cc3c18b810bea210c2e98333065a18a4558805900be018444d897f26f209fc13c8909167200340638112a6ef1e143c185eb0c2929863bf878516fe1e045c18a6126d54dd63c18781065a0c9c2f786bd06ce004c128536981664abe007800c94c31dfc3c28b7f255e29849b487811706174c196862915624d7444d802726e94d8e019800ca55f1dfc3c18b810f0a2dfc3c08b831086175c2e985cd0c524ddc558935d11364d8c1f783f5074a00cc01d805f00c217cc4bf937916ee4dec504868b0d1e131c9578b38a6f71dfc3c18b811086174c199832d0a0e242408b80c9001928263c0877f17060b342bb878516fe111c10e81a30f062e043ba833314114de63c0877f17060b342bb878516fe111c10e81a30f062e043ba83330d1a13fc504c6fb100a201c3c387890f561e5c3f88159014216f408c817f00de4ce450453638efe1e145bf8781170618a455893770f062e043ba85d30b9a0ccc1968327067e0d2c5bb868d09fe15c49b885f30df620143c387d9093a02e408b8909017a4d8a9b8c331065a07429b4c77f0f062e043c28b7f06620cb49b485f30bee0744530536f82e24db601c800ca57f1e043bf8b830eea1714199831f0aee0b342de8159062a061c08c92bea6d31dfc3c18b810f0a2dfc3c08b830bae1734314862715622dd49bb937126da0fd401d805900c2226c4bf81a3043a15dc16693670f2a1e1c3d5815902b64da4283936f12114dde3bf87831702174c196827f26eb4b84484537380a200329b8c77f0f062e045bb84ff0f022e0c346878516fe189c5ba862915621dd419883270df6201c3c4879726ba226c10e81f726cf00ec02c889b03464d9a9b7c77f0f0a2dfc3c08b831086175c2e985cd06660cb408b80d7019218a4313800d15622dd402883f4a6db1dfc3c28b7f0f022e0c1a5936b8c4e2dd29b4c1190efe1e0c5c0878516fe1e045c187750bae174c2e68333064e02e4263816f0d1625fc37d814d100e18a4313878915622dd43cb83f500b2226c10e9367888e02929b2c6b50cfa13b29b1c97f00c205ca9b0c80526bf2054409535d8bae0ccc1988059015d4d6e24d930710091e9e3c787a6a6b3375c1538e44a6af1c446c753559ca60a9c6ef5353a5b220129a8c5cd06660c9c0b980b102e14d3e05a800ca69b385c2008e4ea6970f541d753498bae174c00883a4a68f02d49a2c03500194d0e12481b4a6831dfc2d685daa67f15fc0998170a67b4cf416182bf12b54cf64a882cb13214cee19c837aa65f114499753158b8a1dfc98a5339863e17140cb5337826204b400653358062019a999c5bd0ebe207c3f6532d834e15fc996531d84f21dec15e871326392e1e0d382d305ee0cd25b2cb6501fa2e1a998c67f0bd14cbe1a583a0a65b16842ed41458a2213020a1c145000e050a98cc3370896168499393190bb60ecc28883668cf71e1422b867a993f327464f8334a6571a0c13653298f0a19ea993c5790af60d9a67eccfd19f60cd2992c0b101c51f0e3e18314a6471994322531988964c642ed532187660fca98fc33706c94c763af9305a60a0c5298dc67d0dbd4c661ca8430a62f0ce40065315886210d4310865aa62700c403153118d061b72987c78f0ff14c363c48806a61716f43d588150fdd4c260d3858900c205c2983c8150fb11fd63c687f50b794c163e0881f9042207a981c3b30ab94c068e8852f238d4bfe6cc8d9706694bf62e483a4a5f717b41b252f989fe127297bc4bb04a54bd63098708a5e70d2c25e4dc39b86371419a52f183524b842e98334a5df1a0c2f452ed85ae094a087c1a9021d4bae2c3874ca5d31da432d52e7860e1d9410752e585ee0ac296ac33725a94b8e28992e08a2f06a428b8114a5c306a408a52df8eca1b9296ec61f0bd10dd619c83748ec71ddc3b152db8ef215dc18a815b0f864b6640a87aaa5af1df433783150ff61ff43e352d5895a11fa969c5bd0fca20843f647df90421f7a3ebc8210fad4b463c287810efe301431d8bfca59f1e0454f8b1a94d31714199831f02720652533c331064e00440fb4a638f0a1e0c5348a630bea299a966c3f707614b2e35a84c0a593100c1d852c7870a31f2962c61f25871e143bf8658a583090c0da52bf832a282295ec62915614aee1e78348a5730cec00883e906cd4ade1988327006600441f481ef00d54ad62478462a567004c00652b181c24abe067800ca55b053409152ab89921192954c69108c54a9e1cb8614a54b123c1a452a38d821192950c2b10e514a7e728848f1bf14a76008800ca53702fc68f529987b20eba94bc14d01854a56059800ca5231e0c3c0832d064e1ad49488250a527090c11a52918f061e0425786b2a51f091411a528d879e0eba940c40107612a7e3c2878125022a7a945c01124f14a261e983aea50f1e0c3bf84e50db94a161528236a5070d2c1f752818f0a1e04315862d16592a7e54f8627153949fe193831f056149f60ec927b83c636ca93cc02f001949de27586dca4eb18ac3168c24a4e7175c2e98373073d) (ReplayFast.packedGroup 6 0x141c0d0878118661dd4198832d063e1a2c016938727b603c4063826d0d7e19f437b88050f0e07442f59383137615dc9d553db836634b29c3c77f0f0a4d4c526938d12461e0c3c0832d063e17bc5c093d90d6619f413680c701e24e1a98dc7830efe4c6a9c3c77f0f061e1461885d30b8a355c2769386a7b31e0c3c084ab27af1a0435947a190121e829e3c5d706660cc404280aca77f1dfc3c2938d12460cc41968327001e00449df93c703a217ac1288b6ca77f1e043bf878518661e0c61885d30b9a0cb419393bea78f4e343c2878326f22fb49a45353865a0c7c9e3935304d94e9e6dd8d1f0482377a9a9cb390efe1e149c689230f0230cc42387831862175c2e985c506660cb4193831f033206549e79353251609445b0868f27a61a1494383a1179a210c97b85eb274e38429e9c7830f02174c2e6929b097e1ada9a9c77f0f0a211c59c831f0b8a0ccc0ca93cf02321afc3c18c31271a248c13f8507034200ec3c08c330eea4f3405a89bb253615dc166868b02b24d4c37b53cf801e4f2e058800ca78f2ce43bf8785271a248c4238783278e1b7c33e86852536003c00680b1279d4a6e3c0877f0f0a30cc3c18c310ba61734196832704aa130494d53c7818e2ce43bf87830f0a30c49c689230f0230cc423832d064e4f1c006800f00224f2c12886c516c2307434793d292ff26ec2bb80bb26f625fc08453d58f8a0c529e9c5d30b8a0ccc198832d063e066427881bd037e074404483770c162db49e8cd5518f6040468f53c78efe1e0c3c28c310ba61714199831f278e1b1460e84ed016a065259cc333005e2ce29e3c77f0f0a4e3449185d30b8a4f3c05a8d5709da4f1a9e7c5c506660c7c0ca53cd8b9a0ccc193812702dd4f2e6f087850efe0cb4193800f04a23704690824116c14f2615a8bb4a78f03dc60e53c5865a0c9c12853c3865a4f061938252a77f131c12d929b981e4a6c5b053bd8bda18529ddc42b0cbd4c563c2877f0bae4c5432f53b98aea16f29dbc1a1021a02949dac7a110121e5a9d9cc0f01be2d8206cc7810efe1e14619878318621a343478c0f01b22d823dfc8210f7d4ec62e98333065a003c08b53af8abe1c2c3a05367809e01349b38ad8a6174c2c0ac53ad8f0a1dfc2eb85cd06660cc419383f1077600dc01c83b7184e02ac0b8933917fe22d44dd8a4d00f2047466253ab8bae17343d5937b00760fd29d4c80d0f4b1fdc3d253a798f60e046fb53a5806e00329c4c5f927114e8e3c2877f041a196a9d0ce0b1c3e100471d539f81624d129bdc2cd02b537a6059847c951b09e437d4843a6f6210c6f483851be103563c2877f01aa17d454640d58f0a1dfc06a8bcc96ff17dc5bf539da7361fb29b7c5cd06660c9c9b780e48f171e2c3cc539b90421ed29ccc5d30b8a02cc275539780260d9a9cac25d0d9d4dde3c1877f0cfa1b7495fc4c908c12ce60189338805b00b419b92be805b2b640168c9b26ee4dec2e985d707422ce29bdc84307124dea9bbc02d1936174c2eb83a115b2319c6f48df1070a2ce264dc5d30bae0e849bb4b398f0a1e043bf8bd30c4e2f32016c02d0bd61e143c1861506fa0ce464d8b3926fb319c00c8d38a6d71e143c0877f26d64df46194b398bd62b643c18781272a1ad4359938301c2226c59c9396a72b2b643c0877f064e0c7c2f1867d0cfe1a041e99397001e4e54018803311360ad4713936b054e2eea9cbc331064e07dc9b5937ea72b17342e2832d063e0034058855f04da0f2c0638e2504c6350264dcdc915b2326c9c9c483068d326e3c187810b9a171435985e30cfe1a041f083d31936373c007803307960034058855ea72314b4232538f8bc61aca9c6c331063e0c9c19692f0a71702bc45a402d95b20cc41968327063e4bc40164a8d8bf62a32016c331065a07442eb85d3074a1e0c3c0877f26f2189c61a8bd3124a2a4c2fa802c94eb37e41e98e2481ab17dc53a40d38f061e0406a80d30d6d4e260158c74a70f1b1460e53858f061e043bf8c350d8a30829c1c7830f021ad406f86b2a70316f437d930d0fe14dfe3c0877f0f0a30cc198832703ee4df63158b02a6d71e143bf936aa6f70e0470553798f0a1e0c30e877f1862248c5468bcd0bf600b60168c74a6d7189c9b3c62d15f94d763c18781019a032c35b52f78f0a1e0c2eb85d30742185295fc4bb26e94af6196831f04d94a6e347929a97db17ac30b4b81865a0c9c97b82508f1f1e3c3ce4ad991362b625bfc02718e92dde14a81d896eb15646bf4b6d8f061e042e985cd0d6a1adc34084be9673175c199833100da01ac01780ac95b31dfc3c28bed0f022fc43148ad894c30c9c198877f0f0a2fb43c08bf10c5207cc56c497f8f5620543cf49098f161fea44dc331064e07ba421cc6b18ce0dfc63a46bd8ffa1f4235bc6bd0bbe1ada063c7850f021dfc5c18b7f257a1dfc3c28b7f0f022e0c063936a8f2b02e426340c78efe1e0c5c080c7121209fc0d08a6116da140c3c28b7f0886210c504803b00c201644bf889b043a4d9c3ca87970f321e1c3c4878b0f561e843e387f3257e042a504c331064e07da421c77f018e24245308b6d00524d7444d40c7818e1dfc3c18b8106620c9c5ba8b771086036406a8b3912fe09e450481f696ef031c3bf878317021e045c1868f167203644214b758efe1e145bf8781257a2e0a504c03b0efe)) (q (ReplayFast.packedGroup 6 0x30cc3c18c310d1a1a3c9d940d9a6a6092c50440c984964eb42e680c90496175c1f940d79aee0f6464840c981921e143bf80d7184e155408c84390496211c2e985cd06620cb4193831f25e2248c3cf8c0f01b202c4534929b097e29342f780f101e6031c60e826d0db217a41dc8d2c81b31e143bf80c902321e7c6078331063e0c9c19692f10f0603642ef868926f218540e846898f0a1dfc06481190f3e035c61385550f221e143bf80c902321e7c60780d90f0630c4198831f064e0cb421c92f1124609fc28380d7184e15542ac80390f0230cc1668577033e211c3ba810102ae1eac3c388050fb217cc37d86f90d161afc34447d98bae174c1d2835300191e7e3bf87830f0a30c4198831f064e0cb4978892304fe141c2eb8333049602bc45a878118660b342bb819f0eea174c34680bd0fb2055c3c387ad0f3e20143c4810d0df61f6c01485f3093a2f3419f83a481b31dfc3c280c90072211c00684830efe1e14198831f064e0cb497889230bae0ccc12580af116a032406b8c270aaa03645e680290f23118c639453b8ba617141bb84ea81b31e0c3c085d70ba617341a983a5097e12f407085eb0d69035e3c2877f01ae163460e85d30b8a163c5ff831f0666164c5268199083e13ac22d8781186615dc0648119074e16d40378083116a0224597821301b21e443f2853b0e16146c05a80390296051c19382b281b310e43c0877f0f0a30cc1668577033e0cc41968327063e1e4c3d480a302ae0404978892281af1e043bf87851866035c5da871101b1035e06b83dd864e0c7c15940d9819204641d387810efe1e1461982cd0aee067c3c18c310eea0cb419385390fca1e443d4881102ae1d0405c868b0d1e09545b040d78a36032408c83a708721e043bf878518660b342bb819f0ba61714199832d063e1c2c31185390e4e1f9434186870f2209b427687a9018e30740ab80f701724d5a064c3a708721e143c0877f0b8a0ccc196831f032a29340648c27023a036449180f1018e035c6c7862326561c9a06bc7810efe1e146198327063e035a06cc77f0f0a0c7c2e28333032a29342c9811d0f0230cc1668577033e174c1968327022602e40ab87a90f221f9429c80d78e161c449e440c98f021dfc3c28c33059a15dc0cf824b0bae174c2e68333065a032406b8923022602e406c81571b0e1ec4016878d10362bf41fa40d788721dfc3c2831f0b8a0ccc0ca8a4d01e61e0c61885070192146c3c08c33059a15dc0cf8817181e1a3405e81570f5a1e2423287db093503263bf8785063e171421c8333032a2934193817b02362ed40648c0f271a248c05e83dd0e160ada064c77f0f0a0ccc2e9832d102e248c089877f0f0a0c7c2e28439066606545268817124605dc06c80d7019200dc1dd802d19d10326064877f0f0a2986423800c902f1dfc3c2831f0b8a10e41998195149a1e04619878318621dd42e985cd0a0e09fc0798c1d08ce13b42af86bf0e16204c345868f097a2e045b04813859a15dc3a093610ded03263bf8785063e171421c8333032a293408d8bb502f61e0461982cd0aee1e0c61887750ba60c9c15a870b0aa602dc05c83dd181e033c0648b6112461a3c13c850701e61d0460e881309da1e1c35f88050ded0f763c0877f0f0a30cc1668577033e092c3c18c310eea175c19983310d1a13fc3a08813102e206c3c387890f1a1fbc3ed87b10b7a12749bd83dd14c20ecc5ff843f27154ebe23384bea75b0c9c1988d2d83da4d4a57ec2cd0aee1dd42e685c50d1617bc9ec93ae887310e43bf878504960c9c19881f715fa07ac69653878bae1734198832700724e0e0f9936787e64d4e9b58ad88fb31dfc3c285d706620ccc12580af116a1f643d58781186615dc0cf87831862173434684ff26ce4dec24e803f067e4d4a9b3c7850efe174c199832d017202f49abc11712454d4e1fa8a6092ff12ec9d6800c88733234125c7810efe1e146198783186200ec9c689230342141c13f843916c2092c4bf824b277e1dfc3c29353149a4e3449181a1108e1734199832726ae05bc08c8031266e4d9c0068bb5102204bc1748791184e1ed42c98188a6af092c3c0877f0f0a30cc3c18c3108722d8434793bf108e4d5c006935d1aa94d9e3c0877f0f0a30cc3c18c3108722d8434782c7277e211c3ba8031266e00345da812f184e15ac388874084971e043bf878518661e0c618843916c21a3c9df9353149a4e34491827f0a0e00ec4238775065a0c7c07980f1183a031c13686bf0db21bdc40287870f561ef44dd824b0062057400680b525364f4c2f786b48f7b06842bb80bb26f5092e3bf87830f0a30c49c6892304fe141c3ba8781186610e45b0868f26a6293407880c7065a0c7c13686bf0dee20143c388130f7a0b1c9df88470b9a0ccc193816f0172092c9ab800d26ba03346c38c0f0ae21d0438582a927914d5e3c0877f0f0a4d9c6194bed823a4d5a403c1ef00d910e63c28783065a0c9c9c1843917da094a21cc32d064e094c3c2877f2706175c9c385d3074606f49e09353149a1e0c618938d124609fc28381a10f0230cc3ba832d063e1a2c2f7826d0d7e19f436e86f70d660dcc403834b17fe1e2456c859b08721fc49dc53c1a7064e1c9d5c5d70ba60e929c3d38d26f14e0e19693c1278a02e40e082390efe1e149a98a4d0f0630c49c6892304fe) (q (ReplayFast.packedGroup 6 0x45c0b78925016a04bc01484c109d630b46398c1108ba3082066c00301921e043bf8783186a2f4c2fa8785273202cc42386c516fe177c30a40c58f021dfc42485d70ba60e84008840b0a76003406280cd124914ee3bf878101920134027853b160503363bf87810bae0cc419980ad117200ec064821d088e1e0c61a85070ba60e840088c9104fe4edc0138a93063e1714205815d032e29441d185ed019a4e6405992b90d8a1b8c0db84310fb5102e2e985d707420044648877f0f020cc419980ad11721714196831f022e315c65e8d07124a009c2058a931a36066467a931514a203c40db8b82992300b43c0877f10920ccc2e985cd065a0c9c05c811702de2494018800d016a051412a8c11017e2d8a618c0b9005a1e043bf832d064e26f405d8c2784b62d8a205c7810efe175c2e28637081610d46024c1d805a1e043bf8783186a174c2e6832d064e096c2638b630d223042580ccc90f021dfc44d81e31605211e3c0877f0b8a0c7c199819914a221242eb8ce31c1635240bb8d7f0162003401c8e1f0862100c60247db8f021dfc60280c9166a18f43c0877f180a1e1459a865f00f633923cdc7f70f351e4e10e844701410eee3c187da869f0d3c1a99374805b211c3c98b01072e0eec01693c516d92c0642387810efe0ccc196802d0ba6045c49285d707422f345804b7f8f061dfc36e4b018ba6171427587830efe1ac4491c67d0db91ac63c0877f065a0c7c35848478f061e4c1dd87db8f0a18523dace0b1a92134c714479f91722dfc54947998f322c0a3c9c77f0f0200b43c18c3501920ccc2e9832d022e24949b88a930bee345c63a81011a910eee3c0877f0776226c58146b184da1e4a1ddc77f0f020eec3588b630bd617bc3cf47ab80624d3a3cfc7810efe1e0c61a85d70ba60cc419681d1074a2a4c06a81ad1b5d1e663c0877f019214ee3158bf087770c9c016832d0f021e0c504402d8f021dfc3c18c35109203242eb85d30b9a00b444d853b077617742ef85ef0bd6248c1f7839f001e00cc5e9800d0bea02cc9cc8e0b1c5235242698c2089771a0494843bb913614ec3c0877f1092175c2e983bb07462f4c42183658976004c1b243bb913614ec3bf8781160600b442487830ba617342e28c9b179a12ec0098c110d6619fc33e84e918420eec616845d14d10eee2ad855f07764f2a3c9cbed17051e3633e830b8bd617a20aac1a300f2166c05087930f3220843fe87b50f5e062c18581548f1303243c0877f0bae174c198832d03a20e8c549938917a514ee016853b00761e043bf878d0066013c3c48b030f561e7c3d8c1e31b5d1eae01687850f06175c2e685eb0c2a0e5c1f7479f8f021dfc3c18c3501920cc419685f703a22a4a3c4c0c90efe1e7c01680b90d1603243c1877f0bae17340cf8577059a056c3d686290f120fbc58087db067e12ec97c8ae68f1b0ce4345853b0d12003c05c803b0f021dfc3ba85cd0b8a0ccc193831f001a4d740598195108e2c0c4ae82cd033e15dc0ad87b10f1a206c3a0870b056a157c3d54847863e1714199819501921e043bf8629137a2944362867d108d1b163c0877f0f0630d42e985c5065a0c7c276826d1842031c36280fd1aad211e3c0877f063e17141998195019218a452887830dba13244238a6983c636a2423c84703c6358a423c11d08c91a2601893ce8a770ce434488470a7600b405892b31839282612886b68a7717342eb8a09184e4d4c19c8a69018e0cb418f8c1d04da19f449187830efe1b742f787810d660d2c29d83b507e5309e5048c2694d328245348c27979a4d4c60ec5d717ff17341fa4bcd8bde4f62534c25d26360ccc19685d30226282406485c509da2f345f686290f061dfc5808aef0d8a29a25f6c7810efe4e145348c20979b03243c0877f11e218a44924bb58cfa4ddc24186b296c3068413f850702124ea437d4b2f90362bf63fb87b094db19f42f44a6981ee355a530c35907e9211e93f88469247175c2e689230bd126ee2f785e88497092c4db899302422512125c24b143a04745d7497f9b0619946bf49238bde0fd245ac3390bd1211e45a8791108d22d62e683270f021dfc2eb83310cfe1ca43119382908f0c9c19881ed01921e043bf8bbb0c522b0240bc34b07e91e463c882ab054a3792344c331064e07cc34447d98242363a3c8cd8f054e359a344c6890f211eae3c0877f1606276457b8bed15811a2601b86888f234e1c198831f14121a249a983bb076e0ef4961820f0b9a0c9c199817101921e043bf8791137a1e7e314895c8f230ccc99c85d7066202ac06487810efe1e4431488b9166a301401e807b19091e46064877f15be2a844ec8af70c7a04746c146898bae17349b3443981921e0c3bf8bb90bee29b2125c11f0236291a06fc6650191036615581d881a7034c43280431125034e01f804112b9032621c824b01921a2465740c981b2092c3bf8785019226ec9a883270b9a0ccc0b98781108e1e0c3c380d312fe1ada069c77f0f0a03244dd83270496173419981730f0e034c06c9351108e175c06f936f07e51e1e3c1878101b6037435b468981b21dfc3c285d706620ccc12580af116a10e42e68327019226ec0b98c7b012e33a4344801307e91a263bf87850666092c2e68327019226ec0b8803526a2298221cc32704961734199877f0f0a03244dd81730f02) (ReplayFast.packedGroup 6 0x76a5cfca370f0a1dfc5cd863b173d2fb612e823694fb2c2c3878b2c94f71c341d84a6f94f629f42fa8a6e95231e0c3bf80d51521191e3a8864697cf394471a8bcd1bf12f4e60a870f182d2f163638718977730bc54585fb17952da63c080c716ce1c345b44b978e261c440164b83963a2fe43878bf6964b0aac0ed4b1d8f021dfc5cc8b9f0e1a2e7254ec3d31ad52a6654e8639153125465598951007e22124dec77f137a2b7a565c1d30e1e2c8a4dec5d7074e17341f9878515962b6c54c863b160522e6198806f063e083c1d385cd0b8a0c9c15b856111722c745838b99040226f258ec3a70b9a17142b0833300de4ce420489bd142a01fc58448b9874e17342e28561066601bc99c87810efe22ac100840911722c945918b1d0e1e1f625bfc70d157d2d8e5c98629172d2d861d380d70a662a3259cc3cf07592cd61bf83449623079c6554b0387b232aa580cab30e262b42549cab90e1e2bd2546c3d9196928de31f863d019126f66c185331c9d22ae6c182ab1c9d225644a88ab00fe21c2492c07900f6278a45cc7850efe28dc518863b13c122be29983ae90932f9c5f2862915a1211e56c87850f022f543fec639159618a45eb404996721e143c08b1f14622ff403b88af009601245ea862d15b51fee5888bc50c762f023edc19f017a09ec086469d8d3a1aac2f445a38b461dca3e9c33d029212042d581988fa30b843a545e588a215ec2ed43658bca17741b2466f8efa19ba3cfc781051a1a9438240ed834e05ca073c0ed0006039a3cec28501891e662df85c307e51e2628585a70896176a362c5bd273a0632237c19f0582047c0ab43bb8486092484441558d020cf405984af08fd045e01983c6818b143c089402d88de00b43c480c5005e1e043bf8849066617342e28327063e4f3c00680b3056206545dd8a510f221b1434187290e56188c2ae402d805a0cb4193877f0f02174c1dd85cd098e30443c18c3502aa1dfc3c08333065a174c08b8925005a4f423c4c3bb001e1f4a358c6830e5111be19883271a5a175c5ff83bb818a11bc1dd802f006e175c2e68331064e4e0a237c02d0f021dfc3c18c350666175c2e985cd06620cb41938011002605cc057825b022e26f445c8b63124a02ec68f8c570d2200a4608835317a50eee3c0877f109200343cc81150f021dfc19985c5064e0c7c1dd80b301624e640ca8a510d8a2dfc34182b50f222eea1ddc3bb005a1e043bf8783186a0ccc2e9832d064e347c08b892508de1e221ddc7810efe0ccc2e985cd065a0c9c05c83bb022e24942378c11017a26f4648817288df00b42e985cd098211bc2348b7f0d610eee3cc85ed07751e663c0877f0f0630d40648331065a074454985f70fa104563c28783072e4ef2062cb010666174c1968115018a1e643cf8397005a174c2e6832d064e1e7425e82530fb51e763c0877f124a1dfc3c085d706620ccc0628799015a22e42e2831f0332294403b8079166a30141b98c210f3a03cc5f68c5b1706009c0db8a928fb71dfc3c08b63124a03143cc879f072e1f4c05c85d706620ccc05688b90be600b43c18c350eea171418f8c110d2231ec5b08097195e06640078a5101d205dc0588d868fa700b43c0877f0666174c2e6832d064e096c08b8c1d098e2d8c4928d1f017e30423cfc7810efe0ccc2e9832d0f3e1f6a3e8c02d1c7e36bc3c0877f065a0c9c1298dd704862d8a3cfc7810efe1e0c61a80c90666175c198832d015a07443cf47998ff603243c0877f0f0630d45e985f518ea03243c0877f17a6110c3c18c350a0603141b485f5071e1f4c3fb880d005a1e143ba832d064e18542f6879904b630745468b628f331e0c3c280c50c2a17b43c0877f10920de40648bd3088630d428183690bea0e3c3e887fd0f4600b419985d30b8a0cb418f80b9033229440ce879909ca31ec08a8c7d124a1bb408647fb8f021dfc5e983330bae174c198832d015a22e401487db822a24923eacce919c61ba4676479d8d0a2dfa3cccc67005a31ec3c0877f0ba6173463984bd091e30423c4cc1102ab1a4461340cd8d0a4a1a062c0cd0efe1e042eb8331066602b445c87850f061e242f68155018a18520aac331063e1dfc3c085d7066602b445c85c5086a083c3ed40c58f0a1dfc3c085d706620ccc05688b90f1203342f687830c2e17cc06280c9088e087461a87750ba6171431b93150cde06dc3fd8b830ffa09cc9d6880b265e304427f86f90d7e13c49c240cd818a175c3c0877f0b9a0fd49bf8bf0818b1e043bf83330b8a0c7c062819914a1031606285d706620ccc056802d0f021dfc42485d30b9a0cb4066800f02aa00cc29d800d0166045425e93c301d9055606680b90f021dfc06289bd007603242eb8331066602b445c8447043a1e142e685c50862301403c815519ba046408e811b185a2eec2b08cd908021c9432c8ce48a770fa40198064819b1e043bf80c5137a175c1988333015a22e42e985c5065a045c49280cd186232f403c8c05256e10c2205c507088e08740d185f5005202941c8879d0f9a1f52066c77f0f020ccc19685d3022e249401685d70b9a0e842638bd3182200a405e8c56818b1e043bf8849018a14ec006805d00b61e62062c7810efe03145e985d706620ccc05688b90b8a0c7c205815d019a065c528440b805a1e043bf83330ba617342e2832d064e)))) (q (q (ReplayFast.packedGroup 6 0x9743a786cb0dd243744dd90e8a75b26ec94e8f82a72b4c740df93618e9e4e528cac6cb0bfe1d3c9b04dad838e06c2130d40104c2452c2978ab10762132426883f7267646ca130d401232a187ca00940323661344232851d0a4a146c2308dad1b564e0c0ef81e703ca3dfca0391a507a612141d683f707f24eb43fa826104be0c52a03c33713761a248ea849320f94e0e0ec81d7052a07e49c1940584ba06faa01c61f28020ce4a0281e71efe1a2483e940308c2124424991a513764752a02d40103b2075c14a81f9263a06fc3a7825d0d9e500e26a90e4a803078c9e753ff83f206ec9fec1c103614fee55893f987624fde26493a0a7eb14bc966d2cd06ed4a76018929ca7e708340dd53f186ee4fbe1be8344a7db10ac1bb530f83ae0eb431981f9261d4fae1208232a7d3124c23053e784ba4f960df93e383f2075a9f0c25d03b607e40df53df86fa4f761fb8376a7b7124423053d9848608ca9e9c28b06694f461e983aca79f06c49e5c1d7279307049e0c1f903754efe0188011066e00324ddc3370cfe26ea9dec48f08c14ee63fa8828a7670df41bb53b1852a20829d6c61f046e1b3c14a874f0e5a196439986630c5d4ea61318bc2a7430fdc99d539d87a60d229ccd33b272f0fdc1d6538b806202c40ae8146a6f70f641d6536787a60d1298ec61f26ce198428d92cca5eb0fdc96dc52f0761341e11c81b4956314bc23248218d9e11943a7851b0e611f4e05a87d2902b0bac98e48138ef2204a404c19f25b51fe619b8ab08fef00e468347db8a021f6a3f9c19f26f51f363c192f48df71dec37d46f98ef61be20acc19f02b1055e0cf815682b7067c0ad475f8eee1d7a3b0c7770ec11d6e3bb875a8ebb1ddc3ae409f8346027a37bc77b0ded02960d180a48143068c050410d83420432084c1a10211042e0d0810a8e831de43a047b38f9a1eca3dbc7f70f6d1f8640487e08f9f20243e747e7902a1f9a3f2c8210fc916f63fc85bc8fe31fcc2de47ef8fe216f23f6c7ef0b791f263f685bc862b1f2418a47c78f8e0c5229ac7790b221c342b58534a5170cdc9454189833a06220c5c19d0315028e0d180a2831b06740c652918c464a422d1c77f0b451f463c087d08a77004429d40c58352031208bc33b022d0d3e19b834e8f27068c3c9446f8ada11ba9c3c337272d4dd619b93749bd30cf46f45327866e4c9a997c511265d4cfe0d3933ea5f70cdc97d52eb8f024baa976c28925d94b4651b92d0815f06ac05740a9835602a2056c1ab015905be0d3816e86c70cdc1b140ab835602aa0b6c1a702d905c60d3817087930cec1e44199834a06620cac1a5032919e63c286788cef1e1433b46758f0a19d21b0c33706c10d9e19b836688fb0cf423e447b867a11ea23cc33d08f10d7e19b835e86f30ce41bc437786720dda23fc33d08fd120619e8480878b0cec1e243cd86760f32088c1a90221044e0d48112878f0cec1e343cb86760f2a3a6c7810e991c263c187088ee71dfc3b947078f061c1a382c7830e091c0e3c18702832706940c94197834a065a3b8c77f0ee11dbe3bf876e8edb1dfc3b6476b8efe1daa3a5c7810e951d263c087488e8f1e043a3479d83521e72984c2dd26111f160e583150f8a1ee640487b8a70b1ccc397530f8cc60fdc32e47cb862a16f498787caa7071b3c232874f0a364d9a9bfc1e303ad1f063e08314a6f30c543e687caa6df135487353678c3e1cb4399863126c3198c32d437b867210ac1bd535783c606c25e2c237178a11929a8c52d0761337600e8cf099ab17342eb83ef19ba33541e988468f7720843dd534f803631da99ccc81002e33c2995c01f19a12e0e3c1877f0dbe09745c1531b84ba301298ac72725f3146c1d840df8ea2037a95bcced09ae33025c1c237172e1192358c7810efe1ac258ecb1d172e2e0a5cdc0c90f0a1e045cd529b8e6a38fa5c1c7810efe2e0a5cdcb9b0e1e2ff2705ce0d1c26382c70b8d170ea20322948c7810efe15643418726a50f13ac37141af848606ba6bfd2b104b535ae2eb85d3069a0e7a696c3330bae0cc40564d178cca38325e1c6e90d991a5639a869494df1e145378bc30bf617dc5e04bc38f0a1e0c5fd85f91785341e2aa83cc99371e043bf85530e4d1b1e363823699231a3c9d34c319862392a537c7850f0629ba62dc5590e4d30d670b8c351cad29c63c18a7095071c347294a7195022a0c2fa8a70963f1e143c08b1f0c522c8a62bc1e303b130d62688e38986338342688e2e950f1e0c3bf80c9185617dc5434b7b8b9a17142b080b50ab52da65b48b970f02031c5b4870f16f530b63c28781019230943878ba8984f146c23247e98d1a29fa29ac5350ebe1fa43fb882897a71cd438b47fb8f0a1dfc3fd4ba78f021dfc5e98b97174e1c345d24c218ea21c62530c5d70b9a298260ec62715b1305e1be81c10c39304629983b097a71e043bf8bd31745301614a823681a34ec419985cd064e03425e4c53108c92a063c287831792308c2fd8a8097a32f446088e1297a330145e84c0397da1b8a590cc03164218ec5fd4c1583c20762608ce0709aa34f2602c4d109ae35125ffc1f903b52fe670f93a107612fde1fb81f90cbd2eee3c287830f022eea5e8ce3509a6355a548ce0b0042352206ac7830efe032406a8a910bf22f420b9cbf71c2d0346068817297ef00846ad4bf18c76) (ReplayFast.packedGroup 6 0xab415781a527a551c683b8f7921be4e2c8c7829528df098c11b546d9f023e0ca35c61f061507960f2940128b551a68cf946780424372a32c6ef0391518ea0081e528c30f4ca2dd0dd28930064767543f847208ca22ed40108ba0982a1bc0171ffd117622e9448a85b4d9c8c64575a6ce437222ec4d503ca5004a1b41e58aea11740f2838d88020eb20f2d40103ca0e34649538388a619da649d0df0de3006476845758aea07941e783d9280211741c685ed281e0d9c1af801106fa50e47bc4575a8020794130838d872e50c41bb83f7071a0eb2244c61507a3113433b438d8bda1324a1641e5a8021174244826103ca4e0c1d694470c7e07e4a0286ce83cb500422e848904c250cc0ef81e50c560e342ba938307a20f5c1ec83cf08c2119424183a90c8219143bb81f903760704a2c85ff06fa13f437883610f9600446495383a366180601090e48913122422e9401075a0fdc1bb837d1e8e1994a2393c90c013d1e8728dab80323b5a244d38306d2117419f94012866077c0f2862b071a15d46d5943f0bde0e341ec83cf067e1184232848307520d9c9c3864100221ddc7bf8c931e8e12240e44dab871a18ac1e883d71b553dd63748f749b571184232848707521904322877703f206fc12e86cd0dda1ba46d587caa87f0da46da91d50dde3dd2a19c1d703b207e414a81bf04ba1b3c3a7863f0c76516c1d8538389924cec1fb83ad09920de41be933b07ee135422e9401270618ac32086c10bfa43929c1c4c906f20df426a81d703f206ec8728db9838251626dad1d51b6a36e40e4445da866500412f845d03ce50fc9c1945d8042006c7515383a8c23de4558946322894d861d781d703b218d428d81f9052a1ccc0df93610e551176a2e9433280251949c1845ca8cb4e0c8da5463866e1a249f49076a8c346d48db945f8c3e26eaa2ec25f280250fe1cb837707ee0eb41cb85ed079e0f64a1f83630856004479980171cbd50ce12f94012865516e28d872b0e6618c2a2cc6650c01515e1039455839a06eaa29c0171fb10c2e33f830aa8a3098c9ec544f8906118aa26c37d0685512e319862f03ca1d02a24c4c92731511e3328643075e076c317874f0a360a54399872aa88b09fc3e5544387260ddaa20c39706ed1cb631786430e661d3c395c72d0bc61caaa1fc3cf07b20d8c0088f80a87b08040eb543b87e60d7a1c6c525080a0ec20e4c665071a15d40ef81e507ae07222bac1ff0eb2190a1c6c66503b2075c318863305ce07f42ba82c303930f443e587f10de21af42fe85ff03920e32a1cc40106e118f61d6863d0c651ede3db8314a86f0f4c86e5435a61a2092a19c4c904c250c61cb8378a85f1434382542d879e503c1af542b866e17b42f454298a360ebaa13c1e3036950961e99423875a0fdca10c377283f0df49b3541d84c608ca9cac6cd272a506e12e9419838206f2a0bc6e90d31505637482450d31500e98e9402a8270064790541187a64a92a07c48308c150360df81bb031e502e141826ca8130f4ca03c52f075d4c76156931ca80719fc30f87310e5e1da43a28334a6df0914119531d855e0cd27bbc58b05c203b2402c80526be1d021c1c3ed06cd097e12f838287fb078c6d6438387fa0e0a6cdc23904690ff6a0083fd1b2b46d422ec02121cd0ff6a00833907fa079c7c0936f15623dd48a686e70dd21a248ec907f0cfe118424891a70bde465c873826308b90ff6a0081d903ae0a540fc81bf04ba4dbc36786cd0e9e1b9c37491d90cfe0ff42ee919708bb1184119848304721ae21fec67f13761cc48d383878a364a221c1d40123a5098626884d521bd097e13094010c3e1174558825f07fa077c0f28c3303f208340ed8f7704ba0b940de81c1272a1ba437786f1070e453c7f5914513760e0c96443878de21bbc0de81c103ca079c0ef931d08ca0e0e3bd85250a3a0e0c1e98d950c020dfc1c38d9b0f9536562fa83448707467c6ca8ffd0f96100c1c18370a72b1b242ff874f0cc618ac9b5d3970cb14c7619b93949eef0a5436786cd05d61ba42328525280530ce0df81bb04ba1b3c3a786610cb6101e226931c87fb11749c1425f84c2117455894010c3e30cc0ef81e526d607e410681db052a097c7f58d5d1ac23dd437486ef0de2453c33f89bb22860f4c1d683af080e0ff428d851d0e621f2c3a782e50d9d3dd6366825d037a070430185ff06fa18ac14dd39706ed097e10681e70672187c9ca825f231a3dd434493db20e5097e14a81e503ce077c19c846105361194292851d04be123c2498f770d1241d212fc4650a36118419c861f2806097412f81bd0382501c398867f23523e0c24886892101501e3a786570d920ddc3bd86ef06fa1804335862b0f960d146ca54038e161b3c36688210eee1d84378867f105636d49bc539593764e540588461280646642499072a807500c37484930d9a098c8285403a1d24eb600e9008a72b4efc9d686e90d9a09740de8f75038208bc2ff86290d2d4dae0df81bb04ba1b3c3a786610cb6105498ec22d265130ce0ec81d7052a07e49ca445da802134426a845d21bd303e1e984910691117626a84c92802187c19c837926760df41fb8415084e0ec41d6845d07a64c740ee862b0c5a17f430086e90d8207049b581bb0cae19446078c330a22160c34e8db70bb54c7630f81d903ae0a540fc81bf263a)) (q (ReplayFast.packedGroup 6 0x14bc9fd480789924cea377c50b0b5613b231ec51b08c515d624c939c8913079c022438788c2077e1be84c906f107262ba83870392077c343940109120eb41d784010a36467c9ce84830dde11fa244c4890aeb0e1c0e481df280215d40eb81e70c7a1cb61d6862b0c8918f620084090e5915d61c381c903be50041008575075a18f420081e70e5b3ffc7bc928b0ddf02d47c14575870e07240ef868728020f3c2ba80b501663e0c2008021076251f428d85ef0956512a2bac3d90392500476888072516006c7bc41c98dde0724a00838703b60a54a3083ad075e0fdc28d837726761cb41be84c90c721b3c2ba826328591bbe0fc81bf04ba0e1c61981c909135004a3041c9a8020e1c24481c9075a511c1fb94411e8d07261c3848903ae0cfc1b481df0d0e50041e7862b0c8a190c1fb84050eee51041bb933b06fa0e541c984c91e8e17f47ba86ef1b6a07242f78bcd0956066c9e9944a89130e1c0fc81bf04ba1224619c3ad07ee18fc99d84c90d9d122635f81df070e07e40dd81bf18660704100833f06d21a1ca00863707b212242f9866528b217fc1be85030dd20ddc1fb83b10c82146c3ab847f095636d2244c6871b4a17b41cb9431288251fc233848898670a0c0018d6118651226343847f03ca127c2558373291a36942f681cd09113696802928b1efd077ea0081df272a50040ef8db1070e50040ef83691b4a369c19f919503ae079c7be80111ac2472433294470c8a0fdc202837703920df437785fca32b0cfc1c3940103be0da46d28da703f206ec0df81c104ba465426494330d9a1b3c0f3863f0eae3df41d680111ac251948e45195a8620de48e4837d28b136c6a1291a2986709b418d81d0870f0e1ca0091951b6250041c391950d0e4c3c61991a6a61f0f4ca3c4f8189064e72619d401070e30cc8da9195003e401c9458f8103ce0f649b09463075d30ce1c39401232a50948d38c331b6302d48a690e728ee465a619cdb31b621afc61991d3261e120c25684ab20fe47643748699048a465a987c68708fe525c28d8393259930ce2f69431072e136c1bb8c33094a12aca49844d0c3218540e787049867525c224835e870f465430f94010d7e0e1c61980b5274252849e883f71f06100c98781bb037e198414194869f073e0c86f53a1a32a187ca008387186602d405989bb28fa00847c1530f83f208347fd81db054a3faa7c1d14528ee463a619c387232a1a1ca008f8318664e8428d930f08fd4e86343833d0c3e17a41d783b107a60fdc8cf801f1ffa08340dd86050cb930ce619930f89064e74a344c338d0e187c23f847d0a3613241d78c3307a608348cf801f1ff93e0e1c391950d0e187ca00942b13764c3c7c188071da13e0e106928b1f0652047bf4ed19da2397c945801f1ced201e00d9436870f465419e861f2802201c9d0830b2842522c1c3848329364e74a4e43878d0e11fc1c39498a743201c8ca9401274202d4a1294a1a2864374a3b918ca7434654343833d0c3e17a440385f12802528435593a10e5e079414a84c903b607e461954a18d0e187c23f847d0a3613241d78c3307a60834a4fd0dd192b00747fe4807a32a1a1c19e861f0bd24c3ca0089bb100e3254a10c0b5016651f400c8eb928ee3b32403c4a5093e0d5c1ae835127420ddc4039420992b525430f868708fe146c1d783b1079e0fdc9618377292e0d54403c8071929527630f86872856006486e549b8906187c343942b273a3b3a036c06d000201a2a4ccd971b32525e343847f08fa136c9e95495882a510aa49d3d30bb613840f254918e621c9c16a874ca91f06dc9f253a18a36119c9d083b0a91b0a1c382548b882a51b61cc8376a843105430f868728da4d043c08726a32b077ca0091cb232a468c9e883f7284246c476a838126cd52261bf9366a32b187c0ef89bb239a4c3c7be8011232a47246b09395a72a46c2a43c76904d94e5600d8ed49ac317b41cb8d6106ed4656374919503f208340eb9003272a1324a43801f2361521e99d837907ee0df41d6862b0bf952160109104a907006c77354818dd246560dd81bf038209748ca547f88fe0d7c28d928ca8fb414487490c521b651ee152928ea61f187c0f383d9261d51e61d7851b08fe120c1a4547784c64a12a3ac68707320e6c9e981e508fe138425385daa8e317bc2558366a8db0ddc213836106ee129424f84150bb5518e28d84c903c9512e126847ea807112c1cf85110a1611e29e9c53f0a96176a403c32f064a069c0d588069ac30fdc59c83629abb00441b145e78e5e1d3418b87728a3b1afc276445d8956097e23e824d80060d9a0f2c6870901077e0f2845d156250040ef93d107ee10041269421228909360f281df08ba518c1d784610906146c9e8840908020fdc9ed9401286607740f394211b3e41dc7ff85e71ef1077e0f2845d28c62ac4a00870b04be17cc9e8936103be0ebc292851d08c21214247824d229a35746b0914f0c3e0c2c19c914507f21fb43f8935f121219bca25424da8c607941d7851b04be11749b081e703ba4f441fb93db2802508c2308483091e51c400f824d1b6641fc8038f810bcf00d49e9815d001e029c031424d8c3e515c961947527a651b47c18c950bc2179ca018701049a1ae2a3ad45719f642047de9403041a51ce0e781baa7a700c4058815d001e4e2c0a080e501d6) (q (ReplayFast.packedGroup 6 0x18b40f78ada97cf175c2e683cf07e60fbc00f838d17634a2c6724b5b81aa385c1c28c8094d72f345354b198bea032406a837d0be62d6c58c8e57172a1ba436084831ca62f342308e3896b7248c28d85f501921e043bf872b052a2ec433f8b5b0dd21b0c5dcc2371bbd2ec63c089230a361dfc39582950bea03243c18b5b0dd21b0c5d88e110d6a08e41188dcc97632d6c1c281c918dd2d6e9638e1295e71a2425f4a638f021dfc2e685c5064e1574972872a924717d45dc85fb0bea0df42f98923079e18b45318af3153b0f4c0eb83b117ee28dc6f949af9c4e0f4c6fe4923875e035471385f506fa175c2e6892307de2e5424189af1c462f342318e1a935f120c3c1877f0d161ba43478e250d061b7426489af08be386a4d7c785065a0c9c23384ad04aa2d6a491c5fb0bea17cc09ac78526e229da06ac37d0f0a1e0c3c085d70b9a171438580d5019230a43868735026a26bc49183ef17ca156c54e83af27ae388a54ec7850bae17341f785c517ca156c06487830efe120c2358a850dba2f8436083491bf1248e5ca8bb1153a120c19f8bcd1246132422f83af1c35248e06487850f061dfc60986c11246118c5f34bb18e1617342e2855b179a2a725cac5d70b9a4c7c1af801107e52a761d78e22935f1e143c185d70b9a17146118be916f615841f993bf07dd04d661480d501921c3c38587850f0604d41ee8bb0826b30a406a80c90e1a1c2c2e685c5064e0c7c09a81190ac20adc61647538ea2392209ac5f306fa03541e78c290c5a17ec531873501921e0c3c081350b321d4c53a8a9d07a626bc5ca8e22953b032453d8dea935f30a431683d3036a368a09ac5f306fa03541e78c290c5a17ec5318a71153a140c22087390eea1fb409a92d9135d2a7661e83d3187d29c654e8d7694c71e141b18a6726e229624d7c5cd0e1617141be80d5019230a438687390e7617ec531855b0e6a17cc3c18781135e0f4ca598e230d021acc5428378935f17342e2855b01921e143c187810efe37ac6fb83d90d021acc0ac8a850dba26bc3608a7494c717cc53841358bf630a406a80c90e1a0df42f98a63026a29c69b88a7094c717ec61480d501921c3c1be85f326e2298aa78d2d902b1513e1598bb2985303545dcc37d29e22eea5cac2390cfa1ad206ac0d5289e17d433286290e6a189c5dc870f0e1a53d43858327063e0acc38587830bae17342e28b9518520fbc5e6855a97731c2c2eb85cd0b8a0c9c18f8ad907de53d45e682b30ab62ee2a7ad4c31c911b263a886c8a9e71e143bf83ad075e0fdc5cb8bff0cbd53c62f99370a987530c5fbc7850efe075c5fb83b081ab0354579cdeb071231ba06ac5f506fa17cca278af326e20352a27c5f326e253aa579c70b0f0617342e2870d0c521cd47118bcd1c36156c5798a67289e4c7aa77c2a703b553b63c0877f262953ae1be87830f022eec2fc85f5151d53a612481b2a98307849a14c7598ea00646a454b9a98237dc9bbd4b91bde124c6824c2ba98e356a543c5d70ba60e8a542c5cd0b8a119c2ad4a6ba6ee38e221cca6b08722e5c5434a5d8f0a1e0452e85f715f529ae3c287830f022a145cb870d17662edc2fb8a6a950b1e046168c290bee2a143878a6498531e0c3c08c290e1e2eaa5dcc7830efe30ac5cb8bb8a9cf174c2e284eca523109400f8ce08d630c9c18f86b125220ac2a72c6e90d91326e3438c9aa9bf107ca6f54e38f0a1dfc20e8658a9c309b40de54df99ca00746a654dd879e0d12a6dc693036953662e985cd08ce12f2a6bc48f08bd5356066826ca9a7076c51b83b0a9a32e5c0ed4a7d8f0a1e0453e4b298f0230b431d8b291611533e9af87eca99b24243d754cb806a04fc029808a965318ec59454c98dd23922a63c0191901531608a9370965752bc6e74b2196561e143c1877f16412cb631c8b2ca9872e5c0ec4b298e1e2ca2a60d4b91c66124468f54b9891e12646894b07a9722c1aa5fcddf054a361aa5cc7850efe52e458754bd8db24af2a5dce350ea238e2a5cc639161552de72287511c8152d601a8194917322e46784a998f0a1dfc54c53cf83c24f3a599c51b052a1caa595ca370f0a1e0c3bf8b2b0c722ccaa59ce1f1c060dfc6f54b199c2e37f41bf8e44954318e458c4a9996262a645504b1586620cb4193831f1b5e4bfc1bf8d9e962728dc3c2877f15b618ec56f47fb8f0a1dfc3fd8a37162618e458a54b183c206c2a57c2a7046d52b63478e48a957195c3b9431383461fc43f7878b0f42028c189810ca95315e42b054a7839e06f2a52c2230ced528e516811b13495286107821f0379527673180191ead526e3328632a9331a1c2ab80b508fd524e3a78640a90f024c0469481844202baa3fc1f903a64d82a3ec5a909d951e62d6842ea8d30df41bc4d479a92351c19a5465831e08240495463a1ee006477454618e824d7c3e1543789aa1182a19c40904021cb639681d6a85b09740de5421802e007475853fb97da06f29d0c1e703b14d865f681bea1f33bac00c90f8a68f155c05a81e48f570cf43d55305867a4d1a974c19501254b4e1bb850b09d932966538ca5066946566bd8d79066944ae30f820b25d13e0e37486029eff19fc357872e8d2f1ba434b4f7583ce075a114c2290ced3b4696985369b6b1cfc2b587ca9b6300848954da7889a0dda6d2d3050ec135861c493669867) (ReplayFast.packedGroup 6 0x310c61a884316c9310e6a68425198130f62eb833100de02b261aca1313fe03dc4694b8d95461774a7194de957b393c3c0877f1156285450d870d14392a8e2ee8c9b0bc20c9c18f87f7056e17742f087f72586326c55e85ef18462f9c5514abd957a17742f087f71717326c3c84b0780aa02ba55ec5c5063e17742f087f7032a4b0c64d85df0f0a1e0c3bf85d70ba617341988b8d160e083c01b808d079a0f241fa8055001a11cc36e933b07422af42ee92c3108617ac55181e310fe30d46e04abd957a2e2a61ac77f0ea20324016862911362b025c6c5dd258649f25c2c0211c192c1e5cf8b06957b2e1431c8b8c95470c9c19881ef063e0adc3c287830f021dfc196879104a62ad45608abb157a2afc55186392959308e01983e907912fde0f7806296234dfc6cf49bd86620c9c0f989bd163e079c1008caa95870cc419381f308122c44443807b152d1fee72580cd1c5d1bce39f87ca868717cc2eb85d305362b0c1a187fb00222fdc6118c350efe1e1432c861f0cbe07e461e801f0de633c261ec77f0f0a083432f4c238ff62b0c14d85f307ee2ce400885d70ba6308a5fbcac30ff600442f985d70ba62fdc61ac3cf18470e8c1b14bf786860a6c3c2877f17ee196430f94f31c2d2fde9cb829a8ff70d0c14d80d50bae17341f987fb07ee0eb45e0c7850efe0f645e08cb50c3e30f432d47fb8f0a1dfc32c861f0ff62a345e0cbe729851fee2f985d70ba60e8c3fd46f3a9a20eba1a1c343053603542eb85cd0b8a10bc5e083f30de630d41ec8ca28de717cc3c285d70ba61bcc1d18c228de70cc419381f30f061e043ba8cab1606310c1d681e715b20fe41ff8ad70de62b525e0c5d70b8a10bc1a18ac3053603542f987850ba600441d18363079e2f04611934e8de71cd439e86e90de64ee43ad4bc18f0a1e0468b8e0d17962fdc5e04c358f0a1e0468b8e0d17d62f545fbc735146e511c9a643438be6175c2e983a306862b0c14d8bf7079e0f641b18011195d2fde5fb8e10984719942008bc097ef1e143bf83ad07ee100472494f30cb2187c7294ac3853603542eb85cd07de174c2f9839f0ff62b0c5dec7810efe2a7428d81d9052a2e5c39589ae95871e143c08bf68ff70cc41938bbd03de2b0a1a1c0d50be61e143c085d70ba617341a187fb179a0fbc1cf8bbd17ef18ac3168bca977b1e143c08bbd0c522efa535cc8d0032313a3fdc78301aa0a6c1a187fb0efe174c2e2927701aa0a6c1a187fb0f061e0453586b2973713442304a6b8ff6120c2f987850f02175c2e985c514d610bc5fb866517362ff45e0862d073e0d2c5ea4bf79c5e30c42304b9b83c62c862008d9e94d71e143bf85cd0b8a0c9c18f8a6b07ee197c96181f90c3e156c15981db16422e5ca798b5b8c5630b2590ce39186a1182535ca6b0c3e53b2535c5c50ba613a43c28781064e0c7c15983ad0c5618b41d88c1b17662e5c61a47fb8f0a1e043bf85d30b8a0c9c18f85e30cfa19fc34084e905661fec32c865b07ee07e41d683b103b618ac3168b97186a306a3fdc5cd0b8a156c2f985d7085e382c3fd8665080250e45cd8c348ff717142e984e914d50d0e06a87850efe175c2e985cd0b8a0c9c18f83430bc619f433f868109d2156c15981d703f2196c21787fb14d730c45d38e4e86870a6c06a87830f021acc1a1833d179a17a43c0877f0bae17140eb81d903f20a54535842f0c4a1fec3958df308da4c3a535c7850efe187ca61865f135e4e5a1a1c7830f021acc241829b01aa1e143bf83432986075c0ec8bf703f20a5428d865f0e560fdc70b83ad06e226bc5358c3486871e0c3c086b309060a6c06a85d70b8a10bc3fd8e2f03b20a545908df307a60d0a590c7830f021acc241877f066e17a43128c2308c51fee2f985d70ba6075c0fc83a30ff50e169c98dea8537380c0108d4081ab1e143bf85d70b8a035414d83850c3e19649d18430870b035409a85d70b8a10bc1c2829b16b62c840fc87850f061e043328c2f18ef511c31681d6870b0354706838518ed2d6e701838518dd0a6e5ad80d586fa035469e8d5d0536389a6aece27079e26bc6ae8a8c9a7b0df46e187850efe187c32d837909924b0c1fb81f91a7a2cce5998c291c35370e6e18e1306fa0ddc1fb8c3d06fa0ddc1fb81bb27a253146f94dc3826a0df46e152c783c62be2709c37d026a370c7104d3d8d0e35dc09a837d1a7a370c0e48e209b8719949ee9323279217fa69ec6871aee033469e86651c9535de19c92dc9a7b0ce434380cd026a0df42ff85e90382187c72593dd18d74f049914c3d83f22cce3c0877f03b62ccc1d846cd84c61b32614c7810efe076c59984649847146c3954923865a0c7ca6a8a6290ff0cc41968327063e078c6e14135826a17d406489230b22140c2fd80d506fa17cc3c287750bae1714198832d064e0ddc0e881ef29d606ec52c856b05964f1c5f3887f0076068c22282170fda16f43fa935f0f1e20a43a080a10dd201bc3ad863708652f9e0f181e7192d2c662e68327005e00d40b8413596b61dfc58c86830f061b742e985c509d61e0c3bf8b1916b61a0c36f87811246146c3958327026a5264972413596321dfc3c18b5b0d061b7423481351a7a006463541358bae17145ad877f0f02248c28d8b190d061c9c30f842f0bf617d42f9838518de1e143c08331064e2f9c09a83a917fa))))) (q (q (q (ReplayFast.packedGroup 6 0x17ac54d873503c636ea54dc197005a1d442e68a610bd6174c19985ed097a27143c28781153639446fc848f181a18ac1a44a9b832e177c3bf87830dba13245c18a610bd6377c2ef81970efe1e0c36e84c9170617b49de8dc8952b00b43c28781165a2c8a530c7b1138b065c54a8a7d138a065c1998a950192199401687351536177c3bf878314c21b7426485eb1706377a54dce290bd638ca54ac333032e2a6c38585dd0b9a17145798e290cca18cc1e78a950abe00e46d483c907ee4ffc3224af38666065c54d870b0bba174c2e685c506620cb4193831f0bda17ac25e8def1c6636a439a8635079e0f8454a8ca5268606d42af8d1304722af6007815d016203aa54dca611536065c551870d0c692a8e2ef877f0f064aac36e4a9b832e177c3bf878314c21b7426485dd079e309c54ac70b0f020cc4193831f079600e401982b703e62a4c5cb8b7e94c3065c38583330bba1e041988327063e29841e78a7d0ea252ec54a83cb007200cc15b8d8b03e614c45494a958e16298453e94bb0ea21e042e985cd0b8a0cc4193855f152a394439a8a9b0bda37e425e848f03de2b9254dce410cca18c254ac5e10f061e042e985cd0bde37e46e083e1036a32c411c8af30d6d29f60648627005929863c287830a6a1d440168735138a17b42f58df71b7606c460b8344938b032433287830f0225fc2f78df11b5e06d41a4823909061ada4bfc0c9005a199494d4535a936390431a85eb0e6a39420cbc5df0bba1e043bf85350e4e25fc31b85c506620c9c18f8039006e00cc6c78197056e33c41078cb503e608040f389c5152a048454d497f8bbe1dfc3c085dd0a6a1c9c1e583cf10fe25fc2f68a6092ff1dfc3c085df0bba14d4393833307960f3c43f897f0bd62986a4d8e4492ff37f471c92a51ca514d619985df0bba1e043bf85cd0b8a0c9c18f853510874a842af45359086146c19985351c72395c23284d51ab5210e28d83330bbe1e0c3bf86dd0992210c2328e389087177435847d3806e024a29ac5df0bba1e043bf8c5a8783135423243338bba177c2eb85cd108605d41e080390aaa02d45b28141066611fc1ab83f500ba4c121e0c3c10a6a1f4c5f885dd193614d43e9831f064e0adc3bf8331005a18a4455c1ef15811f6610081da8fa717745c54535908605d455185dd19360c9c18f8b8d056e14d41d987d90fa622ac1558d29004235ca455c175171a177464d81730fa7177464d831f064e0adc06483c10c6e2a8c19880cd083e083c3e9820114fa4ce23ecc7850f020cc41938bb3172618b40f78aba8a6b177464d831f064e05d45c682b701920bd43c287810b9a1f6429a80b30f2205bc5d98ba9131a1c3408e8d8e8fb3177464d831f064e05d45c682b701920f0431b8aa30f0a0cc4066841f041e1f4c1008a7d16161f6459345358bbe12042ee8c9b063e0c9c15b845b074e174c2e284f10d7e1e4406487850f022ecc29a8ba890872a8c2ef85dd0ba617342e28331065a0c7c455884312fe2e140cc81950112155405a8b65260a11fc1ad8a61001e2af25c2caa30bba326c3c2878114962e142aa83331482107c3868172970b1e143c08a4b064e0c7c15b8d8f0e1e285a4bfc8ab078218dc2ee8c9b0f020cc41938b85187a363c4bf85eb1b0e07bc6b1873503c6275a61ecb85171b177464d8327063e00e42aa80b5056605225c2caa30bc2177c2ee85d30b9a1714198832d063e06640ca80890aaa02d45b2930508fe0d6c5308689157b131c2f581d10375210e55185e10bbe1dfc2eb85d30b9a171418f80c9005a189c3148ad907662af40cc8195083e02d4982847f06b62984344805f098e0e842f5884315912af6064802d0c521dfc198832712a307bc4ec48ab8bba326c3bf85c5064e0c7c08c8195056e22ac3c88a1c9157177464d831f064e046415b85c5032a0f043c28781115625445258a170e1e05ca4a8c63b164a05ca455c5dd19360c7c1938119056e17140ca83c10c6e2a8c19880cd083e083c3e9820113ba0aac99c43338bba0ccc5b247d399e233b43a880c9005a199439a8ce30bd633a21e0c95115462af41e085dd0fa62d9464d8331064e07bc4558b85171922ae21288aa971b17842e6832700d64a540b74b858b9a0cc4193800f1a5a05bc55bc1ef00d925462ee87d316ca326c193831f156e0adc3c88331064e175c03780ab0b9a05c400e8331064e07cc64681e712a12ade2ee87d316ca2a8c64d85d30b8a0cc4193831f056e07cc5c288ab084a10746628cd919e2321427882ab256e079c55b48ab915649f25c2c7830efe177c36f825d0bba326c3e98b650f2203345518c43187a2e1255ec5dd0fa62d945518c9b0bbe1e0c3bf85d30b8a0c9c18f83cb000e00dc24082b7157a107427886df0f22097468b8ca2957b171418f81951a9a360c672817715792d9601c855507951f4e5518b65066601bc20f8425170a310a199c5d70b9a177c55183b3016a11fc1ab83f5076e178419985c5063e06643e9814100ba4cda5b2c5dd1936177c3c1877f16ca1b7c12e8791171a345e00e82371a612e365518c4316ca2e345c28ca38f061dfc2ef86df04ba2a8c61ec425046e33425b2c5dd19360c7c1938b8d056e17140ca8aa3076e0ecc2ef85d70ba61734198832d09e2120423c800301660d5c1368791022605bc26383f50bd6500c0f78063187a) (ReplayFast.packedGroup 6 0x1ec2570d3670bbe17743c0877f1bee1cd46fe933b29b21c9a56ec78506620c9c56e8bdb0c5a07bc5704add8f0a1e0c3ba85710f620f4c5f4884304fa13fc622938095b74c343f747b19bee210c34987598c5a06d21efc7850f0200b431c8beb07a64df20e1c1ad07ee0a6c0cb87850f061e041968327187e368c3d8802d0c7216646178a8b06ee0df45628deb0386387c2f58e23070a3034348825316bd0e160cb838483871e143c085d7032e17341f78beb07b60f7c3c18c2f04fa17cc0e185f127261a2c3c087830f0a30bc0168775181a1adc27f82390fea16f440686f70eb206d40f49378958b065c2f68e1f038e31ba3d8c1971b460fdc14d81ad0f0a1e0c3d885ed0bde387c711866506ee0d4463787e9838e1fa454447b1835a065c2eb85cd07de1ec454dc63918391ec60cb8da31bd61e143c187b1150f388c2f8861d06fa0d143168a73836a1a4c1a347b1832e37ac2eb85cd07de0fdc3c287830bd6387c3d8862d0bf729dc5f485fb06891ec60cb8deb1b460a6c3c18781036a08e435b848327660d1a14dc197035a177c2ee87810efe0a6c39482950f6228dc53781e303a929be5908da28f630c9c19881ef032e175c2e2842f035a1e143c085cd14de2b745fe86650c562f5c1f785ed0f6129be193833103de065c2eb85c5085e06b42e68a730c5a211c1f7834d0bda29bc3d84a738efe1e042ee85df05361c9c28d8327066207bc0cb85d70b8a10bc0d687850b9a2b6c3328627108e0fbc2f68bf88537065c14d81ad14e628dc2008b1094e70c9c19881ef032e175c2e2842f035a17345398b1325a221fc3168735108e0fbc1ad834d06ae29bc3fc4a738e5a06b2530c77f0f02177c2ee87270a3618e41d548438f0a1e0c5f4868d17b5180e3c287830f022fac53c85f717dd06b66d981e30c0606b47258db314c2393c71d81971c4217342e28b770872146c2ad8b7b019a38349648843075e2ec45814a618efe177c2ee87810e52271614a8c56835b180c71d87850f060cc419388430bde392437489c5035a18b4313869783de2be20d6c8430c0638ec6d985ef1c921ba43c18781151e1a5c0d6889b15fd27163018e3b108617bc72486e90f061e044e2834d14c2393c39a94eb179d29860cb8e210bbe17743c0877f28521c9a4e2c6031c76210c2f78e490dd20cce3c287830f020cc41938bef06662fa2421c1971c4237cc1e985d70b9a0fbc3018e3b0f0a1e0c3c08db30be24e741a2848329d61adc11c81b5036618a42fd8be88c0717b46f987850f0618741be819726ce3882199c62903de2b520cbc89b032e177442194e314c2392c54d83330bda17bca648e3a8667177442194e3032e37cc54d89c514c2392c3018a7306661dfc2e985c509da2bbc3618a869537210c530860314e60ccc3c185d30b8a13b457545f98bf206c2530c84314e6065c2ee94e30f0a1e0c3c08a6115fe2be43138ad5153617bc1ab8db31c92536c5714a9b832e177442194e3138a180c3c185df0efe1b7c12e8df3150f11844e281970f061e04241848f15363922530c9c50bba210ca7181970c062a1c71d85ed0bd62982543c9c50bba210ca7181970c0629cc54385ef1c9211843c0832d064e1a34348825315592a1e4e285dd1086538c0cb85df0f061dfc36f825d0c061e045308a8709062a6e35b82390466376a543c5dd1086538c0cb8a731b662a1c2fd81b0950f177442194e3032e0d1c6f94a73832e1774a71927a94c337cc9de8e488c07065c2ee884329c649ec2ee884329c6065c26485df0efe1e0c36e8e4b26761e0430186c114fa2b641d9872715ee07645cb8e4e8c07177442194e306620c7c26481972676107c107837906fa06ec0e0860b0c0638ea421c8430bba1e143bf81971c1a196c0fc8b10908727140cb85df0bba1e143c1877f14c2196c42186dd0d6213246ed8b831c9d210e0cb85dd0f0a1dfc530865b0666210c4e285d30b8a13a4618927b15d2189c5678a730bda17ac6f992a51c9129ce3c18aeb0f0a2ba471d8d6b0bea2b12530c9c50666177c53493e314c213445794a6190864f8c31487850b8a174c19985df0bba29a4274862d17c203240f187810efe298432c842507661c9c609801f0e1a33c2530c1971b65210e0cb83330bba1e143bf884314e6298432d4a738f020c9c18f8a730d62376c1598e4f054e2afa539c7810ba617142748c3115d929869f188439086065c2ee87850efe1ec42f685eb14c22a1a534c7830efe174c2e2927694c317740fc85cd0ba60ccc25e89c5032e177c3c287810efe0cc41968327063e078c6d98dbb25fe19642478c0d0c562f7c1d98727180e534443f4843866617842ef85dd0f0a1e043bf85cd0b8a0c9c18f8a691536196c5f3803314c20fa400883cb00d60034097884294c317cc2eb85d3073e29840f18b1494c300b43c187810efe2f3c2fb8a73036e1b7c5308b6a9537065c93d4a69832e17743c2877f14d22a1e32d927a94d317cc2ef8a69036e2a1c5dd4a698f021e0c3c28c2f005a1dfc36f8b7d14c31b0c57949c5866617740cb8e2f29c6381c3bf8785252219620cbc333032e29a44e241978bba271454d8a610cca18bc1e7819717ce00cc1e5851b1545065e5308665032e03243a88af313892a6e0cb8a610cca03243a889c515362bce0f18dc095371994064870d154529860cb89c514c2)) (q (ReplayFast.packedGroup 6 0x17743c2936b005506b6198832d064e0c7c1ec83d3193d00ae0d6802b0c164dc21c5c4bf14110e162eb85c506620c7c219820f153106b60cb81ad1b46078c9fe802a835b065c2eb85cd035a17b42f583ef07160c9c19881ef0f061e047248db31be60f4c0f18ad7070a2b521c5c1ad064e0cc40f785d7032e17342f683ef0bd600ac0e0838f07a60f7c1bb838b26ae36ea1c5c3d3064e0cc40f785d7032e17342f683ef06aa175c0cb85c5086617342f683ef15b20c9c19881ef0056177c3c187810efe2f9c017838b0c7607a431492cf011202140db8a2d00da019c36f8b7301a21b0c48d80f11aad0f7e56c87850f02175c2e2842f108e1ff41fd8a6e871f06b4193833103de175c0cb85cd0bda0fbc196831f25fe078c1aa832d064e0cc418f92ff03c6065c5de438b8bae065c2e685ed07de17ac2f087850f020cb419381c317d635fc42143858d1a0d221aacad90f0a0a6e569827d8c720eb20f4c7830f022fbc3148ad483871e143c1878117d62fa43478b46835b4dc4015413d8a5e118a015c1970f0a1e0c0d681c306aa00b409e86650c7600ac30e872d1c3d00ae09e81ad06aa00b431d81c30e5a0df409e802b0c5606b41aa866503860a6c0cb85df0f061e046d18e1f0bda17ac6f58e23070a0d1c0da9343091e1a446878e1b18020dcc6f4402b835a04f433281970f0a1e0c0158e1f0bda18749f78dea805706b41aa802d027a18ec332866903860a6c0cb85df0f061e043bf87750bae1714015838b17ae2c6c53c8bef08660dcc044827d0dba2f8c51686c109f216540ce82f51b821be4401880f103e4de43af81e90a690e2e0cb85d70b9a0d341f7402b86aa00b40d6813d0c76070c0cb87850f061e042eb85c50c3a00ac6008a8f16622f3c2198085271222da015c7850f0618741aa81ad027a19940cb87810bae17340158bbf07de0d6c1ab85ef0ff22f1c9e18691168500ae0d6813d0cca31041aa802d0c76199c0e1829b06d2065c3ba850300561af45308e4507561d5428f87f080571e042eb85cd0b8a0e2c1c7833f07de2f5c58d8a790866021401588ac827b0d540e1829b06d2065c2ef87850f061e043bf85d70b9a30bc5fe8a8b04fa04f435f86dd06e618745e58bbb0a06387c37c880b0d7a17ec5f583ef0bde0f7a2fdc44107a60e2a09ec5d7032e17143c0878506aa070c5fe84330f0630bc016829b035a173409e85ef0bd60fbc5f58a750d82306c541927307a62eec6f8413d832e1e143c08331064e0f7c5f585fb027a00ec1ec81f71b4607ac57d45fb8f021e0c3c28c2f005a065c2f88a750c3a1b041b98c1a827b1e043c28a8b0f0630bc01685ed027a0d441b98c0d18361ec43608dc1038e31f209ec5ed005a177c2ee87810efe2eec1bc8ca9296e4a2c09e872687bf065c3c287810bae17341f7834d06ae17b45dd87b118190d560e1829b035a065c2ef87850f06175c2e683df07de29642fd85f10c3a0d540648a7314ee2fa45ea837317c21b0472887350fd2395a53bc19714ea1d4453b89ae94e71e143c1877f0ba6173436e80cd06e612f45fd8bd517e60f4c3468df686ab0df42eb81970b9a0fbc2ef87830efe0cc4193862706aa1b741b981ef108d0d5631486270bae065c2e683ef15b22a1c1aa8e531bfa29cc6e243558bbe17743c0877f06a917ee2fd81c314b2189c1d645fb8bf629640e18a768bf703242f58a590bae065c2e683df07de070c14d81ad0f0a1e0c54094b70bf62a1e0cb87510e1a29d41d54a81819217ac2eb81970b9a0fbc3c285c5019a156c5408df11c8a0f4c3868be4950317340cb85c5019a156c2ef877f0f061b7406485d707de1e14540870d0bf737f44d785fa95031e145fa83731501296652c8a838bd606b40cb8e1f038631aa52cc1971b460f7c6f587850f062a1a1efc29b032e1e143c185ed0bde0f7c52c8da31c3e388c39a8e27150638943748ac515112a0e3bf87810bba177c393851b032e1e0c36e80cd0992119470d4a5987be03242f781c3053606b452c8a8314ee394a541c7510e1a39440668aa31c6529660d681c30bda17bc52c873514ee371443f8dad190129de3bf87810bbe177498a4a599c7e1cd472287e98efe1e042ee85df0e520a54393851b29a50f7e2f785ed0386065c0d685df0bba1e043bf86650c4e387c71f87351c8a0d56393851b0755070e14d81ad07ee0f7c1aa81c315360d341bb41c386aa0f7c2f785ed03860fdc14d87e926760ddc1a6835114b22a0c09e928b14ee38fc65483d910852a0e2ef85dd0f0a1e043bf8331064e1c9c54183a90c5a07bc5784a8381921e144218a8317c929de3c2889b251629fc5f383d915a529663c28a770c5a226c52c47e986aa0f7c2f785ed035a070c20483f705361e143c18cc919c633a41bb83510fd2314a1aac3df0bde17b40d681c3146e0fdc14d87850f020cc418f802d152a18e4545933b06ee0d341aa835117d630341ec83a9184a1ec409e931714fe00bc1074a7f992e071c627413d832e177c2ee87810efe17342e2847316f6157409e87288f631e043c18785185e38fc34893c316bd0f7e1ef85d707ee0a6c2e983a506ed0fee0f18ad287bf175c0cb85cd07de070c14d81ad0f0a1e0c2f985eb0c3a0df41ef8a9b07f610141fb8331065a0c9c18f87b126ce4bfa3d8c5d7032e17341f7878515c22b7453b8a7f07a6) (q (ReplayFast.packedGroup 6 0xfcc01d80c9005a18a43bf80c713b2251402c82cd0aee21f4067c1590f261e2c3d740c78a0e09fc0d085d70b9a147c1f9803b019200b43ba80f101e6031c0258059019e087422387930f2e1e2c98681870d9e1bda0c3c73f0e7a1f1c0c387f0819f141c13f85d70b9a147c1f9803b005a05cc3bf88b310ca52f4166857702b24af43d686bf019a4c3437b88b70d1a1182025c5d70b9a147c1f783f3002200ec064802d0c520d0c0b983390efe174c4ae8aef059a15dc0ac87af15fa1e2c40d87930e82224c345868d0d1e012c5738aaf001a11a406784c0923f175c2e6851f07de0cfc1f9803b019200b4314817300561e0c3c0877f009e018402b89d911e2224c07880f30816031c5778ac9297a0dcc1a586b315be023457380790d1a33a2065c5d70b9a147c1f783f3002200ec064802d0c5205cc19c877f0eea0c9c08c891f02de013c984805713b223c4449800d033a05dc0bc827f043a1e4c065879b155e0b1c18a491f8bae173428f83ef01920d0c0b9802b123e2f3452b8a590dd219947298e490d0e35da52cca5702e61ec42eb85cd0a3e0fbc08a83430392391252bc173019a116c2eb85cd0a3e0fbc08a80c9068600ac72b8e410d0e19946bb87fa923f046401683430b9a17142ae8a59123e1a3452b87b10bae173428f83ef02e61dfc9fa852f0696302252cc7b114fa05cc2e985c50d7e13b49cc491f8b9a04642e2855d005a0d0c3d8877f123e14bc52bce35116e1a0c71c491f936e247c504c27f0a0e204a45bc1730bae173428f83ef022a03241a1802b1c7238a46bb88ad8cca38ba28fca7d15b10fee3c2878107f62b4457a862715e10fee0ee87850f0249d41fd4343868605cc08a937d06861ec401587850f06507c30a43ab8a3e0eaa21cc02b0f061e045da44318056120c9ba9387195e124c644440387a637ba1a1c331065a074463a83430a361c2c1ee843886871ec438581730b9a17141a185610ab610c41d883f706ee100c0d693490f55100e1a1870b02e61ec42e685c50ab610c41d883f726762a142388377079e0ce40158367269217a45f394c30c490d0e3d883af08060d0c3d848498762147e1fb92ab26750d0e1a18a9d052a2d6a201c43108060a541a14403866210c41e78403064e07cc3c08c2d0a3e4d4a201c43108061c2c3c0801107ba30b43d587910c4e2eb2218c3af0f61100e01583cf18ea1ec41ec840309062e541b3934926e2299c53f8be714ad100e2018343054e374a201c7b102e64fe422f434383b218b438b41738bae1714201842f086205cc30f93a282e705cc42487830f0a00ac1a18617038206c46e2417382e6212401583430bae1714201843107ee1ec42e68331064e4bdc0f78337251622b401a800d002603b4193870b063e0acc97c8146915b175c2e683f30e161ec43c085c5064e0c7c15b856126a62c045b08a9282e7175c2e28403086210bc9d1861f02e6175c2e28403085e10c49d1861f07ba2dec2f18327066207bc00188490f021dfc45693050f222ae45bf8ac0915b174c2e284eb14d222da424c343080600ac42488ad25ed22de5e88ba6915b175c2e2842f08624e8c10681bf0bc6000c1fb87b100561e0c3bf832d063e09b436e8a6908d22ce41b348498686175c2e28403086200ac97b928b17cd0d0e01583431521210e3d883d307b237c49458ca8880700ac1a18a9100561e143c186170efe4bdc421865f2586187c10681b727ca2f9c43f801103c61ec42019351182236a43d58d628807367c2018cc890870c9c19881ef00561e143c186171086212453781e3291e2a62424d34f1c19210e01587850f06185c0e0884326ae36ca421c8430f61211e01587850f06185c0e0801b26ae3182421c327066207bc3c0877f075a0ec428d8843052a2e5c395887f1626075a421c1db03b218b496847b180561ec41a18e1f0f0a1e0c6d187f98c2e1fa60e093568f631ec471087e91c3e00ac06a8c6f28b2071c6d147e9822a37ac6d1802b0f0a1e0c30a837d0c2e07043c081b103660d141a382390c5618b424186b7185e1a4471147b18f0a1dfc3d8865b0c3e389c0df825d16551ec601581f90fd235dc3d847e983f21e143bf85e30cb20fdc3f48e250f621a1c70d8b3309aa35023f4c1f90eaa1ec66e794ef1c4d1d5601586831aed1af60f193e48bf71e143bf93ba8717175c2e6805d07e5065e5d6811b136900ae0cb838b00561dfc2ee87850f02177c2fd87291c4e196c0fc94ef1b9d17ee3bf85dd052a1e14015850397fe196a1c5c5dd0f0a1dfc015865907ee2ce42ee877f0f0a00ac32c83f7075a17743bf8785005619641fb85df0cb607e4a76838b10fe075a1c7c0b325a90e2e193833103de0e3c2ee87850efe00ac32c83f7032e1e0c3c08c110a0617bc2f583d314fa29c46f88d9914f60e2c0f1934915f62bfc2fa8ac68717178434485ef0f061e042e985cd065a0c9c3d5838a8a07140c2f6877f0bba1e14015865907ee3044193833103de0e3c0cb85e10f020cb41e98a7d14e236646fb8a7b0d12078c682825b04922ab2281c77f0bba1e14015865907ee30441c785f10a06358c0f194c283d307a45f445358c522a9a28fc62b1525140e193833103de00442ee87850efe00ac32d8659278e4cd21fdc7850f0221221c7c38f0efe17743c2802b0cb20fdc5e043df955a18ac5af438f8efe) (ReplayFast.packedGroup 6 0xeb2026c05b009605cc01585d70b9a17141988327063e060c21e8b1902624cfc099804f009a05bc2ae845b0d0e35dc219820f0bf64cec2339387100e2a643d786f519a91ebe51b8a9f0f5d201e3d887fb02e504c63c0877f064e0c7c395813105611fee0e487fa8f5f1e1451b8aa08deb1e040bb80490c5228d22fdc331063e083c2eb85c508661ec46628d830812080458f8a98887b060c0b983390f021dfc21e85350e56003414a85cd064e04b40b7935d1ace361c9498d628a6b05cc19c85cd0b8a0c9c006812f02de02cc2ae443d82e60ce43c0877f0b9a1714193811902de10f439592950ab910f608c927e881715741c5c2b10e55060e1a194c68253273407788ea81570d0c3d885d70b9a0cc41938031006a07cc1f980ab151a32d4678812783ce03464e6888700d301e41d6405b82e60ce43c0877f0b8a0c7c0cc8195006a016c0348127025204ac395800d06861e041c580d1018e26bc21e8534818f17341938013002203b2034c05b0b8a0c7c0ca8199006a05cc19c8069022a031c0c1800d2516299c9b88be70f5a1e0456b8a5d1085031e03485c5063e06540cc803502e60ce406380b12565031e034805b0b8a0c7c0cc83430ba60cb40898d25018e05cc08a83431c8a1e143c089210cca393c10685fa80d301a402d85c5063e06540cc803506861e042eb85d30b9a0cb41f7840b033a02c405a81830226349425f89af123602f45ef45359a4a031c48d443d86861e040078787196a37140f58ad68817175c2e683ef00b61ec43c0840b001e1e1c0d68be715ad102e2e9832d0226175c2e683ef00b61e04165891b00561e04198832d064e0c7c2058cfd278a2db45a48d010486347a205c781065a0c9c05d825116910b2e2e9832d02261ec43c2878106620c9c1e98d0518ce0404490862b03de23ba034c05b0b8a0c7c0ca817306721ec43c085d70ba61734196806907de26941e981ad0d12044c68288cb0202319a034c05b0f0a1e044dc85c5063e06540cc803500960d0c0b9832d064e04540348139026e02c405a8183136a264421e8c491c8a38e42c886bf087219b440a825512e901a63c28781137205cc19c800d0f5a299c4d2862b12b5016e2e2831f032a066401a83430f0a01a416582cd081614d40ce805b0f5a1bd453389530c4e256237ac34306620c9c37a89af03de254a37ac02b0f061e0419683270f5d01a62e2831f032a066401a804b068600ac3c18781065a0c9c034840b033a1eb429a805b0dea1ebe33f86b50d66038412846f58d160d0c0b987b100561bd43d7811500220d3c7228a8d01aa26523d7c11906861e142e985cd135e37f44d189a10c5216442b589530e8220443f2853708b61e1c69284bf092226723c3c331064e003c0fb46f5868605cc01587830f0217342e2855b019a2f343408e57135e1acc3608a85133d016e2e2831f0332065401a819d0f5a0d0c3c287810efe173419380d10f0e04a409580ed0e564a2c02d8d25135e320408089190c5223aa29ac5c5063e06543c0877f0a6a1bd4094812b0e551bd62e2831f03320d0c2058195006a06743d687b10f0a0cc419386f5001e004c0d681f7134618a44a946f599221bd23d6c5d70b9a0fcc94583ee8deb1e14196832704b625cc313896c8a6b0d0c729868f0d1a171418f8195033200d4205819d06861ec4061939d1a4a004c6fe440b8b8a0c7c0ca832d064e02c409380b5030638e421e843904aa102a21ecde51c72174c2e2832d063e09b42768e5704c613544bd440b8ba617342608e530d1a1a3c4b7419da62e05ca034c31f06620cb419392f100d1061e3478b4483071e043bf8139026e1caa034c5c5063e06540cc806f00d2060c2eb85cd07e615dc08c834306620cb419381f7030a1d0440d8afd02b209441a1802b0f061e040c386b50cfe531a0c3c7b107b236ec0f593a7154906163c2832d064e1a2c347825b030a2aa43168b46830b189c3148aa48307175c2e683f30aee052c08c83430f620cc419380b902ae07dc3d78afd0f16206c3a0868b0d1e4f0c9928013015e06b444b81c3154a00f43c940698aee052c2e2831f032a04640258343065a0c9c01d81590f522bf43eb881b0e821a2c346868f00d2003c129932480d3171418f8195033200d40b983690f0a175c2e6832d064e226c03483ef0022018c0418377069609540adc53516a101a603787850ba61734196832700d601a40088083098e096c5a58b510b3210f431c840c818f0404640404b8b8a0c7c016938d018e06640ca815b059a012a0adc5d70b9a147c1f9818300de0fbc19f8011007603240168629068605cc19c87b10f021dfc3ba818500c223340ad87ad0342141c09c8137016a111c2058793136e1cac0c3878f1c7214942de41858efe25749e6928a8097175c2e6851f07e6060c08c806f07de004401d802d01920d0c0b9814b0aee05643d78afd0f16206c3c987410d161a340c280590106201c02541858efe174c2e688b10f5613020c1c5d70b9a147c1f9817306721a220add37312b9032e2bb815a818f175c2e6851f07e600ec064802d0c520d0c3bf87750196247c06388e1119a23c40ce82cd0aee056402c87af15fa4b6442a878b1036087422387930e82060c0c283150dea1fb2063c01d018d1eb64ae805910c9061e2bb857113360d2c4d540c7923e032c2eb85cd0a3e)))) (q (q (ReplayFast.packedGroup 6 0xce43c0877f064e001c0de81bb278e018c29a872b266e4b92070c04b0665031e7228c81038e371202dc7850f06175c2e68331064e0fcc0fb81e8809f392c3d88331064e07bc5798354809b072453a404b809a012c1a185d70ba617342e2832d063e013c02d80c707de038433e867f09da09b472b89af0269038601587830f02174c2e686b30d6a038425f40c782e600ac3c187810ba61714196832700260d3c128936506f1016e0b9832d063e0514026804f030a000c000805b02e60ce401587830efe1a0c36f85e914c6061c06381410e4a04fa0c3c04d009e0614341877f0f061b7426487b1030e0f4c0d684031bee003c9f48d04830f01340278187003231ea0c3c5cd0ba612f42eb83ef0f020cb419381c304aa4ddc0c38bde83871e041968327001e1e1c1298be715ae1a3c552418586861e143c085d70ba6173419683271ca638e40c283ef097a37f44d7848f17be2f6c3478629168a2b343c38254830b0d0c0b987b10bae173408a801314ce0044a628e4507e62a340c28602828b09b40a294c50379051618f832d04da013c026805b00961ec42eb85cd07de05141e981ad14ea100c6fb800f0d824ddc23041458b9a174c25e85c509da04d471a929f144a2f6407e8b6e826b1b043618b70809f0d0c0b9802b0f0a1e0c066804f0d0e1a0472b8e530dd2391430a811506fa37f44d78344809f0c7c1968173019a09b40268135009e003c5f393e4826b00ac25d404f82e6013418f832d019a09b40de94c50056000c1a187850f06174c2e6832704aa013c263847f0a3604d430a8373028a349472989af1bfa056e24c8348828b013400185d30b9a131c23f85d707de00ac0b983390bd2116c02d804b0f020cc41938d7729321c9440381ef02de05143fe87d50386361a0a2c5d30b9a131c3d8878507a60b2c6fb868f0d1a056a09ac173037a53143d893ab2599013e00181730ba617341bc847d06a6131a026c05b009605cc3d885d70b8a0cb418f804d009e05141ee819d026a0334055826d02660e14239933b07ee10cc21e81be826b012c02d804d009e05141ee87b102e60ce43c1877f0dea046434481c904e61d5434186df0dba132427c81350bf6199ca198ce1197a10e49f4866980323a1a333c7b100561e143c1809303f206dc30b8c7718e917ee2e9832d02261ec40b9802b0f0a1e0c3ba85d70b8a0fdc1b984330c2a01bc63a80d50cca266451089170e5a067c166859d05ea062c13f81fd0f6d04d6264804b00b6013402783dd0f6205cc2fd83f706e61cb401587850f0618543c0863b179604d463a45fb8ba60cb4089802b0f0a1e0c3c092d1152a06dc30b8c750cca30a44908d13020231ca27cce2f1a3610e49f48e4884e7174c19681130096016c026804f028a0f7401d83430f02171418f84ed0bf609b46238d2109f20bbc13986670eb619a448e80f1147d1d6e49d80f1118d19a61a187850eea0b342bb81590f522bf440f83150ebe1d742ce86691479199e177859501fa03dc3af88df1176208c166857729e113e60a2803b009a016c02583430f021fec27c85950eb6199c50380f3120d1d6e49780f3117d199e1a187850eea0b342bb81590f524b6440f87ed0ebe1d6c17a866714091fee5bc897b120a4fa450446f58096016c026804f0dea0f7221ec085167201921eec343033a0f745bd81431b1e10f41a18e390f6205cc40884c90ff5204655887b08ff74bd499d443d868605cc0668e570d860d0c05a8791046e37921c5c9a1144e046c5c84145809a013c0ce805b028a2dec1ee814308790516026804f033a016c1c586f501621fec2eb85cd07e61ec401583d9035a329c1b383630392051421c8cb08ff7013402785d70b9a0fcc0ce805b07161bd40588331064e07cc1a18be70ba60cb408987810b9a1714193895315ae2734475827f0a0e03cc56784ed0d7e204c345868d0d1e130412a8aa68deb0c9c2e687810efe171418f840a87171a1c055838506620c9c0f985d70b9a0fcc3d8802b0f061e04196831f016611b415886b306ce09540d687d51ac62f9c67c8d6704822a921c2c7810efe0c9c18f838a815702d42ab8140809f013402d804f0156035c01a8d2d00961ec437a83850f5f4e5c962438586620c9c0f985d70b8a0c7c219820f0f5e321467281e707091ebe2eb85cd07e61ec456189bc8deb0cc419381f30bae17341f981730f62171418f83d9190a072465887550866083c4de87af1605035e198832703e6175c2e683f30f021dfc93f872b0a36035c37a87d58f0a1e043ea8b630f0a1e04a5186291452046c4d147d59566254c08d89cc81af1ec406b83ae8deb1ec41ec8a6a8bf71ec40e48e34815702ac21ec343196a1ec454685cd0b8a15846c785d707e60cc4193831f03e60adc1fd81e703060484559404f868600c4017804f026633720c1c92913a2047c4e4413382e600ac3c0877f0b9a1714193831f1aee1a1c205404f805e00c43d881730266060c02787fa830704cc2e287810efe1734193831f08b6102a099c5d70b8a10cc1a188b90f61013e0b985d7005e1714219933b063e00c401587830f021dfc193804f0cfe1acc1c585cd0b8a04c6233855c809f00bc025889b06620c7c10785d70b8a10cc0b987b10b9a2a6402787af08120fbc6708115019a1f52027c331063e083c2eb85c508661ec458f92d10c5a) (q (ReplayFast.packedGroup 6 0x61e61581711c96017c5cb870f2546017c22d87830f02539c60f81c31a9904d60b8805f18561c3409a4171985605cc153817103f24d820b8cc2b0ea22bcc6158173054e075202fc05b1856017c0b886810d0a061c3a98e50830f017c02d81710d0a30ac0b982a70e6a061a0b9c1731bb5061e193831f00b605c4159805f0d0a30ac3c0833103de2afc0f18af30ea236ca0b8c05f1856016c02487850f020cc4193831f1c5e05c433e8e330566374c39a82a717a62ecc28d863b0c7222b458e8b0d1c52083c20f88471c0d017e02d8c2b005a017c33e86850e6a38ca02fc02d019230ac3bf8331064e0c7c0c3805f0c520acc6e98127854e22aa02fc327063e016c159868100561e143c18615005a032461580490efe175c2e983310a3e18a439a93551ca22b0409381f300a2017c1f493170741061e02d8c2b030e38ec714868112fd061e064805b185622b4340802d0192199439a8e48830b1e143c083df169105ce3a88de082e352ec7174145832e291209ace4b178a376a099c11d1321049e02d8c2b065a0c9c18f868108ee02d46ef8d5504da0ad41318b68822b03c44f9405f94ce175c2e6805f07e9035e5868b0f0e1a2c22066c77f172e1c3c57b405b80920cec01585e9019a01243108c2b00b61cd47248ddb0f0600ac3c086b50472037c615405b819a01243108c2b1bb60a9c193831f0566016c3c0833103de2afa02dc05b00920cec01585e8819b012419d802b0bd230ac0668b9700920c9c18f80d70e1a032428f8629076a0acc5cf81d481af035c61580cd172e045461580cd172e00ac3c287830f021dfc193831f0dbe09741598b0d176606dc3328617046e375a08acc2b005a1d4457981d481af30ac01680cd172e1e143c08327063e18eca2740d5a5a22a52066cc2b019a1cd40168751064e0c7c15987830efe2f4c15387911bc21b7436f84c901aa199431c8dd700561e143c1861506fa185c6158327054e13243c0833106e237340db837303de2b2c54c40d598561cd4024833b005630b42aa85e91ba60ee4a6b863108be37240f38483257210c2066cc2b00561e0c3c0877f019a1b7406a86b50472035c6f080df854e08d206bc751019200b428f862900920cec015877f06620c9c2f483b903de2bda066c02b0f061e0406680d50d661ad424182391856049c06f82a701ad037e2e985c51bc2372406f8bcd022a375a093cc2b00561e143c180d7054e378406f87511bae29f4a268614822b045427440d79856308411a8de081ab30ac7289355184103363c1877f0dbe09740669355177103363c1802b0f021acc35a832700920cec19685e9019a0f0c9588250819b1e0c01587810d6a0cb419382510056012419d85e90f061e0435a86b306620c9c95881ef077a0fea02dc0490c4249ea027c0490c42538a026c3cd2676012e28d92aa80930d0c0258d5b0f6205cc02480d500b6033406b804d009203540b9805b00561a1c6bb80cd0f62072402740d78092035402d851f00961ec43c28a67002206145f38c8d07b20a6a06ac5d70b9a0fcc00883ee80b7012402d80110ba6173400784bf0f6200ac3c28781278a2db4a5c80d507a634146fb8dc9048a2d443138b5481ab1e0c3c08bdf17ba32445a2405b86620c9c0fb804900b603540f380d681c31e143c181e881af1e14569851f01ae147c3d88785053607243d78e4a81af012c0b987b10eaa09f46a640d58092016c28f81730f621e145f3829b039232ac3aa8cb080b705cc3d8802b0f0a1e04198832d064e0c7c1ec81ad194a045453394c5086232a453f80d500b618b43158a8a80b7294c1a98a548093016c02587b1033a049c0998d4d0092035c3d680e1198101260258127026635340b987b106620c7c1ec83d3191a34e40178115028a33041078d490812199402440d78096016c0ce8127026635343d885d70b8a0cc418f80d7005e3304219820f0812080458b40d78b8a0c7c02d819d024e06542e6832702e2035a093c04b0f62175c2e685c506620c9c18f8031006a0fcc64681f3033234b466083d9024d016e02587b10056175c2e985cd00b60fcc646813507b202d40588d45030e0d9c26084390665061e0258cf51a8a147c3c185d30b9a12fc69c93db092213245ee81870d82355a1aac0ad00c50d3e249846280b7016c09ac04b0f6204d40c383338392355a02dc04b0f6205cc19c87ab0d12351467a81c91aae061c21c84c927d23552025c7850f061e0419883270096016c1998c2f0c5607bc57f43338f06012c3c2805b0c4e0cc4193862d0d2d0b2e2ce82f5266509ce17a8760838738bc26a8e4a830f1e0c3bf9310830b05cc015845b0d0e35dc40341358f021dfc2e685c5064e0c7c2058473070903862048b38818f18e49e8405b80960d0c0b987830bae1734198832d064e03841f7811503de016c43f81d1018e296a02dc04b00b6175c2e680e107de05cc01587830f021dfc2e985c5026a0de41bb8b95028a11a427686830dbe06140588b81259506164918172828b05cc19c85d70b8a051209ac32d02e6175c2e680e107de045419881d1064e012c02d81ef00221ec42e985c5026a13241b992c5030a061c3d580b109da06ec0fc84f9288e31d20c3c173124606f20c2d2c506620c7c945820f037504d600881730672175c2e2933b026a0516945929d026610ca09ac1732676) (ReplayFast.packedGroup 6 0x252407a81b712f203c40118c5881eb069c0d289330356022c4b1807718a2040465f4073835606943bf886f01ea280438c8775138206dc4ef8001011601cc641477f8e3203bc6454775804e313238cc1ab034a06a442888d501ea1c6448188f3036e238c0128c4c8eb70fdc04640f5991606940d480f901ea23523aac0bd068d1c6600081ab034a1c623a9c5d50b9e4eba391c7230ee11c660fc80770116320a144c011189a0064645428185120a040de41f587120d1a098c5790b3e04c20f8c1f1064607d237ac21d088e19ba279c27f0a0e042c9da80a289df13cc2e084ee8dc701dc178818c8db309fc37b46c78a2214241bc46c38ac615842d086c189c24cea358c3030b521b6c3b9469f806e107c1e4465fa676197432f861f03d119ee33d8da726511a5e1bb933b0a160e9233ac621084a0f22229c4532949199e22686748c070e941bc45fb8afa1d2a2f2c45125fa0fd22edc2850379175e28a86dc8ba71cac398867f0e99173632c85c58cc216ee11193288a6b0ddc99d80cd8b3e033228fc7350d35140ea67874089f314b423140ed8b1203b2274c389068912ee28484f088ef08340df445f8b02013a21ec5ad0ee110e61c08344886316b4a55440b889e02b2203c61303a1100e1bf834687f7154c0f243df87920ddc066c50b01990f761f38395009d0f0e18081998b56066217dc2fb03310ef62d785b10cc1089611282d100990e16159813e86e3004c072436b88ae19d21a1c5ab03250cd628483338b4e013a198c7650db90cb632d8661080e06ea193c55307950c7e01b862307950aee36a948c85731434383429b8a12119c27642798b6e16e42dd870f05d6518212cc2910f99095e13c868f0ded07a62d481e8844f024404785ab060252d20f4c3030db61dba089c5190526044a0eac64b0ced070e9948677035f1d2c30f81ad86161d320cec5190e11061e34f82db0bd2187c3a541858af6160423f417380d6019411380ac82e317240b584a901d6039414592e0826b073c13481bc805700aca3a41278056525a070c02b27a50356015931c819b00ac2f240c980561e2202fc02b2631016e015932c80b300ac5c3404f8056176a026c02b0669012615c8317057500b612c832104ad00ae3c18785005600b402c867f009a36ec0f1804900b638fa024c02d00b219fc02f804d1c92012431187810efe0c9c18f949b079e013c39583cb00720ac2027c04f009200b431186b100b219fc02f804d1c9219940648ddf1ca2146c2ac8465297e1b1a026c05f005a016433f80490c46326c3c287830f02174c2e68331065a0c9c0f7825301aa013437480cd1b66199457c8b5d185e2f9c316869301c2302c1f484bc819b033406a804d0dd20cb401680590cfe0c9c129833103de1e0c0f182431555033606a804d0dd20c9c19881ef00be1e143c18ddb1b261994963404d80561e143c1804d1b261fe46eb405ba7fa185a026c049005a00ac3c287830f021dfc06686170382016c0268237052a0a9439585591ac501363c187850056185c0e0805b04ba0134630801b1b3d03366d780cd2836016a06ac32d005a016433f832704a60cc40f780490c461ac402f802b0f0a1e0c7258de115e637040d7824303822aa430b86651c810336024802d0f021dfc6eb8237052a0a945ba872a809b017c0278049005a188c198831f037e083c01b841f0099017e01692c500921094066805f19a10336024802d0c46538c02f801f1b99017e024802d0f021dfc31187850cb607e402786b103b60a54395855929c60a946148d8b09a235ca027c02d0092188c64d87850f021dfc6e9804f0cb607e40ed8295054a1cac2ac8d7a809f012401686231936013c70385c50ba61ac427480590cfe38cc71a805f1c521ba43c287831c5e22b42ff85fd183207041b58c6a809f012401686231936016433f8e330d6238d402f8e290dd2013c71788ad0bfa0df41bb93dd083e4c8c1008ce080bf1e0c3c2802b0c2e0704024802d0c46326c02c867f1c66374c6d4805b83c606ba02cc049005a188c3c0877f064e0c7c39387290ab20ac2016c05918560a9c024805b0bc600b4961842529c64cac6e6405980b6178c3c2877f0a0600b6615877f06620c9c18f80d5019200b415980591bb618a4093405981aa00b40648c2b00921dfc198832702e2147c314805903de2b7c1d980cc80b330ac02f80d5005a032409a87390e7618a428f8327063e0acc3bf833115821c640f9805900c214c4100803b1146033c4c94171946e04d606a802d019218a40eb40d580be016c09a867d1856035439a8ddf0e1a1c3c3c1877f08ca132460140d581aa13240b98c2b172e119402f40d58092016c0b98791007205c42f180d526b219943178631079e0f241fb81d3264503563c187850056185c09a877f0dc6016c33e817326aa30ac5cb8171064e0c7c159805f00921e04198832d036e07bc12980d516520ecc96781850c764aa4617417382e20c9c18f805b026a0acc02f845b009200ac3c287830f020cc45d9863b0c7219945868b9d041e107c0b986d9036e2e9430b87b482e71e0c3bf85d30b8a4a1a0b8c327063e016c09a82b30cfa017c61587830f0239246ed8735054e2edc3c1877f046e0974371823509921a44230413582e2392c09a86c3030e30ac11b8172826b061c3c18781064e0c7c1598135176d))) (q (ReplayFast.packedGroup 6 0x6ac4318313013a066c2ec832f0d7e1b4c4be80f104e235643b286771362087415287c10f7e099a04ec5c7063a1c2c04f876f01ae1b4c368809d055606940d485cf064a1c2c3a581ab0336069c2ec832f142a22845d6898b121e2e8c5b387790aee0b3407e84fb0b2e09c417687351aa21bf49948ba9043a111c3e5409d8e16171c18e876f0d7e1dc42e783250e9606940cd81a90a4614c42958299062204cc3bc809d023a1ce461a8a1309f61fbc3f084d8813b1de40d281ab0336069c498885d12ee2624078827105da13ec26c87e30fbe1cec3d387c10f9202740854299834a069c39b40d7813e173c192870b0e9606940d380d705321cde090811f0e22250a14cc70b0b8e0c743b786bf0ee206ac0d388a305321cdc39c811d10ba111c21f898d0c9a261239bc3110a0e09fc2e783250e161d2c09987790a56148c0d5819b034e176419781450fea17cc40693290dee1cdc3e5880b023a217410e898c901706ac0d2886d043a285a14cc5cf064a1c2c3a581330622171c18e87710ede1afc4058298914706940d38a19023a263a099c1a5034e04ca405c1ab034e1ce408e82f110ba2584223864f13191ce60d581a510da111c21f8a170c9a283a188c1a5034e06a4460811d11a50a6618683110a56148c0cd85070fea203439c40d78e16171c18e809f0ede1afc2e783250e9606ac0d2819b0bb20cbc0d480d72652229c14c8a1511422eb44878bab17521de4166827f0a0e0874405878f0f4e4de40be817905471e4c0a68108853306ac0d2819b05320a8c189811b1486291443a88a31481229e0d5819b034e06a44c589b51366218c46489b105320a8c451c77904fe141c10e93791017203c39cc7350ded035e38585c7063a027c3b786bf0ee2173c192874b034a069c2f980d705520a641518739101626cc08d8a4290170c4c35f81ab0336069c3bd827f0a0e1be4401880b101e1efc484937911460514453811b0b36165c0bd8863134e26b413382130cae1b6c4af48a78c6e06ac0d288750dea084c520864f13c5228e31b81ab034a1edc08d88750dea10fc520864d145d1ede31b81ab034e218c37a843f136219344d347398b9e0c94385874b034a069c27a8739136913d608d857714890c4e0d281a70352236408d88c8828b1dec13f850715b61be206bc637035606940cd81a7035228544508bad1316243c5d587790aee09fc28386f91016203448486f5175219345cc859b087e1fd204fc5cf064a1c2c3a581ab034a066c0d385d9065e06a41258777028a228c50a88a1175a262c487859d0aee1edc27a8217043a086c1098a931752299406b82292652183c308865117562e245cc85070052111403c87f106261e2c0a6809e89eb069c4c585cf064a1c2c3a58bad0aee0b340d28a150b3a0bd40d4890f035622843bb819b0bb20cbc27a93791056203c3b186bf114e2ea499485f311522eac3068b89088a14143e548a98b9e0c94385874b175a06a448785070e6a1bea453c19b26f220040d4890f035622842ea832b088e1bd43e585f30a0e1c1c5d544f5834a28542ce82f50352243c0d588a10eee1754195819b04f609c413f827714ca2d9c5d58b3f114a2ea422388a70e0e204435f86d517421d8c5d184f52771229e2f986130cde2e243ff85050fe922962ec832f0c1e4ca23dbc5cf064a1c2c3a581a5034e092c0a288a313162eb41668a150b3a0bd40d588a10eee176419786370cee2ea431d821d088e035c0d4890f035622840d28a1503360cbc18e820f00de1edc5b381b714ca009c13d87c781461e2c3e347b781e209c43db818c828b06940d387130e1e0512451c1a5034e1c34099c1331435226e0088064912f35d41ec8c8e8d4f06f42f486df0c121a9c384405f87d2004461183cb0d3e017c1b1489389a24fa243fc0070c46154c19384790b0221be363804e90cb0cbc19281a703562fda42fd2bf267521464289081092246a2428c48f092641d2301c8070c05211e100864490871dbca358772902b16ac0ca4811851a1aa438444b1896212dc027480786f2112c99d47fd879611241e647fb8af60fca3fcc33b016a1fdc2aa85e309010e0e0088382825b000c096806a8fab0fa41e347cd8c4652423dac395263d0cd62248687030a1a1c0f2833508fd1ec624884628f5f139499d47ad8c420f323c8c3970bda18623c4c00300c91e1e3b286588f0b06ac0d2808c8f0706ac0d28781883e02323aacd6f070231723a9c00f00c91c961c080728513090411a40f58dfa1ad2039c1ab034a069c0d4800100060a24039800f01ea217c428886f0e4a02f445287810ea60504454811d0eaa35a23c0c1ab034a21bc0d48851034e217c45380f30eaa34d2392c073001e1c9467947758f424f52392c0f50356069443781a901de214207ac073001e03d462a801919e511ae166874081eb01cc14480f50352069446a81a71186000c000846b027e242c08d871888d70004001800f0352069446a81a7118600142358141122a047438ccc5d0032349a235c1a9034a23540d388c30baa173c38c80c1122212fc263875308d6244c39288e301f6009462c472586560cbc0e885eb0bd21c943ba477f98a2006465f4775864a0c74159471986560c940d4825111ed03d614480f50046319207ac755000203d401381a5034e24cc0778c5881eb06940d387551266) (q (ReplayFast.packedGroup 6 0x285404e85d50656066c19285cf065e0c543e1879b0f4a0c349af8b890626299401387db174208a43a68709032e18345d484470c52029455c8523807607da189c09f09ea0b140ea81ab114202744528313088e2ea227ac845034a28540d382f505da092c2b88b66858b069c04f898b034a285419285cf058a0b3459f8599032d0c4e0d4890f034e262c0d588a1034a28542ea819b062a1f0c3d2935f061a2e2412c8229174215cc28080bd0f9605ec084430d8f4a1e6c282840684531a2c35181970aee1d020eac1ab1142086c10e8a65114a2ea204fc09d035606940cd81a70626027c08d82c1107621d40ea85b30b7216dc28084fb0a0a141c51c8a3b143e290c114829904960c3427a9379043608744e18431148113d62ea81a504f609dc4e189f70d520962186c5d506560694415881d0ebe1afc382868b0d46148a14cc5d50b8e0cac18e86d104cf1c1c42187048453069441d81a705ca0bac5018571049507560d2809f023606ac43a883b05820c4c04e832b0336069c19281d51386009c10d827b04ce092c1868a410efa111c11482e5140615c452185f705324edc05280b901761e5c4fb930d0df61a2c12d4299834a069c192832f007600f40fb8182845309ec10d8027062a08a43cd8298861b06ac0d288750336176419786770c9a080c517809113c610fc49282e7186e1f1a133c31304f606ac0d2811b10ea086c01382c103361764197877705d608a49bc8315029a20ac3cd80a50b6a111c3b08a410c6e19da0eac1a5013e046c0d5887510760c4c04e819b034e0c942e7826703aa0c34138827f04ee280c52189f7114a290422385710496165c35f86d5147616543af88290fea13d42ccc6a50e99165e0d281a7023620ec2b8824b035621d422382c10baa0cac0cd879f0e0e523427a8a450e5617cc3458e550e82206440d89090fea1d5c37a45718baa171c195831d0da61c1c421948c83ab0a7c0ea42038bb20cbc327867683ab027c08d82670356069443a809d0336069c19285d90b9e0cbc1018213043a278c52081d50cee10c431b86510c9e287c517824b0ba611142cc874b0ec213d49dc45238e822912101c09f0236069410189f7062606ac43a819b04ce0b049ea87a1062a1e6c2038a1f0862290419285cf0a461d34357852b1471080e0cd809f0236099c16093d50f420c4c05d8203021914ae05e80230219148e04f811b034a069c192832f148a136631481ef030510c62ec832f0c224ca2203c029088a0e2e0868299829a0292133c1a50efa1dec52088a51485080e04f81a502360c4c0d5802310e9027e189832b035606940cd81a7064a173c19781a9127a218c174809f136a1d3410186a50d4625c407389a9057a09dc05f8501187208a44a588a5136208749ea87a1021a00a420389968453009c10d87750219080e2e78325034e027c4da874b0e9a19fc0d2893d05d220cc18985d9065e26cc13f850704524ca44d882670e36080c15e89710d5a17a2101c1a70356218c10e850704fe1dec345819b26f21f0418a880f0f761e6c36c85c7063a1afc3b98637034e06ac431821d034a24f4101896903ae10c40f389a700f21e4a101c0770405099e0d381ab10c60cbc2ec809f136a0c4c4d9827f0a0e08a499489b1043a1dec2e783250e9a1a2c0d2893d05d202740cd824b0b3a0a5c9bc882b101e1d8433286fa8453069c4d9877b0b9e0c943a5874d0d16069449e82e90356218c419819b0bb20cbc2f9946b0df619dc40789b1043a4de415f81ef12ad085e2e3831d0e361e34421409f834a069c49e82e90356218c18985d90e660b0c04f89b304fe141c133872b053217cc1c58217042608744ab89691362193c114438b8e661cac283827f0ef2069c0d58863034a24f42e3819b063a4de43e0880f10021eec37c86bf0ee618dc3db92d71362193432789a712d201e410142998e6609fc28382670e561de40d381ab10c6171c0cd85d9065e0c7499489b1043a111c9bc8315101e1e6c3d282990df24b5c35f86370ee50a66399872b034e0cbc2ec9329136217d44cb881d101e06ac43184470a0e09fc3bc81a5127a02740cd862707160a643a085bd0d1a1a3c0bf817b0f264a5c08442998a0e17542e381a70bb2173c18e873d0ae21b644d486bf06961dcc1f783f5073e00cc20e87ac84cf1de40d381ab10c6069449e809d0b8e066c2ec832f063a099c3b7824b0b3a0a642f99329136208743328da4853306940d3893d0b3a1de40d5886303360a644d8821d088e4de43e5880f0e7a1bea14cc1a5034e24f42ce87790356218c0cd85d9065e19dc31b8761104a20a4415930d26f21bec109873d12d21fd4328843f134d099e3bc81a70356218c04e81a50336176435f82670be61be4401880f103e4de410b8213043a255c4b489b10452193c31b875d0495099e35f809d0ef2069c0d588630336176419793291c8626c410e85f70c524de44a58957101e1bdc12b868b25da25c204fc2c30ef21ccc0d281a7127a0ba40d58863062602742ea832b03361764197809f0e56092c13393290e0e1c2472189b10d7e1a2c332821d0eba208c415935f26f21d0413b857112e21aa44d44267813a069c0d5886318fe00a401389970c26252a06bc02718fd027e39985d50b8e0cac18e809f0ee61dbc382861f0cfe1cba04fc2c30ef206940d3893d05d2) (ReplayFast.packedGroup 6 0x9fc0d389310ada06ac4368837013a18dc0a786f502661ffc1668afd02a61a2c347862913da032c0c1417b8bb20cbc3268676821306bc0d280d7106e027c0d3817b035a04242c6859114260a6412541af834a035c41b809d034e0c942ec85cf065e1df43bb87791896285c1258a1b2652085c3a641ad834a035c0d38931106e027c18885d50656140427d85051422284c5058299049605e44058197035a1c1c38488110daa1a8c4f689ff02660b1c05d827705de20220d6c179101606940bd81ab10da17cc30989bf004e09ec05287970f72072a0cbc1a5035621b40d389310bb2173c01d803f102e28320bcc5d9065e05e20bdc1a5035621b42ec832f088e111450b8a0b02f318349944109813e06940d380d7126215b40d5886d0622066c2ec832f0fea1fb42de881b25b21e3c3d38109142e4ca4452860d137e282c10d827b080d042604f81a5034e035c498856d035621b4188809d064a17642e7821d02121a2c3a681330c4e18a4506818302f2284406589ed04ee1ef4203803b102e282a065c1a5034e24c4166832b064a05ec01d80cb02ff02e412d417b864a0cbc0fb4179834a069c4988325065e02f429187f2821306940d5886d034e24c419285cf08d6286c3a686a30d4a28444f682770a55035e04f8311035606940cd81a7064a173c0d4811d0b2621740bc824b0eee035c4c6844702121d2c3a685d30d16188c0bd88a30d461a944c3896b01ce159c28080bf0fda342c983852f093505ee2e7832502121d2c0bc85d30c4617743a6868b0356069c04f811d10ba035c4c68447034a092c3bb85930622176413f8507032e06b42fa898102fe069c04f811d01ae26342c981a502f2092c3bb81ab10ba111c1888507013a066c3fa882917e205ea0d6c19b1c3a1bec2908ada832f1b9c0d581a710ba2634223819b0bb2173c2f986150df620343fa817f8ad2159c4c19283130d04260bf81ab034e027c08e885d01ae2634223821d034a05e412587770212164c188809d033604cc395856b1c9a19947218197114609fc28387cb0fea1cfc40686fa832f06ac0d3885d18fe00a401389810c26251a0bfc1ab034e027c08e885d01ae2634223821d034a05e412587770212164c188809d0baa0cac0cd83250b9e18dc3b088271052242433785f303021d2c099856b0fea141c451817f0e11060619285cf0c3e174a0bfc68b10464d7c414819b034e15ac3a087f5058e14044b586a9130d035e0d281a702f2092c3bb81090356027c08e885d1062164c188809d0bb20cbc33b93290c6e17cc0a7876102661cac4128829105615ac986817f1146229406b894682ff06ac0d3885d033609fc28386fb0fea1cfc21f9379130a084c328896082f304240d581a7013e047442e88310b2602742ea832b034a066c2ec832f02f2263433b932904061934324814f12c22614048817f0266084c03b843f19de1de43b2946b19d61c1467388a30dd61bb43794179834e027c08e8831062202742ea85c706560c740bc8181032e228c2b8897701e235643b28266832f06ac0d3811d10ba2584223877d0b260c440cd8507032e1f249cd80ef0dc5065e0d383250b9e15ac4c881ad0e95060604f811d034e04242e3831d030105e6084809f023a171c0d3831d02f206063b987710d7e060445181970ad626440d6c71b02fd065e04f83110a0e09fc0d581a7023a2174223821d0efa04242c9819b064a173c19787cb0fea203437b868b0e9a07bc99e41818b8e0c743b981ab034e047442e8447043a1df4418859306220cac0cd83250b9e0cbc2b8829912ee2624078827109f6352c3328d470dfa1d346a88db5026505e60d581a7023a2174223877d1062164c188819b0c6e195432b898500f205fc0bc88a30ae20a644bb898901e213ec36241798a0e05e20bfc1a710620c942e7856b0ace26444c3817d8d3a1d320bcc1ab034e2174223821d0efa17540cd85d90fea1f243ff87d70cde10342f985f506d20e8c4c041098356069c04f811d10ba20c418881a5061e0bd40be817905e20bb4125896112ee080c2b8898d1146111c01184f2813f06940d3809f142a04245d4817f05ea0bc41258203161105fe0d3809f1316069450a88450bb20cbc0848ba90cee4ca40a78197059a15dc31b81a9121e07545d5850704fe06b40d588a1013a066c0bf824b0b3a1d84414882b0fea4de421f821317321944584417f8bb20cbc33b81ab1142069450a819b040619345848b990426166c21f87ca82f716741394153900a1bea0a7c3250b9e06ba084c1a9013e243c0ea8bab0a0e09fc0d681a7131606ac45081a5142a066c192832f043a111c0a78109059207bc55c414f8352243c0d588a1034a28540be817905e20bb42798b0916ce009c0db8a64821305ec223821d0f960c540a781530f361e943c98177021105ee10e818102fe05ec18a879b0f4a0a8a0eac1ad013e21140d4890f034e262c0d588a1034a285404e85d50656066c19285cf058a075413d827104ee29945b38b3f114a15c45d4824b088e1674114874d0e0a09640cb86bf171215dc28282ca845306a448781a71316069450a819b0d161aa43528ba1032e15cc2808502835b027c42281a5142a02740d383250bb2173c197877d0eee1de46258ba90496065c38d81ad2651075604f84f5058a07540d4890f034e262c0d588a1034a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24449b80a180f6330a04fc5cf064a1d2c30f874d034e069441781a91176035c34e892d1272039c05f8cf6813b198c0d281a7127a24c40a180230baa0cac39987110c523634494872b0eca187c3978d890bbe19fc3828d8512821a3c374892d004f35f497686168047175419581ab034a066c0d383250b9e06a404e809f0142048408f88bb10ae009c49f877d043a111c06581090c6e008c125818105d61d2c3b089431046209c40f856b05864d7c48487c90e8219bc283868b0be61c244a04023821218dc06581a7013e028409081ab034a047c42b8027127e111c3be882f03360c942e7810d00461bd43ff87f50ad6159c4a189390e961d3438d869c8047027c0508121023e043408480cb034e06ac0d28857004e24fc223877d013a1754195819b064a173c2f980230d7e1d943a589430ad60b0c31487ed0fde060c9af930d0e821a2c38489410bee095c49392ed1259008e2f9810d034e06ac0d28857088e08743be882f035222ec2ea85c706560c942e7831d0ede1c1c30f894104fe17d44998023014a028c2b58567128605f449c40a3821a069c0d581a510ae111c10e877d03361fc43c5801d0145008e0d381ab034a215c0d48023117502960d381ab034a215c0d488bb033617642e7810b0f461e843c587ef014a15a42b3803b126a205c49c41098212069c04f80a10242069408f85cf064a1d344a18027127e0cbc26c410d834e069441781a9117613ec283893b05322502084c0cb034e027c05081210356069408f8857004e24fc223821d0efa20bc0d488bb013a066c3458109128615ac161874110361fd428084fb0a0e24e449d89410d520a64496824b04ee09e2084c0cb034e027c05081210356069408f8857004e24fc223821d0efa20bc0d488bb03360c942e7874b0cfe042435286af0d5a250449c85e904fe141c2b3871b0fea092c1758297062904262e783250e96032c0d3809f014204840d581a5023e215c013893f043a1df40d488bb013a066c2ec832f063a24b415e82770212092c2e982eb0c460c549bc879b10561d8431d892b041e01bc3c9803b07e607cc49a8041030504260d381a5125a173c192874b0cfe06ac42b8447105e06a445d85c703360c743b9871b0d7e17a434e86a11272039c4a08567017e05143328d188197027c0508121034e069408f882f035222ec2e383250b9e0c742c685910a52149c2c7893b049624dc06587730ee21b6c36b81ad125e188c2f4872f0e9a1aac3568939125a039c05f822f19fd032e0d3809f0142047c09081a5105e0c942e780cb05860af44a1892d0e9a035e35681868197028404f8121023e06940d385910496163c49b865712560b9c31b81a9117620bc2c6893b0532250413f81ab10ae009c49f8447043a066c96b85f512660dcc0ea81e9037d009e04f80a1023e04840d281a70bb20cbc33b80270b22163c125864d126d009e04f80a10242047c06b80cb034a069c41785d9065e19dc994814f12860b0c2b587790be606ac42b81a9117602742ea832b03361fd42de87ef10361e9c3e787410d16009c499802907220cfc08489410e0a31fc3b2872a82131a2c0d281a9034e22ec2ea85cf04fe1a3408687951271009e34580d7034a069c41785d9065e19dc994814f128606ac42b81a911760cac192817908622504493827f0d1e009c496817f0219035e0d281a9034e22ec2828507126605e44a040cb8142069404f8121023e069c41785d9065e19dc994814f12860b0c3bc86370356215c0d488bb013a066c2da843f088a24dc499817b0ca205e4125892b12820bac109827f1b49028604f809d035606940cd81a7064a17642e7832f0622035c41b893110da06bc08488a304fe02842da8447087e285c507867702f619440e186370496277409982f304260b346d240a1813e0c4408488a30a0e09fc0d781a5034e035c498856d035621b404e819b0bb20cbc050824b0b221fd42de88290f1e1e9c06586770c6e1d8418784070396282c0138431137d032e04f83110212228c283819b034a069c06b89310ada06bc050824b0b2208a2050c09f06220424451850704fe06bc0d281a701ae24c42b681ab10da066c2ec832f019616f4050867703ed02860d7809f062204244518507034a069c06b89310ada066c06585bd0f4e1e3c3fa880d04fe06ac43688370bb20cbc10d8a0f04b64ca410185f3029e277437d8133042601ec3468407014228440cb8a0a84b7069406b81af013e0c4408488a30a0e069c498856d0336032c114c5bd04fe06ac0fb886c843706bc04f83110212228c28381a5034e035c498856d0336032c2de827f035621b40bd81f79016008c0e5c7a70f1e0e2a065c09f0212228c0d281a701ae24c42b68311064a173c197858d0a52149c2c78a13141e05ec50b80cb039607dc0ea874b09b204ca0eac76503a907de0d28373083a282c2fa8e1c83ab17542e384f08397141c0d281a7126220dc2e383250b9e0c743b987710d7e1b5c0d686230e5e17a43a686ad0d161aac4f686d9142202ec9ad41ad8b8e176421784e51c31032e06b81a5013e163c507817b1016163450983110212228c283827f035621b40d38931106e171c19285d90b9e0c742f980cb0ee61dc435f86d70df220341868a0b06e651e431181538f1a1d3439740cb8be6035c0d28a17013e0c4408488a30a0e) (ReplayFast.packedGroup 6 0xec067806f081210cc51a40a3858206ac0d2832f063a18a40e981e7148a21ec4f4856d019e01bc10740a180a2009c160809f0e9e027404381a5034e050c0118c3b0baa0cac0cd81a90c6e1d9430f8d890e5e177c343867f0e0a36140508d7d0dd219b43358a4311ba15b436594e505ca09c42c684fb0f9502866c282c10cc606ac0d281a90be6185405180a1148623744fd88790ada02ec37a94cd02ad028e195832504a502860d581a503520284522887b11be27f437a80bb0ffe2bf423740a18baa06942e786270d1e1a344f792f313e5009e04f809d010e198c0d281a70286008c2ea832b01421d9430f8d890146286c39786290bbe19fc4e487051b0a286434786e9004e27b2051c0a3013a028430f809f0eca06940d5886d106e021c0288023034e050c2ea832b064a173c3a6814f1afa1c1c50c85f514160424647803f01ae2832084c5d50356069c2ec80330a760f3420e839e81af17642e7803b13760fd2051c09d014206940d3814300460c942e78d7501461d3408480d71419042630f83d3137635a206bc61f019717642e780c793760fba051c023034a069c0a18d75013a028430f809f0eca021c0d5886d088e014450a856d0352234c61d85d50656066c19285d90b9e0cbc18e8a1b0e5e0b3431386870cfe28348ca870507e6149450c803b0a0e4c2a050c051034a28542b681ab10da20dc04f809d010e069c0a180230b8e17642e7831d1b021dcc3328d7d0142188c38d8d7514360b343138a0d075a0fcc204803b019d028634183250b9e054a04fc09d010e008c0d281a702860c942e781810ba61cac6c08623013e287431d80a313b9027e0d281a70286008c043809d03020c942e785d30c4601440d5832f063a0b04050856d013e21f4063820f00de033c01d803d03e62762063c1a5064a0cbc4f581d312a1027e6ba809f1b01028e6c08d75065e0c7410780a30f0a00bc44b827c81470cbc6c086651afa173c192874d0bba198c2e381a50bb210bc05183970c2a0d943528cf71abe07bc6b2824103c6271a051cd75018e35a2050cd811aea0694523809f8c7618e4396409d834a069c0a180231b1a02740438629064a0cbc04f871103de274204fc1a5013a021c3148325065e07bc4e4409d834a069c0a180231b1a173c192874b010e014461d8a45143615b438982c114a2027415081a5035621ec10e819b062a2bf40ac803d007e18d204ec1a9034a237c41f827104fe281c2b88a4e812307e40d581a507ee0282043c023034a069c0a181ab064a17642e7832f010e1d2c6c680910cee02745228a1b10f61c4c52882030c9a035c05089e8813b0cbc2ec81a50b9e0c94043874b0046069c0a18d8d01224ca433b85c7063a1cd46c2809f142a20dc386809d1439027e2e381a5063a1c44387883b148e02763b786490f19024650b8a410e22292a043c1a5034e050c0118091010e027c1018a310cae027204fc0870122069404f89e102f6279204fc0870122014401181a5034e050c19285cf0352027c30f80a301ae236c41e8a4b01961d3206bc1a50bb20cbc994864d1072053c51a40a38c3e1d940d281a7028630ec2ea832b0356066c19281a90e6615dc166872f0cfe1c146c280d70c9a283c46b887314660b9c109827f0d1e0c5405189f081af0b342bb832b035606940cd83250352236c50b887714920b9c109827f0d1e0c544fc80a395fa028a04fc0870122008c0d281a702860276a498d80810f024401181a5034e050c2e381ab064a17642e7832f0302174c33b8623142e28c4219808713ca022c0e9802f03e6274a043cd750356069c04383ad079e0f4c44b889b1ad102460288023034a069c0a183250bb2173c197831d07ee027404881810ba619dc6c086231482293431f8d7513ca0ea4107809f145102461fb81ab034a176419780d70cee4ca410180911986042443d807b13d104260d581a5064a173c3a6810900f620b40a74109906a51aa06bc3f70356069443b8a4b0e36035c4f280a18122028206bc5cf064a0694525874d107a06a446d874f034e07e43218d810197035c34e89f901ce02ec67b409d87ee008c0d281a70286171c2ec85cf065e0c74399872b013a19dc6c0877314821a0c39786231aea0ea42048a291986027e1f9802f0f090276399872b07ee008c0d281a70286175419581ab0eca187c397867f0e0a0274661820d012102760d281a70286008c6c28051187606ac04f809d10da285c03d820313b9027e0d581a510ea29041018924813b0b342bb832b034a066c19281a90b1e027404f843f0212080c46789e70a0e1a3c3f680cb13b504261668577065606940cd83250352236c52485070d1e1fb44fc80cba5b2028e12a80b902ad027e0d581a510d2080c43b409d859a0cac0d581a503360c940d482e700f621e4426827f0d1e21ac12a80b908de2bf40fd831480a3008c0d281a7028606ac2ec832f126224f4417885700a224fc33b9329029e250c3888d8d0e56080c32680a280a306940d3893d1262050c01185c70bb2173c18e809d1b02027c4a187110c4e18a46c6893512521cac3b986830e5e188c6ba83f300a20eb41fb84090f0a330a052c1f90115027e0d281a70286008c04e8d810cca35f441783250b9e1d2c3a68217128a174c31d86390c461cb46ba409d834e06940118143013a027c4a140a39256)) (q (ReplayFast.packedGroup 6 0x2d4c5ab80a5031b0bd4401939b01de0632083c5dd020d11be19f85f1026a031405a834308d211cc00180070be618dc12d83df169e27cc47d859308d62cdc0788fe501860b12235c6bf02161b6c5a98b57014a0bd4a1a876284b7096c7fd416b8166003c254816b01d51176059845c81c706a40d380e288bb522c0b8804e888b02cc2ef8de92676201c24084a90d8e168402d804f0352038a17fc1dd07be06ec21f84310bbe0bfc99d8807088a01b4110c2210159111602d84790b0a131a17fc1dd087e06f4a4681bb05fe09b4194845d06ee0e6422280ad00da16142c58b550c5a2d121efc3df1f9a090480d445d86e6187422686510ced033e0d980cf07be406a223c579098d1116270804f19d6339c65f9451199910fe26d839b06f110c62ef84e506f24cec40386070c160e6c37086dd037609ac32b85ad087a10cc019817b07d6154c26384788823177c0de81bf0c121b8436f84e3060e1dc2206c57d0e8d102e227843484b7034c7de9009048a177c12d830d8a3e403212cc259061a09fc81e9015080f090c13d43df848609247df43dd84860c4212cc25920520e7e0108fde84b30964176825906610e460de86090dc10e2e815836580423f9219ac2ed066300841724327a73a404a18ac2a504690c4e3b286de862306cc0e0942d04650c3ea0c81b2861b1784801830d20020c3c344813d1fd50c3e18690012006303c7de430d84b2400a0d0c1a11f790bce0e98ffe834317740d0834e85e34024247900285df00cc2f0936885db4e7481341fb8066177c2ee81fb0aa60f343fe85ad08690bae26d837885d315e42c083ca85cf1cd4154871685cb4e747ee42cb8906339c24c8270859300cc2f0902b091e126481493691f850b1e20e933a858b02cc7dc42c3801e03a2160c03308220f941e442bd9fbe154c7f442bba73a40da13fd2bf04fd0a8e29a83cc8543154c0bd833507990a6e2bc804e85330df41a34297a73a40d213fd469068d09f626285c9098509ee1a487590d3509e61e98fdc84ef0a9c62b4273854e4a4a138c1a9034e039c65c42678d32132412e86e70dc1096e3b281fa84b300cc0ea425787020d1a117c3eb009d08a62af8022843b0aa411a421b883a085e1bb933b079203341e642139f8e126481e41fb806607ea101c0330bba0f24205806c83f7154c0bd83eb0f9907de97085170a1e0dd20eac5dd0359074e0108fd48397038c97180ea838718f41e641af891e12447e641ad88c606861a4851b079e0f2a061c49904920d241e780c32686052c0ee806a80e30684038419d87be4cea0cdc2f704d9017e019805e832f0e4c1ee4171801e05c2096c0070259062e30f92ee831317bc22e40a58a0e02920c3c57708d5060e30f8786830300dc3c0417f80661f520bec59f053505ee311832682f31a0c96f41598d060cc20a9c33d0fed053e1808814828b00dc3c141338a2a0962086c2930339042e28682ba8213162c3e8410786920f3c1f08f33013e034e9ce9000819f06cc12182411f99031e2b285bf0ac5029613f86f881471a1c2f440a1823625c204fc033079502760f081b4813700846b740998d0a13942404091884a1eb2038c507288901a63a886ce804f00f44c14023834a069c0a1802301420c9419781ef012200ec0348023034a069c0a180270baa171c0d581a900da213c442888f10b20f3c174859300e215b416081590e161ea49cd87e50316062429c853701ae03cc22d8d81111a06043b284ec812301a401181a5034e050c0d583250bb2173c1978c8f03e6079c04883f3112e221a048c1a5034e050c0118069065e0c940f98c8f03ce06ac442888f00e21c2c42c82c10ada009c2c981a9109e0cac1d386230a721fac3d98157017202ec05e888311163dfc12a407183560c942e7874b1b1a1c444484069804606940d38143004e01a40488d75013200dc0384099879e06ac0d383250b9e0cbc18e83cb078e188c310874b1b1a10f455b81ab034e0c941978c8f03e600fc0f380d312ae1c344ad4091879e06ac0d383a707a6225c6b4806d00220774032802f0132330a034c1a5034e050c01180a1004606940d38143004e17642e78091013635d41f98069021a330a038c071198501ce6b485d50bb21d541d08072813706940d381430046026c66181d7006e06ac0d280a48137009c04cc07703ad024601181a5034e050c0138c3b03360c9419781a9013a323c0f9895311d62b44559856d0b260ba416080911aea027c385831f0a72330c3f587e70132026c3d993790fda041c0ab409f864a173c3a58d8d0e222b5a048c3ad0122075a04ec1ab034e0c941978ab6810f17ac37e861480a317ac37e8616804f008c0d281a702860144043809d013e009c051833b018e1c6c2e783250e9a053c05085d50eca0cac3838d7d03560694192832f03de219c4ea85f513960424647803f13760d146b440c78b9e0c943a68d810cca085c6be40a3834a069c0a18023013a027c01380a10146225c08540a3864a0cbc0f785cf064a1d3438d81ab034e1764063806c8143078c6af402780a2009c160809f013a021c0d281a70286008c2e3831d014236043b986830e5e188c6ba80a3019e189c06b8cc30216043601793970f09042e0d283250bb2173c19783f303e6273206bc4090759033e2e381ab034a0c942ec832f148a21ec4eb856d03e6) (q (ReplayFast.packedGroup 6 0x416a235d2eb0e5d117600c8e92888b00647854431a236104600c8f0c87cb17e4319439f8bd60e2e2ee87650b8a060a1b2cb3520b90d561be836086630fa42f84327a202006477943138042006c745430d80420bc600d8eb285df006c0108ea685db12440b742c3860a06520e1c02120a105c600385dd038505be00381d480c305bc030817084f305bc02b81718afe027a0b5c509097d034e2df85c909d500a6014816b01a60b0c1928317050205a411c85e1005a1a2413c817104da0c3a16bc5a1295105c62f0800f001a00cc344811f0bbe1394240880702e2038436142799fd60c547fd41a19fba006473f40d38472509c80182f101a640242f0803304f2003400781a084f300cc001827905850b2e0ae80e4859300cc117804f081e0f2215ec3cd0792167c2bd855e84af106c117416b82d600a20e9c25305b203920b5c16b006600c419f85f103a605a411c942704ad041e00d810682d7074c0b485e1255e05aa12cc50f25c105ae12c816a852f069c0d5806282d705ac14b82ec84af177c8008257057a072428d900b09020f94208429782d60cc213cc2d905ae0c9c164416b83a605a411c85dd006609e48158cd702d509e613c829706c90b2619182d905ae0d5213dc509098d09e601981d302d208e42ee9009198e0a8418641d384f20e2c11c81d304f63ffa161c28104a5074e0e98297847209ea0b5c2a10a3e40b20b4c0b3005902962ef83128053029401440cf854a03fc11b40a58596120c19f85df0bba17c4052800f157a033c059816b1bd211fc07582c30a1e167c0b4874d052e0bbc272845d0ac24b840fd83190b461ca214bc59f067e17c428784f1026a4b82067c0a505e2033c2418abd052e123c2348ff0852f19a47f2427984f20d94247839e84f340ac24790288427078c5f693e4819f4054247901a814b0cfc2f88259019e10c410982c90bbe0a5c1ef84450906029423f851b0466098c13c83af1fb9029619f85f1019e0964218821307be111405a80a488d30a9462b444786360ca40e694e084b3096481584991f85111682584991f9d10462ef81bd037e073430492e70dbd0296052829687cb177c2ee86db0e621c9c16a92e487230c1c36f432780d6115403142c9819e0cfc2f882cb0bba00cc164843f05ca08bc04f83c90a7a103c027422f87ca08ba172c41b0d810b2616482598036096215dc1bf281606ea052c23304c6029411a4297a03612647df42599ce612647434213a01212647de40cf835e084a014c2590052033c007844509ca02cc2f0800f001a00cc069832705ca0a5ca2882ba83d30bdc0f44335862e0c8c190826d024307440de411f8bbe0cd2050c391014224b408f89f681430484050439192d62cfc08e89ec866b136c363847c819f00a412c833f0be210c406790091f7a3fec7ea900b048a507217fcfd50583006473b40cf87be0cfc1a483cf019e06d40e082fe80530964160802886670a9417ad3e1046d0bce152929285830bbc19a42bda512400212dc3d30719095e7f59001201a0f4c4574203879a1ff41994029805209620fdd2e5056207a617c81be8237177410581bf0606198208ac5bf0b82131a085c7650e4d03de59e89ed01e623d2062c5a5032502967eb82a51fa500a619f85f10052031405283df067e177408a825700660d241e783c916ca027c2d084350a7a064c2e884c713e607a407e8b4c814b080c05285d50ba20f7c2ef81e904ba042c23e84810a2607ec2e085c908b60fec2aa87470326046c08a80fd01ee234208dc9f511fa046c5ac410b800e000ca2b81bd037e073c1058349015a01341e7806505ba019a052c3df067e177c0858007014a0cd2101c5df072209740f4c3df046609ec80d410b88fa111c24040a58bba029417484c6814b177c2ee84790a7a152416040298bbe02942e485d10b821374284850f05e60f7c47d8029086a080c23f8257021607a459b420387be17740038473079a095a0fdc2bb05ca098c19341e988b6154c2aa840d06862d544f9811b81e23f9439a82bc80530294284850f05e60f7c28585d1067e00a42f8410b8bbe11fc1ef83c313e6154c2aa81e9081a2d5c5aa810b04da0c8415a816f167625bc387811b1ff1042e18b831b03de05bc95d8202805323ec5a09457015a22640148e7d020f008473a40a5867e029408381fb07be042c27885bf0b8616a42d384c716ae2d2c31c863f16a2529458241fba0123ef47fd82450d361cd49ce900d03f64002083c0a5067e17c4062810709e217742d485a70cb218140de4257a73a09ec81a410784ba0f7c2ee84f105ea167c2d383cd08d503167ff82571ced029619f85f10be6041c12d82f307be029406285e10bbe177409a81bd037e1a9c0e68307041d063608888fa822b09ec7f240c5966e04d420880c503f6526447d82e506860452085c27b208902961ef84e30d7e177c2ee83c30f3a042c36d82f5014a172c0c2843507920cd2052c33f098e27cc47d8b5316ae02942ce818c84b70cfc2f885f30c6e096c1ef8469061d0b062a982c1081a013c5aa8ce70e6a33ba234c3df067e177412e83c30f3a0bd423484c705d211ae119832688d31b6c4f988fb16ae167423542f580660cd2083c33f0be217cc05a847308d204d41a180c508de041c1ef8b4f13e623ec17a8411166e07ec07882e485eb164c35f810b0db6) (ReplayFast.packedGroup 6 0xec41b78ab0880f018432684070b791936a4484690c93416405890cc8b7b192405884690b79192682e85eb20c118fe82880b321c518ee05a80b120f518a683e80b1229518768278119016a16da309c48f02791836010911c838b071437b4601a83616ca2fcd1c30bd646fa2fbd17d0bd645ea061d0b30bd642c2033c5ef2285018606181c300c2019c05980b5018600842fac59720a251ec862406180c2030c0e1c02121b5018603380b3016a030c03080211ea6414486282a50bea070c87245f58bd64a3c87445b5a39a17ac8e440c380c20084061859a80cf019c26c40c387ba008403080c31eaa43ec2f585ef21ee070c87740c38042030c2da80b5016617142f082a5051116d6061802100ce16e2061c02100ce17d40f085b5016606d412090610bd6030a2dac1c30b6917d601080610bea02d42348f508beb018403380211eb9178682a85ef20c1171686a85ef219116f686a85eb21a116e689685ef220916de82d80b1219d16d689685eb225116762d7819480cf1674010806721b51676010806700c2166e9e78f548b2f43742b6c5ef21d114963b287308a3f0f841a2436d83c20f841f2436589220bbe1a3836d08c1030e1f0836480cf147c17780c30042019c058856d2189019e010852520a200b486e85ed0042018400381f100ce17c22b6c2a52741019e2ee90e9048a124c0f38067069d14962f790dc8a3f0bbc0618021038643942f5851f06af0f841a443318bd641f2177c0c300c200847a9422183f24c8a061c021044202c417785eb0bda11a406142ef80420bbc0f1846925824352177c0610bde11a47a890d103864322110d3cf04410b9e9e594b08443008403082f11e89070e1f08b3482b7046405b40c3a192101c86a4067954e146c1ab83ca80c301842f785ed0185018603080670a2d0186033815b016a02cc0308021219251ec82a40c3803e030a0adc06705de5212061c3690662030a033c0670a450186030830c80cf01841b4801f01860f3c03380b501660c34110815b0385088600d802108d23a8204fc02121f50216042822080cf0bbc26c40618bd6019c04f82e700c20f3c292859b2349149603382e700c20f3c04f8524881715641e642e7813e0bbc8d185eb05de47241b4801f0b6a030a04fc0670b3a0b9c059809f08160bc42cc440ba0aa0064748409f8b6a018605983690bba001c04f83c9018601842a4806f08150b9e2ce82ef00160b9c8f482f1212e1a242cb42e785de15b417385b5879e2cd22d9c2410365168e2ef86ff0db916762f5802100363aba033c5eb06d2007c06183cf00ce18042cdcb3528cd1666877857180323b82291c01b0a45019e2cc85dd000e0da400f8513084a0f3406183cf0b36019c2a98b350ae1019e0338369003e030c2cc83cf05de2cd48f4406786d2007c28980c30b32166c2ee8007084a0f341e7859d0aa602cc59a80668b3b166c1e782ef166a165a2cdc2ef016a13622ccc369003e144c2f58599004243da2ccc42505de17ac2ee8007079a16642cd855304ee11a48c3459b88d246022ccc0b50ab209dc934459788d245aa2cac6e70e5e1b8491e4593852a164628d93850d35162e1fb94928ae315c48f791550ae7078c06c457184ee11a48b6456d803e041a2b5d16d054a47ba178c241284d0bbe1788369003e030c1f482ee8acb06fc14181ba8ac708ac10e4537a21617b489942f186d2007c1784535854a0762295c269037d0e062ee85cc85e3030c17885eb079e0d141c0837f00423aba178c2f101860f3c00d852b080e00847594407891e101a295d2a51dd90bc606183cf05e214962f5834507020dfc76b42f180363b6c247846109a63a8a0b8c48f02e1030e28982f105ce030a033c01b1dc23af474880671e010b9e2f580070bba0f2426c80b300c20214053821d837606fc14181d081870bc428980c30036177404f851b0bc20b9c10e80b30d1214d4773421d800e17741e48425013e146c173852b0826018404280a70cf2149478e821d1dd9149601685dd013e146c173852b000e14947738eeb1dd23a3c0bd8249081a3bc439a866516bd14ae00385ed1dee3b8477e80b502f64a4c75e82a91e01148e0108ea48187148c00d85e1018614ac05986890a6b3c741798ec28a57001c2ee83c900c202142928f1d043b3a6c05a817b04823b1c10e8f288a4b090ca02823281873b9c77680b301863a3a291c5dd013e146c00d82e7800e3b6c76a8ecd016a05ec75c82e71dbd0bc628980070bba0f2421283f7013e146c17885eb0bde148c292801b1df2148477d4529a7924c8a292c36d08c9148e17885130bd6006c00385dd07920fdc21280211d5e0dfc2908eb085e3144c00385dd07921094178801b000e17741e483f7013e146c01080031d62118c2418ea70bda0d841be8eaf0a434c8c9e4945885e3177404f851b00424ad4178451f891e43a2289c10704f10f961f2834484f33f6c00c8e7c815b000c003809f0792018422780ad02e60c8c097827880cf090410e40618006001c289806700ca0b740304517804243ba289c003000e027c097806483eb12440fa45078032415a282c491068d0d561e783548a03006c75544fb8b7e172c21744f5a226006478244f3a20a006477b44e387fa3b0a26cc01b00423ab2061c003000e030a262c249284d130e08088e489530084897446f8042)))) (q (q (ReplayFast.packedGroup 6 0x177419f819d03b207f40b8841f003a332c66780291ff6054480c41fd8bba001c6ee801d0546406a0ecd16102e2107c00e8fec82df177400385eb2402375400e82a3202d030e056861d0d4619ac0b7885f03fa0f5c06190791a1234340f181b1036a07640eb8019042209d4123829f0f8907f619f85dd033a107c352801d0d3e3f2c7de8cb7197605460f183e11eea011ca588151036a00640ff81fd04ea1f12352c01d1f7505be056861d0d461774003848f1a3a05bc859466b82320f5c2e2866b02e11a8e2ee80070d1617ac0618d1502df0074151816e8c3b01842ee861d23f2123c0d691f0805300a479a469f80523cb233cc0191dc919be00c8e788cd7107c00e8fbe8c3b01842f591f4875702c484440ad815a303c1d5456380323b1a265c0191d350eae05683d30cd6132c335861d0ac619bc05685f307a600747f58227229a526c1d5947f0a5a511c8a9466f816202b4335861d0be60f4c00e8fbd044e41fca4d83ab28fe14b4a2390848ac702b4336861c844f0dec215820d08ee4fcc2b182268cdb0f4c1f2466b8c3a02b41e9940900c20f94067461d815a0f4ca0380ad2822500430e44cb8a5e0eaa0b7cfcd0bd63f22067d07701624512056c5dd000e02b424780cf06920f3c3d8851b079601841c384cb251e0a9c92240cf82de02b4247827f00c24284058916f019e1182326c0610bf300647814257879a095c1e545f78dd21354366416f815a123c0b745a380323c1a290c0191d0514160a282a2815b018405682ed0a0a0e1c8d7450585e202b21c3c491070e1412160c01d0581133e85080b122dd06b600381ac873f007480040ad866602b215ec5dd000e107410d933b0bb2171c2ea82bd073e13b21a0c4830cca51642ff81b306821b9c11c84cf0c5d046e2ee8007041a1094196811b012614762d88194899f1ccc35b448b8712071ca2c43db87c207aca4d41af80323b6a0cec003000e107410d83c90b9e176443283f4815b06bc056819d04e3451c0589078833b04bc05883fd1d8104be1fe8e94815b0cfc2f985f108b601842ef8007015a04bc8a2819d229a1994138851b08ca132426a8379267645441be83f70bfa1904373874f0db909c633285dd079a0fdc20f88471fd504be03085dd000e02c483b8cfb043641fc332812f0a3615142a884650992135499d880721060fdc02786410e9e168a097c6650bba0f341fb841f108e3ef2056c0ad025e09c42fb851b08ca0cc6264837926760df41fb852084e3116c2f9819d0bba0f941e7869f003a17e20cec5dd000e107410d819d2676171c2ea851c838b1774003864c833b1774003841d04364cec2ec8d8907160af2097c061000e35b46b885f70a3604bc8ba866503aa1214245846509aa133c1f283db06821fd4a2c85fd101a0712097c5dd000e0f941e783c9084a007428940ad867e17cc2f8845b016204bc19885f70ab215142a880ad064a0cac0a28251003a09c2056c51b0bbe17740ce866508ca132426a83792676201c1be83f7083e0ecc027834528b2190428a83e1038e1d3c05686dd1cdd067628d846509aa177c2ee8007043642f40ce840f009e137c37f85a30c031b8421ec303087904be05880610006001c2fb812f07ca0f3c1f08f4b00d607746d68e928bef177400383cb079e0f960f183e4835f01842ee80070bee18042f581af1b0a45dc00e82a31fed06be2f580610bba001c05890a91a3a075400e82a3035d19a61cd864f89be0de2300c0610bba001c3008d7d22e600741518ff28c9b0ba4437460180c2177400380b1214a345400e82a31f910cc62ee800705d21b1c25f42a38d3e107c15141c38c9e414a030c0610662070a030c601004201842f783310c9a131487d40618c0217bc0108061066219a41b790f28cd30cc487d864f098a414a327c0b1218d184e14387088c030cc401090ef0c9e18043348613066215d432646698662504432bd0f5016a431a327c60107a60cc487d85eb166a43da326d0f50166414a300c33100c243ca2fac0b5016641a22e2d08d0bd6423a2c9d1610bd645721ebd1590162422a198c59307ae0cc4010863f0172195408c85f48b7351ec2cb459387ae0184010859306de43822c9c02107ae018487083d70662165c86280b120a20d3c265852d21d9132e12284930bbe17741a78593251d127605a910487ff180411943f9a20a02cc82a43d787ba0bc4010833100c216e432685ef2246171429783b1075e118c1fc83ff07ae2ac4265849d260e353c6a987ec8c9b0cc401085b90c9a018488190c90a5e0ec41d7846307f20ffc1eb8ab1099612749838d371a661fb22f0d3e727d516e62f080b30b7117162e2864d816217822fccfcb01623fd2203d095016245a2198c3310042101c030948921c10cc632682a506624a3c010840721ca17ac8744331880e0084326833100c24384309863e8663193420380610bf25024198464d8042101c030864f0c9a12649ce90e08c9b193c01084070c9a0dfc2828655a18a02d4871464d8c9e008420380610bf2193405a8c0f21c5193e010840700c216dc32494890c9d1936326914a8b6b46f405a9146866316d405983312101193ea08861d8c3a02c4314864d8bd6453a30ec6290bd642022fbc5f70162030a203c2f1080e008423485b78c3a02cc2db45bda0ba02c4868440785e20084203436f8a5e) (ReplayFast.packedGroup 6 0x43dc30080870dce1a5487d47b38f660d9407d47b381fe067413b90de853f09ac10481be81ff008407f819d053d03fe07d849101fe118207dc7b301f61edc39dc01b0e751ede01087b3833a03ec3d880191d7e02c474946778c3608b433b40ff81fe52ba3d8d0cb0162415a3d4d173016242923d3d179016242aa3d2d177016242a23d0c01b1dbd03ee3d080fb066643fa3d0c02101f6067419991fc81f703ec19987a10f47500486d47a189a62f223cfc1dd01b103ee0ce833301f643c23cecee3003243c23cdc2a925591e5e00c8ef08f2b16a43b5479388b20e923c7c0171e351e3618487728f1700647444787803a4032214c00b08511e0e20d933a8f030064764455d8aba008a388c67d0e21063605c8101031911d623a8d788ef305dc092473f8e861aea35cc5e30d721cfc264940e8eef14b49fc939084530c742e78325056a08a23bac0171d6d1d8e15382f48e8312440d6471b8b521dc2388c6fd0e7e1ad42c184be8e1f0aac61040fb8a620aac5e480fb02491c3620f933a8ddb039c679419da8020672213c26309aa08cc11c94370d9a120c21346b98bc61bf4988871b0d69180630086dc810f1bf4043861b045a0f422dec42b27e6089c15cc2b90c220dda213c6e70d710a8e86b80b120c509c600e90e6833b109c1c3819d05461bb421382710e1a436c388919d0b7a3fea0cec6ed04e20cfc0ce8333232d0a8e1388007028a0a8c31186ed084e107c99d84c90e1a2f248ce470d86661bb6014842704e20cfc005869f0dda1d8c153870d0c461d042f4870f0cfe135413186cd286e214411986910162453a3b1c2f50dd90676310819c82e716140b947619ce60074745475f8b96170c228855f078d1d76a3f94468eb3077429a475780323c5a370c01918d910a630f933084e310a4370942504e11d5605891528e8f19f439f4429884e502421447418c464bba39fc6fd0d711cf60b281728e773a2c0588ea08e73417c05890d28e6f45fc05890b48e2f02c474a47118052002c31185e90cfe1a0c8cc919b091e50da387d1510162420a386d15301624212383d07f01624532379c6fd0db91bb68a080b120e51b861c3842688eb02c4688442788ea109c87146cb803a337a356c3990ced16d6117804f0a8a0f1a23ac341084f109c31f84270166006474644278052109c2da84750d5a439a23ac00b083a188423a933a8d5b109c35646c580323c92356c0191db116d636586550d9602d400c8eb888eb11d42f444278db2002c01485b501461bcc21345b58d9602d42da865700323aea2dac6cb0b6a0f4c05a80290caa1b84356826326de08cc8a78239273a0d14340848306fa1b1435c837922a61b9c26486c88dc31394376443d8dc21b7421e933a8d970ccc36546fb85fa1dca32fc58707e90ae6215820d0cbe11da146c6bb0d660a3415c415b8c46056a37cc01d20051bdea1281d983b2447237ac119017202da10dc62104351bce00580290d0a13942f4837926760df41df939308f11bb69f78378857b139415e46eb83f20df46dc81ba8dd343f4371c0191ddd1b6686d86d780323b32369c67921e51b2ea129190884f1b2c1998655084e1b3e13194ae8147188c05146cb86661ab2362c1c90b6a51dc87046c389ca02da356d1cf016a4542213d153016a4742014c061084e00a4356905721e202c435490ca8d83005c75446afa22602cc82b46ad8d5a0184014842705e243c2356c0610052109c86f46ab848a46da354c46921bd1a9e00b8ee4884f500421346a38c3a3f52336c0171d55109e213802921b516f61008b24884f1a8c01483330cda109c2de85eb07ba1a9686a80b120c1109e3518029066619b42ee8007067e0f941e783d30c9202b40ce83c907ee1a940588fb9084e417a352cfd3084e434a351c029066619b434fd05101624312336c2f1070e0ccc01486548cd713941bc427f891e09fa326c46921c1187600b8ea28757428c0589170857b0af499d4029875602d4a0080610052164e8a28333231d04ce1bc81330dc100a6a12801d0756500403085dd000e00a42c9918f0a0a3fea2c9c0b5280201842c985c5866645122c9c0b52802177400385050a530ccc7f54029a80200a42da842986664642213c20126450f5e1c0838b28f90eaea0080290683006476a42ed83c636b474042c9a7be516215ec3f727a10a7e00c8ee284eb013c07084a708f1095e0e385b2848f0a0412842118f661f720ffc429082e013a0fec4e708524cea0ecc0191e1d075699d88070bbe106c43f41718afa15720b7c4e7084e4cea061c559079500a60148c0f02de030c326416f870e00a2061c2ed005102b62ee80070a0900a6056802901860f4c83980b1280e4502014c0290cda030a08dc3ab22ad030e05685dd000e046c06191910a0a00747fd40c38236030c058833f005217cc2f8816f015a19e20b7c0ad08b60af42ee80070a0a05c400e8ccd042e0fdc294816e82e3007480c411b81860cfc01485f30be202b4030918f23e202b403081e3003a404408d93e30375046e03080b10be6046c8fb81c102df001c1a081d482b7095c2a785430591030e06180ad02de116c0ad416f87ae33fc2ee8007003a0a8c7df415187ee4c8a061c0ad00c24222014c0ad00520f4c06180b1280e50442c940c3805202b4a0885c4805302b430e80c3016202b40b78679015a)) (q (ReplayFast.packedGroup 6 0x846e5403b81ae03c401d8d6881e3035c3ad8dfb0f3e03c23adc0d7007700ec192832f03e60f840f38ab281e3032c0d281a903ce08dc4e480f111d10fc605a83f10052371c6b484691b2d0fc600387e7064a0c74159802308e61e24340833d01960cbc2f48621077e07cc3c2933b062b083c18a80770042335a18ac0cb00423282071c0211c29035e15282a71b1903460d581a7113e00fc4c340cb8fd632fc3f78d3f01960f3c0d581a70fa201b41ec8c8a81971f8c06587ef1a7d032e0718d510356069c2ec85cf074e1f4418a80d100da032c30f83ef00220a5c01780d681a31d6c3ea8315074e1f440718d51035606942ec85cf197e035c30f89bb07e203423adc75b2852008a3adc1ab034a0c9418e82b1075a00d43ad47d583ce322a18ac325063a50a43ea40e381c608e469787f5062a349a3fac7f501c61fac65f8d2f0162201414a8d9a8fdf05143f747f58d160cac071832504a90dc605983708ddb06940d380390fea0502071c8031a6a1bb41a488031a6a0f8407146ed900634d40d381a90906126437640e399161a2c40180e319e634d424c81ab034e1f4495d806c90071fac65f8803191600440178864900b06940d388049007200c67994c11a55201601a813e9007069c192831d0352004c0739325090612b46a184630a361f1a071c5d5034e173c0d480e7001e12f405980e286a717542ec800308fa0d4c1d248018d421c223ffc01d19991fde0438dd080f3102496d4077835606940d38079112a01dc54b803d12c901de03b807b14451fd62aa85590fc90e862ea85d906d20e82392c94f117a02fc4aa43a187421c92055c03501551e6e2aa879a8fe718843f34371834e06a4256837086b30d6423f479b8a36154c00d8c5d18aa31343cd8c7e870b08a41b283848fe30e5c97d47e5845206940d38325063a15741598039027d08a62e3822880ff4a6466d4079835606943f280790fe2010c433807f11011fc60d581a5034e216c03f885680f306940d3804100f200fc49447e58fe200fc3f247f18356069c444804310c11fbe62c801b1a751fb600c8d3a81af035c69f47eb802e31623f3c2b7015615723f2c1a5034e259c03b8936856f171c19285cf063a0ada2aec5c7064a173c18e82b30ab6008a1c2c5c7064a173c18e855c815706940d38325063a02d40558384856f0adc2b080228f1306ac0d380070f111b863708d3e8abb0ac42ae47e398b2005c65f47e18032318a3efc5d90b9e0fba085c68302151dfe3bf87dd802e007462c47db98fe00646ac47c9810e1f223ebc19d00191f5615980228fa30c9419781ee8f9f171c0d581a50bb2022c046820d085d035e6a580d7197d1f26702801b18e11f1e1588022897312cc1c187b5009d12ce25984b9009d1f162d384ec8f8706f410f81be8f8308ac05747bf85560a9c8a047bd8a12160c02747bb806200cc2b0453986764db216ec7ed0fce14e20f6c2dd03d9015e02b83f4850b129c3d44259850a09623dccf190032449a3dbc7b70a5e14c491147b7a45614cc91046518ca2454c8a4852d228d194698085330a6246f2130c26109a646e2101c2e904051136226865129490ece2bd83b30ac11ece80490e902ee453a3d8d3270abd13be96984ee8b3b022c2ce808e8f531a0423f42038a12080a085c61f02151e9e2bc85090b3e013a3d1c7a3263d1e963fe934107991e8e1b380cd08fd1d7e2d3843288bf4c7c1b1850908bd1d2e1cc8da70c29169609f85a5028d1d060b080e48e770fa41b147398ffa16241fa45b5806216d213ac68704e91b9e225875e83ab07541fd46b98006532a051c33b0145127624e90c88543188c15040f58bd603d20c4c6810311030e01c80c2827b00e409e46a98e961ada34ac15d027d19362418abc8bf315649c54505867249e2267c033043505c60b88728884f0f547d1440b89da0f962e183d686ff51bc8dc40f981f208da185c33b0c460c2a1b7c25d25090d96311833b25dd06b619d93a481f700dc28240f58cfa03d2043c36f01f60dfc1f280870922303c5cd9124810f00a40058087031603ec0d6837f07ca0d94324825b0e710f960ce81ad01f61ec41bf8c0f22210dfe35c836f835a03ec0ce873b0f6106b60d680fb0f4506b607d81ad010e0dfc311836f0c990dfe0d683e508d203ec043802900160dfc99890e887cb11a407d80870052002c97790ea86ff13449de41ad833a1aa407dc02101f5030e31180c2827b188c20540fb833a04f40d680fb23e2303c08d40fb81f606b40ce8c0f0bf103ee0ce813d01f6033c0ce813d0f4e021c01484270d2903ee0ce813d019e067409e8029010e06b426780fb07a6078c1f287a927ca504412e87a506fe08ca0d6c1ad027a067408d86b9810e188c3a041ad810e188c3a080870c4604f40ce8029035a123c3d2867f01f61e9c26a8263276251ba34ac13d033a1e9ca2887a4827b008409e437f84721ae209ec087027a188c0ce801928123c0a09ec02106fe021c0ce8029001604f4247933123f104f60058029010e4bbca1b819d027a06b4921437f88d206741bf94772371109e33f842686ff021c01480fb80164bba043c08701f6067488d80ff80363ada07dc021010e06742084087833a03fc3d990f101f612440148007181e43cc3a085e30c42118423184c909a2146c1a4834721fa0f3c1be837f078e) (q (ReplayFast.packedGroup 6 0x51601187a68263008c2da41298046085a093c02304e9048e01181fe8243008c0e241058046056a081c02303a903e601182a081e3008c11740ef8046133a071c0230435038601184b080bf008c02f40cd8046033206ac0230449034601181968057008c01540cb8046049a064c02301c102fe01180d48157008c064409180464d02027c023009d0136011804c80c7008c99d85a1100e11f408f829a807700dc0484027806a0644a434023804e069c0d5803b004600c400887d100c500ee01180ab0075010e19b85ef14d900ee02183cf019606ac0d280190efe02341fb80bf030200ea05fc3ad18d902ae01a877e8087032c00c8c630196006401181a5034e010c0a182950fa2313407c80be8087146c01d80430efe008c01a80cb0356069400c808d07ee0ec46364023804600ea052c52f253100fe3438478804700fc01385d50b8e0c9418e80a500220ac401180ab01c60e5ca1884ed02fa11c42a980d12855038e195832f03a20c7401f94e081a3009c2ec85cf0bba50ea055c31d014a000401f80270b8e1764197876f056e02ac3f9841d0cb2510499440a5864a0c743e3831d007e0cac136832f014a0482055c31d007e0514195826d065e083c0df40a5804e50c40be87f080ef100460840418bba1d9405281b70cb500fe0208027007e17b4195832f03a24fcc3bf4041804e00fc2f685d5065617bc38485df0d7e171c0d581a7064a173c18e80410e1608a415a877106e2008c36e856109ca14ec03b879b015501de195832f03a2176499480cb0352318c6c88dd51bb233fc0e386650985010619785d9004e17b499483250b9e17bc3a685d506561c241298077037a0974068804118c636446ea8dd9038e199452f8a8b0d1e2a22068c32f0bb2009c2f69329064a173c2f7874d0baa0cac38480cb034e06a46db8e471c7a31e433281c711ca25345458a8902060414409404181964f6402040ab9c1e36746e58e0918d2026e121807f838e06ca03bc0270bda0cac19781d080e7000c1ac403f804e0cdc1c286850bd2032c0d581a7064a0cbc18e82b1004600fc29d83b90c420efc0f980d10f5e0c5201fc0270fa201cc008803f052d01ce0138337056e062c1c2868500e6000403b84e528620d4c1bc40778bb20c9418e82b100461fec3e8851b0b8e0cbc21787cf041e0e8403b807e80e7009c19b8385064a0c7415880230d0a17a415b85d90ff61c842ea832b06c60d9ca38813126221c241cb803a804f01cc0134043828a1dfa020c01918bd00fe017877e804f1f7c01380cb0356069c0d487d100da026c64e80ef01e2010401f8043109d01060d581a7035203c445e80411095026e01381ab034e01b405f8c9c804f032c00e80270156030c06580e31986051404d40e381560ccc01d8145199902fe07180be81e3069c0d488c5035606a4475803d10a5038e0d581a5034e038c49a803d10e1038e0d581a5034e010c020885681571b840d581a70fa201b40658019189a0f540f380aa81af00dc33a40d1806e1e1205fc1ab034a069c4e68929007e219a055c0cb034a06a409440738efe051401dc0cb00421fb463440278baa0cac19285cf063a0acc01d80f101c60954263802700e602ac0d381a901ae03446c28d1d029a261c46080bf12d5034606b80d10d9633da068c1a70246348c0a68499130d02ae0d38df51ad2340c12280d7029a25aa039c02701e206ac0d38073193a1d646b44073804e0adc01d85d50b9e038c263832506560954078831d056603440558037028a01cc1f88cac80e706ac0d3806d00ca077403980d90fb503460d581a719ee321c691879f00d902ae06581ab034e0e8403681dd00321f6c06c8c5c804f00ec2ea85cf01c6131c192832b04aa03c406887e5063a0acc01185c7034a069c09f86ed01561eec0138c87195a32741f8c7791965038e07880d10fca0c9418e82b30046171c0d281a70b9e038c09f86ed01561eec01383a081c703c4192831d05660adc07183f11966323c153875b00450fc60d581a700661d4a071c0f1056e0c9418e82b30196035c38c801d024633bc0a280e28247032c011851b03520364091812501de010c48640d180760c9418e82b300460cac3c483f1016602d4239846d04aa11d425e8ddd1bc632646b28cff09320aac0688b8e897b032c0d281a901ae12f407b8d1d048633ea25ec0230a36032c0d281a901ae03dc1228d85255a32b223ac32506560fc40598255063a0acc0118473016a032c0d281a91b8e37d468180d7048a03da1f8c325063a0acc2ea832b0b9e08a425e83f1023202c412a84751bea37ec6f68d03054e124c2ae4475810e38c471b84750ef30a9c365c4990abb091459d403b80761f942ae80cb0d9605143e480211bcd1b2e06586cb003a334a365c0cb010e1b2a1f8c7f71b8d00ee192831d0566008c06585c7034a069c2e783f1007604fc37680ab0f760e843ff80278fa2032c013801d19dd009e0d581a7054e1f746698cdb07aa2acc013889c8743032c00e8c8280770c9418e82b3056e00ec07880cb01ae0e8400c8c5c874306ac0d383a1193a1d663ac806c8743032c0d581a70ef232cc019806518fe0e8470a801d028a33ba3bcc0230356069c06c81dd00da1d6e0ed81f90a36032c0d581a50ef2320c01b808a81e31f84065403b856e0c9418e82b3019600ec00e8ccd028a) (ReplayFast.packedGroup 6 0x2143ea80b50bd600a400c87db1d7906367fe80ad234102163e885eb005201842ef87d704ba098c3ee87df233e46a48d581bd037e182430586df06ee02140c6824520ea1e1405893f5061246840c08c94831b00a43ef87d10fae0974030919f037a182c13191ab0cd217ac76787dd031a4fd43e491a0831b46a48a187850162124c016827d03191f7e3eb825d0d791f763e885eb0052489c1ee91a28faf1f442f580290faa1f5c9ec92268faf00a43e887d50fae02c42f593d927d6426a3ebc0190fad1f6e1798efc8faf1f5c014801d1cf51f5e3eb8029015a3af46198ef48faf00a40308ef28fab00a4a24417182de1d940b881fe8fa300a488380191df11f3e00e901e8f9300a4030919f015a1f2401490dc8f9300a464a478d86ee1774003933b079a03341e44677a12a09048d046158cee18523a9c53d009d1d3618081948e8f3cec0f090028b9f081413585ce8e2317ac3884725816a1d321f8c51507e102ee05d8724804f170c013417d801e05f20c3c2cd030d05ae288816a8c2f17ac30b46f3801e1d4a24cc67d0de50e8625583a088bf1a1c22f43598bda1262192c57b06490a4614883588e77004439d43b38b420eca141c5eb0e8d02f614180bc8a771a1429d44cf8af6133a0adc0b502b50cbe288832e8b6316c43c647c78dfa19f42f586b305b61d1a30bc1cf0e02185a3e2c33725651eee00181f289d7000c0038093011a1f143dd9480828b13ac0a240d38dca1b7c06984eb0b56143402747c5800e194ca4347c188aa52023c2d0750162450a02ac45507e60fbc02a931e8a1f078c3c241978b4e16a433040e9809e065c28780e88f7b142c22c804e8d57137c02743bb8d5647e41dd918e871b0f841c64297854a076a0c3c1870aee0a5a3ddc45506c508be11782028d571aac120824321511aae355907683cb03240f247a79e7a0f8481046fb8b521bea3d2d07b216e071c74b47a3a03a021c817479f8af61684981479b8b42150c207804e8a9b1b2c2a6804e84d709ac134804c8f13188c2a983c48f0b079c79941a78006069c1bc477f89ca106c16b83788ef300dc071476f87b2526a3adc20129dd18be332862e8843170c31084208eb30ce43eb475382ba4c4a3a6c55500722d941e385e30836103c23f848105f614242c2804e8e871d0c1f9474181a20d9a0f9c39703e50b0e04682c3011d0c160038001038b17bc0e24199860a0662117c1c7045d169687490db048a41422afc3c5079200e42af4009801600242d244218842173238ec52323e513ae2e185d109d50d4e38e83528e470f8c027471f878a051499d471989561ea2376c40f28851b8601b80f88d97120423f86ad89c219d6252804e86071cd4181466b87ce0f8c20d80d10c9e013a1dbc0070bbe11f4270847f023e0edc29e865b8726013a329c44b08b2023231ac413079107ce2f6837906ee07cc2f681a68bb30de43e2837680e717bc255868106be01cc98f444f8aaa11ea215c581009d0216227808485734fcc21582b88bab2c9477845cf853e1f0c026430382ee286a105c20b065a0c0c0df45c78d0e0cf496e45b5a192158600c8ebc8abb0074881417fa676510c0bf410d808650ac08643b780020d841db83768a77000c292c4e50a3b120423e933b100e16842bc86c7009d14662f1933b0dca16b417e86530e4504160198104899f1684224804e898f186c3568616834f169c0d344c3872e19aa25ec03301f112e631189ba89670f840f38634893350c4a2083970b4e1262076c14902820b4c07644b183c2075a257c04f034a1d0224cc01306c64c7c22481a488eb150c38f804f08ae19620e9c6230cfe22d2074c1d301d10bee0a082fb028d11ce32e83070cb111c6191832904a5056e2ef855502b61202236c4af2931056e2ef85dd0aaa00e40ad847e80c7177c031848088bf154c23f43098612147221ac22d05060132217c7650c3e196a13ac62304e90fc62e8850d06f210d2107c3170646083a1dcc5a108650e862f7868128950c1e183876e849b12941ce824d0b9216fc1b983a128961a1427843a1894a09341ce83730b9617242f683a2873b0d841af80030bbe11fa126c47908f6177c1264385878a0f1c2ee800106cd0e0620e9443094a127c02784e1058d08962f692a70f220a44a17943081ab089407140c18a16013a05ec2f701a902ee05d88e7017a2a9a05dc0c1017623b21b8c1e303ce3da21acc60910010d4e2ee938e85270a4c28c92e0865f1604228804e82d71604997834b08a2013c270816a8657078c0f38f78864b112499042f9859e0be4026431d87020d9a0bfd2b9028a05fa18ac44f0f810b5e28a844b009d0ade273933a856b3b6477582431e450ac687e90eb048644ea150c8512346473424c907a85370a941539152852f2cbc0ab42758a860f2a12ad0b304824812117c22f04820924908422fa172090c8464229a122090c86040238166004c2568022844b002496e421b82820b4c159420384063b3476d82451d19085e7608ed31e2a0bcc772420384063bb41248e8e8407090c1208e9a83ff1a0c30f852483e711241ce836283ab11f416b8480838b1a042558022836f188c07d4023804611f20d5c007011d060e2258457030506a62a1804e8047008c3d141a78046117a0d2c0230965065e01187bc82fb008c25c415b8046080a0a6c0230f49))))) (q (q (q (ReplayFast.packedGroup 6 0x1e412980850bde17b42ef91d50cca043412e8269015a1c2423284c92676162c36e40ad810a01e42f685ef23aa177c2ee8007046e0a5405694af23c102b628d86650e5e1cc4399874f0c5e19041e783a90796470a03ec08500b601e42f785ed0bbe1774080807d23be098c03482372762478203ec0790bda021402d8101015a01f2080c4c909aa4cec8eb83f7044207ea056c08500b601e42f6825d04c606f48eb81c1032e199419886910bfd01f6042805b00f217b49f4807d23ae36f46df9083032e199419880b1047e08ec3488693046e123424391510c6218bc14e84650bfe17f4293821508821f2a03ed4370d9a1a44119405b810a01f402d91db04c6040400e80ac8203021403c85ef23b202cc9b7907e80b701e42f7808523b217b40a885df04a6016c8e580b302d2139483f8379100e09141a683511db2044423c81010192103447c88ff0c4e240202dc07d0232116c05b808500b630cc8e0407d80f217bc04291d90bda474c2ef8707229a02d48e585f723b64dbc12e81bd00fa04ca056c0852396401c61980ad2381070e39a89d6810b070c04280610f3909f69a191f88387070c13e808505923aec0588e8e8593070c04280790bde131477641c384fa0214164801903850b260f1808500f217bc2f683fd26864842147c017051d09f60f1827d010a01e42f782c91dda4d0c74742c98032021403c85ed07fa43da14bc22b0b3909f604280790bda518c04280b300f209f414780ad023217bc1fe821718663b9a147c66f1fad0a06140828f15c61a4c57f428f8d221a3c5724281955a2aac3468aa684fb021403c85ed003a43dc1fe8ea484a70e5432741938686064c2d7933a841f14847f04207851e176a042c3dd010a02e419980790bde1a94058856283f706fc2b2821d063609b202dc079015a17bc2f6805b08e20a04129820f0439065e119812184ba04360df81bd03f20704164932280b701e42ef85dd0006001c376878d083619ac09083cb06c20e541b9879b00b6180408680e6831b177c2ee859108c504b603c949502de069400380e3016602c42f685df0bba000c096838b03f60b3c16982d501ce042c086879f02b20dcc1b04179863207420a8c36b0cce0dda042c2f108d20f7403c85ef09961a9203cc60b00f2116c0c686090052007424e407980f202140c6860900f200743e885eb005243bc29b82f321b901f626493e880f305e40c68609003a01f40a8867b032e00a424e85f300f24424864841d220609f488682070083177c3b2804109be175c1bc427d8392081e9a8910e832f19ec0a886f500f200a41fc8c332212107488141518cf605440fc81bf00f2063430480292676065c00e9108832f177433081970db613ba03ec3f702a2063403e860882a30634304801d02a1060e1bb933b0a160f94277818307ad0546103802902a209f2103c207052e09f41bb933b0a1600a487785f300f2442486494ef221e01042054297805201842034207805213cc24e829721dd01e60c686090052105403c818d0c12007436f40bd803a437203cc079005213cc87790c9016202f403c80850cf6063430480290cca0c2432283f708121e3433b83ff23410216014820705ad01e60c68609005201e40bc808509f3005c75341518f1a440a03cc67b031a1824014830909e601e488181510f1913ce0c6801d0c110c260c682010c1106362b080b5005213cc3508561061206340bc80b1017a00a42ef85dd09f251242cb44f9848a4dbc249834f046a505c12e846109f21a6c34c851b052a132439985948dbf00a4199849c8ac305e40148561066643222b0c17900520ccc2b046a18d4205e2361c0191dfd1a8623482f1017a02c401485b4840f02c410390c8880f30cc880418d82f219ec0568029031a0ccc8b4418d805219ec056806f0232479c20382f1031919ee33d802900c2467a33dc02900c2182c8b380b1017a0bc40bc460b866605e2304c0291fb200a4148418d80520632303c1e32879105600e90ee86630cc423043ad83ce1dba0bcc02902f243ba16bc02905ae0c2401490ef05e202f2184c02921ba02148c642d7810a15c2148c0191cf5081e0428179805215c20b8c793058502f601480bd210d04b62ef85dd02e102f60148609213a018484980bd213204b41fc909709ca0dec184412d805201848498007017a426407190950c1242740b7812d26760de41fb8207213e05e40ac8515050e181c16b92db0e1241ac35085470215081e01480bd21320184849812d26760fdc00380e326a24252096c02900c2424c00380bd2132038c84a8609213a132426f86c320aa02142f980412722427a020c16f0082151c027841503060dda020c7650bba07fc085832d052a081c9fd867b0522010205ec029017a425c05a86de817b00a482a808508b602dc01480612126199430590951092146c296909f017a0fdc1d483770dd6511a05ec0290c1642542ef85dd075a1cb49bd8641079e07e47a4874f037e06ec39880bd0259182e014806121261e3405683f7108e3f02304c0290c16182436fc33320d5182601486df2132182c2ef85dd016a415484b84d504c601a430482368dbf00a40309093000e038c84a860b0bbe1774199906b016a415484b84d504c651bc9c88609852a1822305c029210d1826410909e861300747e0427d8052018488040858fa2) (ReplayFast.packedGroup 6 0x8ac22a8b0685d7178c1e642d789561a0423c42d38d0a1dfc30042c9805a0b8a163c5090ce9039616384e109b6039420783730d5a042c1ce42c7a886138426d80e50d5a042c1c2429d8dda042c1e240f183ce078c7be405f80be004408040ef806e042c02783c701e2061405a80ee8517107c39241f7806e0b0c3de837683d717bc340828d0b0e15f41d041c38b96174426081a987260d7c2249442830746fc0f58fa682ef524437d85e682a7139c355411d872e17b430a40e3800600a498f4073872e01ca019c03301c503be16180af29020c6c97440e587ce1c8a071c4e50df5035601b8634819b0934027407b900e0b241bc404b8066035420e8779019a012c3d68039058e132403d80e501de2f2407140ef803a4092072d10f1792432203dc41d058e0ddc310807b0789012e02582c681c7432400e8fee8097012c01940cd8066107406682c70c42012c1e240cd883a0332054c78b1fd100f600e90e2806703540718039007a02a420e837706fa00cc072851f01dd0396072834481df3ebc2b98f7081cb0f847be40cd879e4fc2054c41d0c424cec1bb84db06fa047408594dd078900f601e80e50152033420e80ef06ee04762e180d5083a188422b865d0cb24cec272830681df03bc20e862102a6432406a910f05161de423d83c50f52138426d834300920314885804f0e6a16242c38a1b132204745d6410b8a921d4a077c41d0a9214f402784db2675039620e862101ca03541e48039006600f48978f5d219e079c06c40e5858e00f420e910500f60dda054c41d0c420ddc16384e108ce0cbc1e2403d807a02a4066c38105a610741bb80e3058e0edc03d83668153035420e862101520f241e280330a9214f41bb82c70a1613940d4845708e502a6163841d06ee138426d80f10ef2188420e8153068603541458451019a0cbc1fa87a90b0e02a4062c56b05560a9c8aa40a981524e847ca40a981524e8479b40a980924e847b683031f21025e07281f701d500f620e8779007a0ddc16387cf00f70a7406885a9084100f606a841d0c421de41e483c50072146c01e916b203e48ac0bb82ab024900f620e8621078a03541e482c70b3e157c2be85790afe172c27780390ef2031401982d3053a1ec418e80a90bde1b440f8803d1e3e3a047618e691e3a05dc0f381c2807b00f481f8ff10a1e036201ec1f1007a05dc8c28f7123060dc404b8735112100f6077807b10e2289449a8a2d145600f43468fac81df273c4ea89d710ce1a3404b8fac80f718ac3168a3510f6292c03d85bb13d1035606a833b0c4219fc2f480ef083a51ac0c140ef81de0a2c20e845f05ae1e2206ac621083a0a2c07782c701aa0a74175845f06ee142ca4581a90a860f142c385bf021613b20d4c04f07ea167c1e240d5883a0ddc163850b0c42035418486ed069a17341e2876703510c262f880d5883a0ddc31080d506620f1422883090b9a1d9c0684331883a0ddc163850b0c42153c23a430981de10741bb845107ea028c19d818b058e142c2df84ec8517001c07141f7851607da177c0171db50b5e1bb834b06ee114416b42eb883a188414e948b0e3e0b5e2c083f485a7000407142c98736013a14ec41d28810a6e113839727d9077e7c181df17850a5e6838282833f067c2bb850284cf19fc3a286b4848b005c78a423f817e065211dd1910666451a11ac2e90a22013a110c4830805085600c8f54835f00647a940638052018a0c6c2390365018e272806282ff123c177417387aa508a0a8c581102d04b601a8092822f0c6c14b411180621a52080c33b26c5017e0148003000e0fa495c873b00be045c3638393083e106c0b9804e80bf00a402f83bf02fd037e014800725721cec61182e90a220216211804e80f3195401091b080c3128426e84788083094c0148003000e0ddc15b80d1009e4c9c1e3402980f217b4042804121ca010404290db01be021402086550052018206fc0610172010404280790bde1694030808501be0104042856d00f1037e11a82950926505c06f869b031a1cd48f14029805216e2030c041010a0184003863f0d3e437c08090e701c630cc8704101808201e4042863f21b617bc874806121be17b408090e48083010404286d680b70e54175404180c2010403c808500b646c42f791b70bda46cc2fb91b901be0ccc06740df8bbe0914249936f04ce4fa202dc08500f201842f78041236e02d4059914528f641da020c0790bda016c113804080fb1cd415387148083010405a8085003a14a2020c0850df201f4042805b025a02c400380e300f217bc2f691c3022241e402080de80fb021403c812d00b617b403e8041039204ce00c8edc80fb02c4099807d01bf021412280df0f0d04ce04280790bde420484282a70a5a2f4a096c00700b6038c04280790bde17b405b80b902a21ecc0d791490c52451c2fb8133025a194442441af82ee400c619900082a3064c05b800700b6038c04280790bde17b40a8812d02660724088d1bf238604448de4151818e1944024829b142904ce8e791c518664542088c5f7238901f604280790bde4eb202dc0790bde02140d7805b022201f404280ad0c7604cc0598333229104ce03e80850c760ccc83340ad848a065a03ec05b00fa02b40808111810a01e42f68daa820301e400181970cca0cc43488693090617f41aa862e815b)) (q (ReplayFast.packedGroup 6 0x3dc0c9819d21b9064e0b480f70772032c29c8193218a0aa43ec41938226454a0b4c0f7019605a43b1913882d303dc1dc80cb02d21d8c0ce910e82d314e4080875b02264f3c7b94113854a1f6207bc0cb003a03dc3b1900c81ef00741dc80cb078a00a405980b5032610cc23584e50d0a10f43d7821f116a044c1df804908f2129c0b483df054e03da235c0cb077200741e280b3086602d423582f11f9d11ae13182f1046e0aa47dd445f85e23f02219c19d20490f161b185390ec60f12214c1e127ca0f9612e94ae878b4134a3b8ff8873f0e7c87043b981960ee401f91270ec643ca1dcc03f003a404c081c7632071032e06580338aa6188c343845b067222d403180290206117c1a4869d0065032e01f80cb03410e3e10392e08197032c01f801d1eb64f3c87042d3833a4072166c19d220505e63e181bd02f25282065c3e50f560d4401f80cb003a0ccc80940cb866643ca04bc05b0d0e02cc256809701950af631285e885230af48774097812e0e3c267944283bf06fc0dd825d0382077a08ad0e9279e3d8a01fc291074e0ce42148687022a13941e28063031617a401f80610c0504562148291059a04540c482d303923f9a169c01908e90b3608a8189003a0b3208ac28f022a11cc00c847a822b007400b82d2807f1a1c99d88070a3a10cc1dc80b3022a00fa214c29108d611c4214828e88eb509473d442988ea10a223dce7707ba3a1a23acd6108ea062400c8fd888eb0064239cfd507ba3f92238c46b0522083a235c28f08cf005c00e87631d6d107687582b1061d105e89e83dd21d90b4e75183dd1d650a4620e8291074e047c166d425082d0a461d3811f284a00741484033809600ca0cfc2cd033d087e02582d280e31dec038415188a2054208bc21f022d118601484ea88431084381411f8f76047a17ec2fd0ca901862508060859702c416540578b12015a1f8c5c107e104460588110828b119c0a2442b816a10aa22ac681050a1474126c4db0499113699d8807086617043014329844a04741e883290e09112e00e861c88933c0400c910e8883007427c443b8a661c3a215c54d0a821b2a160c2c10d451076147842b0ec61072215c01d003210a63b18e8888431c14a4694a6883b1dd47f44417a8a63a9a142c0b50509055e08c833d08b60c441218241045248ec0ab86891f6908a61208228850b1504142428f851e39e400e8ea4882b105ca2141ab812a06aa0b8c02f02e107ae29781eb08c5104e0148428881b30cc1a8440b839242aa1fcc6af0f760fe40ce86ae880f06748f343ff806a1f12126c4e1049908f67328e6d047a39aa1fdd44107ee4dea015c34b00560dca1a4c7270df61cba16ec46906a108f619c946a84230d241a3846108c616342b484f708820b720abc1e107aa4d2c0da804706920d142b38243047a055c27e8211093506a60e491ec823f1a1ca1585ed09860e5c30f81a90956127c112811f0ce60f44a2043e98c3e50aa1f3c39727e9037e34385530c46001c001802902f60f3406f83e708f202ac98f43e5897a028e01480a285f70bec02e853887c71a0ca1542fd810e4372163c0c3027a106c0688449034f00a40d3414d85fa1f3206fc68707c616042a980df000e053206fc5530e320fec16385a90f9903561f480d501bd0bf63b9831705fa11aa04cc33109e20c1a019c45f07f61a1c2a98623013213840bb85830e5e00cc39341eb890607aa1ebc26327d50f2e0e394b08793078c08e86d527c90f1626180908447138c8c0407380e60622028c68300a21bf42f581cd04ce088a1dbc02f255d0ece1029454875318142174351a8020d421d0c2f120e10c3e153830f04ba08c21b0c68106c10d4e3f493f286130974034424d809e0e641b940618d0a018437f835281230624272868500b60de4403933b04be0324184824d01210d3e8b0834f20d10e760078504872b078c14b439387a64e741a293d1075e125424b843b0b1e3b4214bcf81052d07ae946836680e70e5c2f684ab00e651041d9835e835306a4065418983d606221c8c0210b6d0e2e8ab8021218d0dce1b98378870b1bf433e85ed28620e043a5813509ce073411180e10f8d0e06a2081bb089a1e42111c26b009a0e440df4051837619f402886fd0bd60d84111864b098d0dd60dd81bd03f2097432393f700d10a0e19081ca84a31f1c128828283130b5c0c4805b099e4cea0f5c4e509c2136c2f784ab03d606a4027437382460dda1b8c74b0c290dae39086dc86c71a1429243618bd622d21aad0cd00323b021a8ceb9003243121a6c1bb294a0142033ceb900ce006c8a2434b8a7e0a12033c06706963faa033c0670bba03eca12914686970074862434387961ff432f414d8d0e0fd41f984ab093e188c0a687cc8663112421540c18b3e030210dc21b0291048e26d8122863b16b43b5429d865e0dda145d44107ee4d4212fc6dd0c261b92085c01100d502462258090810b104c042409784be004c08584ad016613841b0836707260dcc2ef86cb009e15fc04b425f802612b405983670bbe11f2066c10b0199079601c855505160f1a0eac00300520d8a08fc4a50d5a07942a681d506e9042e24f839501c6047c1af40cd84be1bb414e810b0836033212fc0e50bba178c12f849f094a0de41c98783009d0c263428449013211e4014834b034d0c1e064803e8607) (q (ReplayFast.packedGroup 6 0x4641694071a45a4ea4919406d807e089c019806d0666434a036c03f044e00cc036807124be462491a9271182214cc1fb934b26760ddc7d884db09c205c2038c03f044e00cc036826328ee52bc8c5406d807e089c362826303924a141aa4033807e18dc019806d00b610540388073a88201cc0ab832880e301b40f2803f08b60624038809721fa43dc32b90fb2516077c7aa81f90962436a04bc29d00e300cc036818903ca01c404b80b5277e07ec0fc94ef21da12c47b34097a1a2435c86c90d5054e064a038c03300da062401f8097006a02d43e2813304c60f14119406d8066079419c807100da039487e90ff218e055c87d83750382436c2cd94e90d12414a056c43f015a00fa072c071006601b40f2803f06a202d40ab80e5083a44fa072c03501ca0a9c1ba94ef1842073c0fc851b037e066c077c26d031e0522072d0ed05e24f3c832839d1ecd01b6038803303ca03bc03690c701ee5094879406d80e200cc0f2803f00da1c3407b84c921a20484072406d80e2079401f8351260a056c038803301de01b43b1841680db00fc05a80350d020a1428e812306e6136c34b837d0f2607ec2288653068e0d140fc848307aa53bc0eb847f1ece0774095806c81df43bc3b1910e80e3025c07b80ef0ae20efc04b807102ae03bc019879706ea07040ed80191d9a4f3c73041db86721a2400c8ecd1d1e53a477641a3803205cc730407181de1b8c0778033012e03dc2b8803f0c6e07ec19a81f9040a08243b6804d04de081c3cb87510c8e0fdc99d83770d2e190c26484db06fa1e4c21b86c900d20d1c1a2826509fe15bc33c877d080a075c0ed82bf043201c43e581a310a9055e05a8455007d04ce3b180191e5503be04b80f7006618dc31280ef06c203dc0ab813305320ee4139942524c90a6691e82732471055e13194af02ae471c1ee926282af055c126c0191dbd03de05a803f01f6178c07b40ef858a00cc13180ef295e06a4a12925a8353509478c83fd238d03be0198263295e48c48d683fd1e0102b620f80fb02060b942f180ee812f07941a8403383ca18dc01f8687005606a4019805b012e10540c4842b21aa431c86880ad209d00ce0d4863703ca00cc12690f321de431c7c09498849b06a431b81e5049a18dc019829906e2449214cc637006600fc98281c902b7056c870424d80660d54a1290c883530794343803f0352016c20a842b06a106a631b81e5005600cc12681a922c647b4a4c8483053100ae343803f087e111c0158350835306a41a84299a73a19e20d4c637006606a414c942524010a6601f9499090618dc019834905320dca1a4d4990aae02d401f8035069616141da8147052a064a0d4c1a923cd093631b81e505a6103c343803f087e111c3c0802b806a02d49a38557293200ac12684210b0a160c0a38349017e17740e784c6881f07941698637006610ec207922e88771b0c31b8033284a47140f18dad1e2d10ce14a82f485a751bc14a803f06a200d405a93470aae52640a384e10906161409183730f7a00641be808f068e07e49bf8ece83cb0b4c21981e5066643cc87e843b21fd10ce16981e5066643cc0e490fc86e3509488642d3823200fc20f80fb0e1a178c26d84e103ee172c07741e5823218dc0f282d300e610cca3b81fb03f200642ea407380b601cc21085ed072e0dc2169c1e5023e10cca3b829d83f607e400c81d703c63b320f2c43328ee0a740f294770f2d0a7621d867883cb0a740ce82d303c90a7614e843380320ccc777440fa84a496214ec29d023200640e48216878b006410143bfa84a481a1dcd42524c10ed6a12920485a751dc0e491e6853b00fc015829d058b0b1400c94251e2d0b168d5922f07fa3bfa14ec29d003251dca128ee4853b00641998ee083cb0ccc8f640e5a1b201a486b40cb86321dc201fc0cb019a00fc06581e5019b039406680d186f24cec20d80d084030bc482c41a1803a3aaa081c40f28d900fe01f81a081f300743039120819700fc065804b01f2040c809419397fe077a081c04b0d4d03e601f80cb009603e4100903702063f741318193295e40e20c9c04b007e40040c993d92069064e01f846d27d63f12081c351007e032c02580f90326040a100c04b007e0b4c1b14193809600fc7ee803f0096171c0319477206d03e600e80cb007e005c0258eaa81970a3c0c982011fc6032c29d81930402000c000803f206603e48238263295e4122100d4210327032c10081931faa14ec80582630006000401f900101f252bc80641938402032c0c982f11f72003c10fd3cf1e5d064e10f82010196064c29d82f11f9e003c9e78f408327098c0c98069046608dc26482430552000c000837926761474403841b0bc61a0411a844f1fed064e001800101f2064c00782f11fa1087e10080cb007e4f3c1788f39001e3f12100c0cb0402007410f875b0006000407c90ec843f007401f90e084031d6c06581e50006000407c801d067208040ed93cf05e20a947b390650d1243620f2c01d007e19b20adc2f1279e41640078f5a81ef056c0f285550a3a22d423f84e1076a0a72065c3b9019603dc0b4cffb003a436a07bc0f702d206748074169803a067487740f7820203dc9e78f3481ef00742cd40cb81ee05a47ea816901ee0ee4065821f05e20b1210fc1010ec6064e9e78f4282d303dc0b490e702d2) (ReplayFast.packedGroup 6 0x6dc769841503920eb40cb8edd1cbe03841014231812e06dc769928b1cbe08c41d68ed684634a2c72f81b707f63b4a0b7c01920a1042e04b81df021608c43dd8003082a00d400c8f470392065c0b790eb0b4a03860fe80e103c908c6945809703be042c00c823102de4392118d28b28820fdc9bd8f52821706dc08542278056077a112c0252379087e1bb86e70d2d079e0f38f7a8433006417e420f802a1d64a4f420780323f520fbc5a10ab5079698b8029263e1ed41c181fd0cb5025e36c8763012d077ea2e8c9283bb04d412841db88fe120406e84a302c906a609e80890072030c2ac80ec83133b6400c90e682df0eb47a94165828a13c42d5814082433b4c085c01921c1008e2f78681004502460908133012205940d4825302de006420a81fd009e00d41fe905d0bc207740f0810b1ebd05be00b80191f72095c10741658122004c012833903be048419c816506a21a2400c8017043d05966198024824304cc0488253024206a40c4829b02de525402787610bc207840b28e59003a396a0b2c01100620fb439e410b87da05940854189824204cc048802503b607f420a83dd04a6013c0c482f106221a0c74d82390bde038439f41db82420bc474c94331ce50486099809104a60e3c19c8013035202c49cf812102de525425741a9881a0092090c025067230cc1a8868902423a0ca198f208243048474283ad1cb104869e794331cd50246090802503520e1c0488019002e3ee482e8227038e0e24a2c905e83530484048801905e24152048d4250242009419c8c3306a21a24048418985e206a2099c13303ee07cc0088359031200940ed828b2186045c7db41db804a04cc0c481f707ce0d440f2801703e600441cb837707ee0d641d8851b03b60894103829b088e0f42103cf4102b6412a0fbc2f1004a04cc0c481e5002e07dc6198351006a01d41fe90ba83ef0ff482141e58312009419c8c3305e20d4474e8689279e39ba0efd39f0819062617881df039206240998025067230cc1a88763279e006483280130d124e7c7a141df802e06220edc0f70f760ce41c0946b039e073405f814702923ddc2d8872a83130724178818883531ddc74f4189804a4f3c619835106721d8c0c441939d96062673886891d3d06167e086891e6d05c679b815b83c24b02099d425026503be01a80ee8267009419c8c3305e20d44099909d279e1a247c94133804a30cc1a88339039204cc3448763279e3e520abc68906a102461fe809082671d8c178909f024f072484e4121824250949e78e628243009419c8c3306a21a2409041239df60e1c74c4121a84a047e1788e9081ef00040f9407581621f12012c02b004a438c0158341004b01d407280f7023200ac08f93bf01e2178400b812107b2011401294b082434efc7a783ff1e75047e00c82f10b6d03de072802b067250940f185e1212e1a249e78f8c80eb039401580f700ea3bda08bc1e10bc101d6015833903c6178474b868900264e7c7348e8107b24dec03a848881ef00ac19c81731cd21a241788e9681cb0ccc1a840cba79e3e1a064c2a71841029e0f0943c814314b49a54091a79e3e3a038c0712351020e2a381fe80e30a84a0a907480db3dd47be4063806a00ac99d808d032213ba01fc01d223900ae01f802b09ca1a141bd80630e1a01c2031c02b09ca00fc0fe88070d0a0ce403185e901060d8c29d93050e1a01b404884c3059a006410b4091812200aa041c061024d01b601f802b09ca1c34342837b00da01c619c8063057901b601f802b09ca14ec982835106c602cc065843f03fa201c09384c3060e120c22d8369010601c41fc80e5252e01b2038c083019607c401f802b09ca14ec9828363016610fc0fe8807024e00b4261807b060e160c2c286850672018c2f48007053e01c409a804d05c60a5428c825d01420064118819d1dc1028601f84e506c602cc21f81fd100e049c1e24083807e00ac272853b260a0d441b180b3019610fc0fe8807024e00b43d78307066201ec2c280c9000e01940358083014e07bc16880a104060064072c03f00561394261843f03fa201c09383630166116c1b483f90b4a090414840cb807e00ac272837906f61ebc0fe86850122180428a80cb0312180a048c6850672018c2f484e506f2024430186c70a2a0dac23c40cb84be032c38440cda79e3d92056d10300323bd204bc24d21d901ce0b3814680e3081408b81ba80db3d5c7a285751ec5016e3ca831d267500ce05a93470aae52640a380dd0b0a09ea015c03f0056033402d841500da00cc08f807280db16f401f4033806643e40158189006601b489891351d62026c873406d806600ac01f841500b601c4215868700d901c60c480cd00e20d5492b925f24ba0a940c940718d8a0724036c0190ec63c9a015c03f00da0ae401990f900da00cc0159109015a5094890402b80da00cc04b8071023200ac00c8f27056a0c3c76c407180e21b1204bc06d00661b140ab8071a8ee0d42036c033007e089c0368037083e03ec38680f706ee17742f184c909c207dc29e83c7030a0cbc2c3828d033a48d4884807123d501b601f822700da00cc87c406d807e089c019806d0d8a44da036c03300da00fc1138339012e448488481731ec21a2487382f120bd025e019806d007e089c04b826301ca504c13194af03510396a579236812f)))) (q (q (ReplayFast.packedGroup 6 0x51a06ec30301b601a4a2e80dd08ee4fcc01081c104ba52c4a578f6681bb00849e78f6081b7003c0ae938b03d2073a042c06901de083404240d3a36a492c2148f9c810b0a3414c406980d20a7c04283410606034c0c78689001e0574004c1cf0012156c2e48579071e0b2a069c069053e0c0c069938b001e05740e740d38c6e01a414f8035043606443b883410606037412c81f701b619f4069826903a107de181834100d200d414f821b01ba096431b81910ee2074413480d30cfa07da0e8c205006a173c0e8815f037a4c6c0a34259806a04d42e7815f028e0a5416782d501ea07dc949831483ef0f7418640dd8a5606fc0dd825d03820374010801b2962396a0f6c4fb03ed01a60348085068200d4181818f0d12003c0ae81b9041201960e78111001202042ad857b00c9073e15982cf050506e60df85650576066c1808110831f04242ad85c902c215e41c780e7022b08e418841098b42009a077c1bf05760c0409640cd837e15940cd80ee80d302141a08303019a04240c7806927160cd41594109806a086c0a4831906360bdc10481b880d30c0c1a08085019a045403440cd806a03349c5815d03d2050415d82b301020b4437940cd876600d403a80cd031e0aec0fc8115064e07b406d82590212098c0e7425989623d620f6c4b11f41073e2f58237052a051c0af804d039e185c38086630c36190c1be8713068a109c92241158c6e0a2a066c035043608240964085868218dc181833b0d12033414f80850a3615443b881ed02560454231831101b6120c11c867d01ce034c12c82930db9045613583dd08c60c443e184830472039c01082590526045436e41458662051424c41ed8c6e0a7c3b8833b0d1204b4102826b08c60c4406d8483047219f423284c903d909ae1ee84630622120c11c84650992134c0f681158cfa04520f6c6e50dba09ac149815f01cd036e1ee93cf1f3d0216066829f060600d419d8689068218dc10d81910ee2036c12e81ed04d2021406ec32b006a08dc14a81b1028e07040af85cf0375021601a833b0d1206b41ee8311046e08e414a814702c2057c06e85cf049a02140108115041f1bfc35441ed853e00d41d98135009a057c602814681b706fc069808905d501a614d844509aa098c0348410819b03340c78303006a06b41a082bb040a022406d851b06761a2410781091f4210a4927410987824f3c7ac40db86761a2431b8075079a0f1c2ee85e3079e4e0c0f680dd01b6042409f86bb07ba0ac4186829b0d9e4932158d26f24720db47d941ed80ea051c14a82b306420b540f6819b06564ff40de41ed87ba0c4411c823703da008488684391d6907b62f185dd04c62e6c24186bb022904fe0b0815f07ea013422881cf0c310336181803506761a241a0812d0412086c28d813f019a0b9414d40cd88ca134c26880cc827f00d4181833b0d1204b4104821b035a0d040f6813f05660b3c16a8321033606f40e082b1065606c2158c51b07ba118c241846501ce134c26882930d6e44ea0f6c3b306761a24096820902be037406d81ed009a073c0de825d050e0ac42fd832b05021adc18ad24d08523e7a158c51b0bf608cc35b846509a61344158412d806a04b4045831503750d06a2e876323750cc614f83b3026a1f1c026432fa9623d52169c2d323e10b36166918486530094773801921e90a16142920a8557480c90392090ea20aac5d7431d87ba3a6a189c3fd21610c3e778801921fd0c1e00c8f66860750040ef85bd05fb03b40c441698e1a107c1bb850b006e06b4031946502d20aec2768053010215440a042fb888a4462172c3c108890b8e010905285a70084879428b81fe0084280935108020a2a0fdc20d03f50b36234920e858f485417890be858b4f3c7a842bf8742459207fc02101fd09ee13d926883bf50040ef42b9a2b615cc90742b585e211a483642a1a802517214ecef307fa487214dd1151eb20f2c75442998b46445a148c01503590a36010828b80363ac2107c46509a2134c10740d7806e1094106820701ad0a161fe8ee684f70ff478f42738f4a4d5a137d22b04ee47a20dcc1d103710996178831284bf006c7784257a3e609dc92442519d260ff4852424d83760874115808e8463006c7774227a81a04b2107c01b1d69081e0478303037501660a480590281080e01b8093011a1f041e341998c2a14342ec4177a1c2072487540ed8c6e03b20b4d33b004e13ba08ec41f00be1182085c3510ca21c3a082c1c92371028e05186e081db089c07640d58dc2188c06a80de81db042c03d8168812f09fc804407b821601c403d94331ced01ee00b820680e301ec08e810b03be025c1cf81990072083c09e841b018615640768029033a074c1b28071234903b601c82fa80f7077c08e810b012e0e7c185807b01da3ae4746947b1db501ee01c813d0ab2030c107841b0616040c311810507d60fc4334839b00f605dc2ef8614823b042c0ef8097023a0e7c068819981da05be1998eb881db005c29440d1807204f416385590186017c068866b01da06640fd411d8216077c04b85ed072e0ddc1cf86ed06ca04741f885d882171b6407280e18db2077c04b81b7044a03840858e8d1da6303c767407180e246aa085c16f036e08940858019036e089460790dc821741e41c391a081c3077c04b8035021608c400187bb1dae) (q (ReplayFast.packedGroup 6 0xeec188407f86160bc4128407b80ba051a03cc29100e2084c15280dc80c700b4004806300f606b4007851702fe01e4185809e80f3006c747849100f101ee03180d3008101e62018ee880c70ccc2918041035a018c007826480e300dc311807080c700240168063008101c62ac813d01861ff41fa85c905d205840a08089071e06ec07381c10319018e1488311004208e401b82c500af188c2ac80c30ffa0fd42e482e902c206ca020c02d001251748c785c5035a035c8da80ed06760edc020829f0d06030c1e78559006e188c195834329361cbc8d982ad076604d40264041806e156409e833b035a035c8da80ed076e463c077808908660522016c1ad01ae00dc00486230676004c945804100ae046403192ef00860d6c1ae802d03e209d40b6846900e2078c01093e504d2043c05d905280c7015c0d680d70026010400484b9251606b4009846900c601c68fc84c52111018e04f82e30926092444992971f15015e0d680d70026010400486230676018c977804306b60c7c061851b00ae0d3a031c1ad01ae004c0208009035a004c024838b0972015e17883dd20dd012694581ad002606a40774041a8ba46d403d918e80130024024804100ae018c0ce826e80c706748d140418092002402b8041011d015e02b8049272a018c15c406588d2433a031c2770599015e02b804904ae12a413b948280af002408c8079009300240ef804900c6015c0438351186602b2031c0570092077c00480870e1a13242248bc90b69015e02481df0b7a002404380b100ae018c2cc80870162112404382a70eee0a2484a406381c2469a02bc0090092077c02b841f06ee0194386850b00c60e92032c0070ca6114409c83c680c707f420f83770e1a142c00394650162040c1d9813502a604c4026854503e2080c0b383c7026e05ac2c381dd0591015e004808703be16f402480b100b6107c1bb870d0a16001ca3282bb00c613b404084590aa20f1c02b814305660c8413686bc80b703b48d3404980ca077c3bb807100ca00240ef80410b7a1eec01484150016000c02d81fd053e094c3b8804f071e4c9c0508351009202dc0ca853102fa06941b385890b0e18940f880e704962a4c5368239030601fc10b40a18232010405082770cf1028687982f10c91016e02d80a1018e0d440248531055602bc1e08756815f448429882a9175e1d4489240a1814219e415382370032098c78b40a18162080487940718012077c2de8071014202da038c0090052000c0ef807104a610540fe804f264e010404380b101b501c6032800903be01042de80710a5a02bc0638049018102be05880a181c20622038d191238a470403880b10215019600481df008216f43dd80650142024418740a181424822032c0650eaa03b48ee40a186660bc439b4041882a107c386811d06ee0104377403b86de11da017c2f12159003610684770076109431087d302720ef43a64009801a00bc004808f86520762004c02f06060e740068009035a00dc20f870d00260ddc10f86e7076602bc0c0814f021100360068009005e023c181839d06a230cc19980ca801b0024006802f06060e74047835101420192060c3510f7e0302047c02f06060e74006833f001200dc20f870d06ee087c37383b3015e06040478209102903769e78f6e805f0024a00945d0b250036a0080090606003401780c701b7194402485bd06a201943df80c103fa0a7c0ca8a15186646848708bc904a603cc1c7890e8183019402d8baf186647143a891c080cb30cc8e3402f835a1c3400984c922862f248d6400d80120c0c0248065005e4a2c0079143018a06b400687b7018e2112032c30300120194a2e9145233e3de42988013035a4a648d7406981ae06b2032c7a1237500260348303006a01d4004839d00ca01b406091ff23d205cc7c440c1804a49542148fa480db08948c94065860600d400493170b7a0e7403480fb083e1c340b485dd06ee519415b84df0e360e3c06e854501821ef41cc865308ae023c09d81f900da0a140f880f104f60a9c2148abb156a2b0431c8faa801301a438e8069060604b4004820d27e615940e08121001e05740c681ca801304b4095806906060484344800f02ba036c032829f001104b60349394825701a438e8069272a0c0c19d86890243048421484d91f3104862549248821303c49f24069860600d403a8069073a042409085990db2166c0d18678824301a40848303073a046405c812b0ec60ce40908307032504860b987b88143048405081af1cbd04ae01a807528b6112401a8075054e3054a4e4109860600d403493170b7a0e7407d841f0e1a05a42ee83770992137c1c78c2701bb00d4a328075078e05442f2820708a60ecc09a813f01ce0be40a340d38042166a032c6890676036c0f6806480d301a4042c5230f3901a6034830301ba021414f80d30d12003c0ae833b0011034e181810901a6083423b812d04ba04aca1f820d0aca072c06b855b0b9215e40d9c38f01cd034e069945d00423d842149138810b037418180850d120cec03281ed041a06e2032c68906760574007803528ca0194113418f841a03ba06ec069060600d406d8085053e086c0c880dd19260a6410693f30aca07040d9823904860c540c7821d049a0c8c20c82b3028e058402784b5041d063e14f8035076603d402682d505c2) (ReplayFast.packedGroup 6 0x6d49ec82f10cd208e4388909a809b002c0028009036e02b2022c005001600240db85bd008a021c02d91a1009302c42064045808a0124a1280048093002ca2d40458016001400481b7005a16f48d091c101da0e740f38f7b07c2526c8df808f0476470c02e851b256900b6022800b001200140db802d033a48a40e49220805b00b4022800b000a00240db8049004a50948f44049a3fe0bc49e790af073a3e92016c0450059011e1788312808b5004004870b000a06dc2de800b008a072400591ab000a16f4004870b036e5094022d1c5234247046d0808701da02e41ce81e71ef60d5c1f084b3091e12141a280470c66110c0cf8187099a149c232400b800a002c194800b001200140db81d8805b002400281b700d9002e0268005001600b43dd8045012200a400180070092518c02780711cc1013e00c81c7065d01260f18005082a094c0fe804f03ca05f425b8048809b001400481b70da6002c01680050f7616f400481b7009a3c4478981970666090438b8350809b00143dd8009036e0ff403c4045800a00b43dd8009001606dc022813303921ba2022c0451dca0ff4900404585e20ccc1a88065016204bc92c83d7216100b6002800b082a4a2c016804d03fa094c027807f001200140db86d303c61af402282151cc10116002826900120a7c0fe80a507b24dec1a88045008e0fdc01a8547012a052c126808d028e081411f407f800a1054026800b0b7a0f24a18404d80164a2c0168005001206dc0658c3300d60d42016d28b000a002c0268091005901e67888019223d013600284150012002c03c81fd04a6013c14f83b301ee04d402682dd00e7151c05f807280f300149458133005b002400281b7067200b4009939f01c900b617893cf1e99002e36c80e5000a16f401a807505f90016005871d001600149ca802d08d20bc41d5402d88d20bc41c8400b800a00a40018009010e00b49f9800d082607040058523231e47948f891f903d653a408d400b800a0024016808308ee0974050800d082600a4005818b08ee097404593f3038202c403f8078811746dc94290df019e09849f440838012020c23b825d01160286942835081174fcc0e080290016062c30f800d041a021c05882bb062e44ac3b482af041618442d9808b024e4252045c0e303aa120c2c0863d0ba5020e01480090016062c006802102ed00b6016808480e3078c1ec937b03ae12241fb81f9035500b6002940100590196178864903920a8a016d45d236a03b405c80cf21be0a9401691af0a5e4a1455880fd024900b6014800b0012188c977837e800b00141a9802c800b00149ca402d800a00b4041800509ea00b4002939500e20194004870b011602ec05080af01ca046405b8e2d1c5648941c9926a81770f74929408b8116028405780bb016e039205dd22503c60a5ca449266816f4a04178851b138a4e2c23740af9f1a096c7d540a19b620e34a42408b801248840f1846905e24f3c1a890af1f4a06d4047800f02ba08e4928822101d50196002939501160084032408b806a01d41324071800a00b40388083a41a47cc8ff840126f63e2494593d123d101c60029395005a0024038923f0392491a038c0710c1a00240e4926d04b648a2038c1e300e214d41a84071a51601ae0f193e301dd01661fb92f900b100160028084808751748c74005800a0392020c469235d0016150802d001200d4021820d08ee4fcc30f856500e21a0c14f842f0eca08b421a832d0cc202fc1f480410ce2183c216808303fe1ca4002815907de051417082df05b601ac07483bb06562102038d3f3038208342b2803500c6022c11580bf00e201e4082807f8b66102a03cd1af0b664282038c0630222063a021c2a1005a002403c804300e201fc05780b700fe078c050805d0a364a24960921e8143078c05040af806a4a2c03a832b01430eec0da407f806a46d40768075233e0f4c1d7851b0142017614f8035076604d402680bf00b901c68d783dd2481010e03f80af008601c405bc29d03c60bc41e993cf27ca09741d782370a360a5405b949b214e4e2c7ce40b79f364e2c8524071853e0ecc09a804d0e8a01c2021c035251601d419580430bc20942021c0350bde010c14f83b3026a1bf402680bf04ce0b640a38721028902be01a91b501da01d48cf83d3011e02868d9875d2935023e14f83b3026a1bf42f5804d049e099a03fc1190e1646bc7008dff03c601fc90d93cf1f2e06d41788211047219348504081853e0ecc09a86fd0bd60134683826680ff00d494580751f2e045c850407980121c2c01682a1006a01e400481c905f501e608c91af1c0237fc0f182f1214201d490d8211036a120c11c8abd279e3e5a038c11501e9018e106940c8083187c1d492ee805b00b4020871c80bb057c0a34041805a01049ca4049836208bc0da404180920cec1db8041001203c419d83b708d201741858071044501769ab81c1037606d40fc82431eea3eb2024c04100ba078c024405d801206b402e829f006e0ecc09a804d002a0ad40b18559017e051a02ec1ad006e002400a82b50ab204f4061805d019a02240a04041835a002400981e3008201262f08272808306b40098623067617b49778049056900b6020802d035a00240318079279e3e14771800f2112078c03f830b04f901fe1fe91f480f306b403c800f00fe))) (q (ReplayFast.packedGroup 6 0x4c6c02c402f812e3ff2016c02f0a51005600d802d009600fc18580150202003c22f83871ce63f2c2458fc8802b012c01a825d046608e4020801500723a143d384e9208100e6199804c802b14e401c8057002901367f983db1e6101069e78f36807f00fc080800f07be0c4201fc3dd279e3cfa01ec171204500b6025802d097200bc01a825d27b208dc1528ff6803700ac01b803d0036009401f401b889600dc01e80410036013400b833900be02442348ef506a20e1c3448e94809b005c3458339009a51ac11e8efb02e63c4a026c09100b9006e02680170672006c61983510d12014a026c017009d0106020804d00b6005c02fc33908d20d44344811f070e017c74a405b802e016a031c1350472014202dc05b279e399c02fc3950265016e7318ef508124dea026c3dd02260d4419c804d0d12005c18e83871df9013600b804c808318dc2268035012213241e1825d046e0a541528351008200c461381488083005c77a8f1106da399a01ec02b008200f4020804b0056181c3c740598072030c2ac807b00b10106020805f0616016a02fc04b006a097402d81d304e203b411b8295054a019c2fc805880b70bbc13f80bc80b3188c2ac80c300721ce40a34041802e0102029c31d070e0f7477e404180960104080800f0c0e048a020c0410616013e1ee804da79e39b2020c04b0c4600d412e93d9008219fc942804d0ab2030c01c83430bca1c9c3588378809b181c76240419e46029c7364037806e010422580170c3e068409983e30121010602080171db250cc7694041802e01043038f1302660e1404840478fd20e02020c03b0122006a01dc02b06b217b4a18944103861d7a01bc02f009600b401a825d0972017c01b801702dd00de00b8237054a3b1c0ad8e5c806b05e40df402f805a00e403a80d0800f00a400180070c461bb4094841b034e08d43a0402d8dda012c0158623285617b41cb94310d060662013c3dd2069007673f901d205e07d4818401b87ba3c52009c01d0d81002e012803f205d0026002802b00361e7400280090026002c01485c7003602cc002802b006e0bc4205401b80160024010801b03923ad2009c009000a00ac009802d004e47ea016c01304620024013c1c90015004e072800b000a00ac9a39499260a142401a84f102ca16ac2d3808d00a6009a005c005001600ac3ce800b0a450036015879c80170024002800b016a0d44003803b054a00ac00684310a66304409283f702ea024c0fc94ee801b008400d80ff00ee3ac2005c00b03f60034072400b81ca0014009802b001600b413b802e80170014009800b005b0cf4023400b8026002c13b80408017004c13b801300120e9c01682c704b6002a006c00d000a004c02682a718ae004a026c33d0082011e1db806a808308a4a134013800a00ac00980b3016a03b41a8803b1b29004e004800500560cf400981fb28ba46d48d980ed075a0edc7bc4013800a00ac009804108ee0974050800500560024009804108ee0834a3983b3006a018c02c8092808351748da91b9237601048db4043a8ba00de07691b4802700241d38005067a1a042f585e90c4a11dc12e80a1001b00241d38005067a1a042f585e90c4a0834a398477260a03bc031819b0d710026002802b00120034009804f05a6001405a82f306a1004e0028009001a00ac02783dd000a0cf40f1934321160edc1738f86801b1a2c002802b006e0034026800d000a00ac0098047008602cc0f193430bea036484840478056016c05a80b3008d004e002802b001a019402181ad067a078c9ab81b52686070411c80690026036403891fc8027004c8b1407183c6036412f4013a2ca457c83487350ea2004c1db8715018a12cc7b54069800a00dc345802b0aaa06ec0de8209040a09b410d8321050e0644044874903de1fe425d828080cb0034002802b07ba016ea2e91b5237646e4020c75100f9002600280090082470c902805b01660bc4859405b8012010402d9205000a1a1c01591c305e211a485983510aae00d40ed930480b7470c902827724c50106002802b006e0034020804d8d0e188c2a9817b079a1ff421180990b920532020c005009a02d4059802b0082011c04f91f8809b001401580410dc20134926827723f1013600286e1001a00ac020804d2432484c90b9357038243ec0de84d70611013600282f10dc20cf413b90c1076e4f3c7da4041a8ba46da004c05b00820024026800500560b4a020c009009a0014015806500820bc41a8846d2141019600282dd003611b41788e9480b7002402680050056013ea2e91ae809b028c0024009809a0d4c004404d8012003423b825d232252bc8e3400d801a01a2023c27708d20afa016c0050d020cf42f782bc80135004004400b85e209dc84f4009800a00aca2e91b52376463c8dc80ed02aa146c0644005800a00240db800b005a1bdc022d221004a47a2016c009000a06dc005802d008a011c02680498092021c027404d810e101c234835101620bc484a4047808a00140168009009a50940db8047073a1b4c0db83dd00b601769e78e6680b74f3c7d483fd011e01e2023c1b70da6078c0db83dd070e42cc74a8081008d0136026800b008a078c9f2825d00b616640058005001200b4022809127b2023c77e80192215016e026800b000a00b4022804f8b32078c9f2825d0122) (q (ReplayFast.packedGroup 5 0x69e782f5054e0a9414a94270482001c001800900560cf40088351001a0004009846d1e95004e015833d00361172008c02b067a3e8c00d90ac8007001c00a8003001200ac00c8e6503c200649608f08801f0084004c00f001214040158011001e028c3b180fe801f00ac0049111001e00ac3b1911a801f028c00840098542003c35f8008801f116c009802b001e3f6c88c93cf1eb200548808685002d00360069344803700341db4017801a4c3a00ad28b001b001400a801700420034059802b0052010c16085c708ee0f948dd4017800a02d416e800b00090056002800b000a02d422d835108d2004e15080128023144c03780068007000c005c02b0109000e00180230d1600ac19f82a1054e324c015845b00220a2400540118512141a001c00301fe00ac2184003800e12ac2f7800300224c7ca38845100560cdc00492ef066201841d140038956526418286810bde00ac00a80030e3211f41a5854b002e02ac3de82c2802f17bc015801500061c642a580d5095652641a5830506be015419282c2802b19fc25581c528e24c7c06f879908a21fec1f9874305ae172435984f10dfa0e8a000c001006500260048006800b00140034013a1c600ac86f400f802e00ac7544007801e041c003400f803e001a005cef31e0a3c240118e92800f0a3c3b1800b000e02a2005c467000f0a3c00382790026001e007800b05fe001c00a802b0006006c099809103e6012200dc02b0f4639fc3dd81e31b5a40c200ac02b0039002e007800700560674005806d006e46847678c330431002e003800b00560674022855d009204ca005c0070016104c3dd809101f1002e3dd8007005200ac19c800b012200540c58245002e3c4478b85f705e20ccc32440158f76001c048803504ba0ccc1198351048602c412a4007833a00a419c800703a600547fe90230666090c1788fef013a061200ac007033a1102007c02b0036003c00a801d804a40ba00ac2ff00560ce400a8027005a0074a3585eb005e04cc61981350dfa19a41a880510e9600c4344834d048e07740e68073097d00be19c901d070e00ba00ec02b0672024400e802f88d2055c7e2402d8a1e00b4099809100c606d2013c339004e30cc1a8802f0d120f7ca13402f807a09fc0b98f3e802b0054a2f802f00224efc0f9835106de00d2017c047012200b69e78f38802b005400893bf03e60d446198e7f206a026c8184015802a04cc048868307d200ea00ad03502b63ce2007c01b00560054801800f06160bb481d400f8056400c81e802d0202003c1788fc6805b00ac801874725810056025801b002a401c016802f06164014294810d0a72) (ReplayFast.packedGroup 0 0x2800b001e0004004802b0de1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39024 : (runProg 6 (evenMask 217) (s39024,get4 s39024 0) p39024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [63] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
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
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h75 h82 h83 h85 h89 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s39024 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3832,(R Z7087 u82 82),(R u65 Z20 65)⟩,⟨(R u21 Z1164 21),Z5248,(R Z7706 u89 89),(R u21 Z1164 21)⟩,⟨Z1989,Z5835,Z1989,Z1989⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z6571,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z334,Z4799,(R Z7212 u82 82),Z334⟩,⟨(R u96 Z1440 96),Z5408,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2135,(R Z6028 u68 68),Z2135,Z2135⟩,⟨(R u113 Z2927 113),(R Z6741 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z567,Z4989,(R Z7353 u75 75),Z567⟩,⟨(R u96 Z1604 96),Z5507,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2255 48),(R Z6192 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3093,(R Z6847 u68 68),Z3093,Z3093⟩⟩,⟨⟨Z740,Z5138,Z7468,Z740⟩,⟨Z1822,Z5706,Z1822,Z1822⟩,⟨(R u112 Z2385 112),Z6334,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6955 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3881,Z7133,(R u3 (R u1 Z103 1) 3)⟩,⟨(R u96 Z1235 96),Z5273,Z7741,(R u96 Z1235 96)⟩,⟨Z2017,Z5862,Z2017,Z2017⟩,⟨(R u113 Z2719 113),Z6616,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z377,Z4854,Z7257,Z377⟩,⟨(R u21 Z1481 21),Z5430,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2165,Z6066,Z2165,Z2165⟩,⟨Z2983,(R (R Z6764 u68 68) u75 75),Z2983,Z2983⟩⟩,⟨⟨Z634,Z5052,(R Z7373 u75 75),Z634⟩,⟨(R u96 Z1648 96),Z5563,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2304,Z6228,Z2304,Z2304⟩,⟨Z3145,(R Z6870 u68 68),Z3145,Z3145⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5160,(R Z7523 u82 82),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1866 u68 68),Z5733,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u112 Z2429 112),(R Z6371 u82 82),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3434,Z7007,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z263,Z4320,Z7159,Z263⟩,⟨Z1315,Z5303,Z7773,Z1315⟩,⟨(R u48 Z2041 48),Z5930,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z6668,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z478,Z4910,Z7291,Z478⟩,⟨(R u32 Z1522 32),Z5463,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2185,(R Z6108 u75 75),Z2185,Z2185⟩,⟨Z3005,(R Z6785 u68 68),Z3005,Z3005⟩⟩,⟨⟨Z666,Z5070,(R (R Z7400 u82 82) u89 89),Z666⟩,⟨Z1723,Z5610,Z1723,Z1723⟩,⟨Z2328,(R Z6264 u75 75),Z2328,Z2328⟩,⟨Z3181,Z6899,Z3181,Z3181⟩⟩,⟨⟨Z989,Z5198,(R Z7542 u82 82),Z989⟩,⟨Z1912,Z5764,Z1912,Z1912⟩,⟨(R u112 Z2473 112),(R Z6396 u82 82),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3614,Z7043,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z293,Z4760,(R Z7185 u75 75),Z293⟩,⟨Z1373,Z5362,Z7815,Z1373⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z5976 u68 68) u82 82),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2839 u115 115),(R (R Z6720 u68 68) u89 89),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z505,Z4936,(R (R Z7312 u75 75) u82 82),Z505⟩,⟨(R u96 Z1561 96),Z5490,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2226,Z6144,Z2226,Z2226⟩,⟨(R Z3049 u115 115),(R (R Z6829 u68 68) u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z704,Z5104,(R Z7441 u89 89),Z704⟩,⟨Z1760,Z5649,Z1760,Z1760⟩,⟨Z2345,(R Z6295 u82 82),Z2345,Z2345⟩,⟨Z3235,(R Z6928 u75 75),Z3235,Z3235⟩⟩,⟨⟨(R u21 Z1101 21),Z5227,(R Z7565 u82 82),(R u21 Z1101 21)⟩,⟨(R u54 Z1943 54),Z5803,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u113 Z2509 113),(R Z6528 u89 89),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3719,(R Z7062 u75 75),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R Z7092 u82 82),(R u65 Z30 65)⟩,⟨(R u83 Z1191 83),Z5257,(R Z7711 u89 89),(R u83 Z1191 83)⟩,⟨Z1993,Z5846,Z1993,Z1993⟩,⟨Z2669,Z6578,Z2669,Z2669⟩⟩,⟨⟨Z346,Z4805,(R Z7239 u89 89),Z346⟩,⟨(R u96 Z1450 96),Z5412,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2140,Z6036,Z2140,Z2140⟩,⟨(R Z2942 u89 89),(R Z6747 u68 68),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z588,Z5001,(R Z7358 u75 75),Z588⟩,⟨(R u96 Z1608 96),Z5537,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2269 112),Z6201,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3104,(R Z6853 u68 68),Z3104,Z3104⟩⟩,⟨⟨Z747,Z5142,Z7484,Z747⟩,⟨Z1834,Z5712,Z1834,Z1834⟩,⟨(R u112 Z2389 112),Z6342,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3333,(R Z6985 u89 89),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z159,Z3885,Z7138,Z159⟩,⟨(R u96 Z1242 96),Z5281,Z7752,(R u96 Z1242 96)⟩,⟨Z2021,Z5866,Z2021,Z2021⟩,⟨(R u54 Z2749 54),Z6632,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨(R Z401 u68 68),Z4863,Z7262,(R Z401 u68 68)⟩,⟨Z1485,Z5439,Z1485,Z1485⟩,⟨Z2169,Z6080,Z2169,Z2169⟩,⟨Z2988,(R (R Z6770 u68 68) u75 75),Z2988,Z2988⟩⟩,⟨⟨Z647,Z5058,(R Z7377 u75 75),Z647⟩,⟨(R u96 Z1652 96),Z5579,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2310,(R Z6236 u75 75),Z2310,Z2310⟩,⟨Z3153,(R Z6882 u68 68),Z3153,Z3153⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5173,(R Z7528 u82 82),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1873,Z5743,Z1873,Z1873⟩,⟨(R u112 Z2433 112),(R Z6376 u82 82),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3451,Z7013,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z276,Z4732,Z7169,Z276⟩,⟨Z1327,Z5307,Z7781,Z1327⟩,⟨(R u112 Z2058 112),Z5950,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2815,Z6692,Z2815,Z2815⟩⟩,⟨⟨Z489,Z4916,(R Z7297 u75 75),Z489⟩,⟨(R u32 Z1533 32),Z5472,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2189,(R Z6116 u82 82),Z2189,Z2189⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z6791 u68 68),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z670,Z5078,(R Z7404 u82 82),Z670⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5623,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2332,(R Z6272 u75 75),Z2332,Z2332⟩,⟨(R Z3206 u118 118),Z6907,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z1009,Z5211,(R Z7546 u82 82),Z1009⟩,⟨Z1920,Z5779,Z1920,Z1920⟩,⟨(R u112 Z2477 112),(R Z6496 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3618,Z7047,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z297,Z4770,(R Z7191 u89 89),Z297⟩,⟨(R u83 Z1395 83),Z5370,Z7822,(R u83 Z1395 83)⟩,⟨Z2113,(R Z5994 u68 68),Z2113,Z2113⟩,⟨(R u54 Z2844 54),(R Z6724 u68 68),(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨Z509,Z4955,(R (R Z7317 u75 75) u82 82),Z509⟩,⟨(R u32 Z1575 32),Z5495,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2236,Z6160,Z2236,Z2236⟩,⟨Z3054,(R (R Z6833 u68 68) u89 89),Z3054,Z3054⟩⟩,⟨⟨Z714,Z5110,Z7445,Z714⟩,⟨Z1765,Z5661,Z1765,Z1765⟩,⟨(R u48 Z2350 48),Z6310,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3252,(R Z6932 u82 82),Z3252,Z3252⟩⟩,⟨⟨(R u54 Z1113 54),Z5233,(R Z7690 u89 89),(R u54 Z1113 54)⟩,⟨Z1957,Z5811,Z1957,Z1957⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z6536,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,⟨Z3739,(R Z7067 u75 75),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3873,(R Z7119 u89 89),(R u65 Z68 65)⟩,⟨(R u32 Z1206 32),Z5261,(R Z7720 u89 89),(R u32 Z1206 32)⟩,⟨Z2006,Z5852,Z2006,Z2006⟩,⟨Z2673,Z6592,Z2673,Z2673⟩⟩,⟨⟨(R Z351 u67 67),Z4811,(R Z7247 u89 89),(R Z351 u67 67)⟩,⟨(R u96 Z1457 96),Z5416,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2145,Z6044,Z2145,Z2145⟩,⟨Z2962,(R Z6754 u68 68),Z2962,Z2962⟩⟩,⟨⟨(R (R Z613 u68 68) u75 75),Z5014,(R Z7362 u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨(R u32 Z1631 32),Z5543,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2279 112),Z6206,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3115,(R Z6857 u68 68),Z3115,Z3115⟩⟩,⟨⟨Z765,Z5146,(R (R Z7514 u82 82) u89 89),Z765⟩,⟨Z1844,Z5720,Z1844,Z1844⟩,⟨(R u48 Z2404 48),(R (R Z6358 u82 82) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3341,Z6998,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4148,Z7146,(R u65 Z225 65)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5288,Z7758,(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2025,Z5870,Z2025,Z2025⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z6642,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨(R u65 Z437 65),Z4888,Z7266,(R u65 Z437 65)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5453,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2176,Z6096,Z2176,Z2176⟩,⟨Z2992,(R (R Z6775 u68 68) u75 75),Z2992,Z2992⟩⟩,⟨⟨Z652,Z5062,(R Z7384 u75 75),Z652⟩,⟨(R u96 Z1656 96),Z5584,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2314,(R (R Z6252 u75 75) u89 89),Z2314,Z2314⟩,⟨Z3157,Z6886,Z3157,Z3157⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5183,(R Z7532 u82 82),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z5747,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2437 112),(R Z6386 u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3456,Z7032,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z283,Z4741,(R (R Z7174 u75 75) u82 82),Z283⟩,⟨(R (R Z1354 u82 82) u89 89),Z5312,Z7797,(R (R Z1354 u82 82) u89 89)⟩,⟨(R u112 Z2067 112),(R Z5958 u68 68),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2823,Z6704,Z2823,Z2823⟩⟩,⟨⟨Z496,Z4924,(R Z7301 u75 75),Z496⟩,⟨(R u96 Z1547 96),Z5476,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2203,(R Z6128 u89 89),Z2203,Z2203⟩,⟨Z3031,(R (R Z6797 u68 68) u82 82),Z3031,Z3031⟩⟩,⟨⟨Z679,Z5091,(R Z7409 u82 82),Z679⟩,⟨Z1752,Z5634,Z1752,Z1752⟩,⟨Z2336,(R Z6282 u75 75),Z2336,Z2336⟩,⟨Z3222,(R Z6917 u75 75),Z3222,Z3222⟩⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z5217,(R Z7551 u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R u54 Z1927 54),Z5787,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u112 Z2481 112),(R Z6506 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3656,Z7052,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4775,Z7201,(R u3 Z305 3)⟩,⟨(R u32 Z1419 32),Z5377,Z7851,(R u32 Z1419 32)⟩,⟨Z2121,(R Z6002 u68 68),Z2121,Z2121⟩,⟨Z2872,(R Z6730 u68 68),Z2872,Z2872⟩⟩,⟨⟨Z518,Z4965,(R (R Z7344 u75 75) u89 89),Z518⟩,⟨(R u32 Z1580 32),Z5499,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2240 u75 75),Z6168,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3061,(R (R Z6838 u68 68) u89 89),Z3061,Z3061⟩⟩,⟨⟨Z721,Z5122,Z7454,Z721⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5674,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2360 48),Z6315,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3261,Z6939,Z3261,Z3261⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5239,(R Z7697 u89 89),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1972,Z5816,Z1972,Z1972⟩,⟨(R (R Z2574 u82 82) u118 118),Z6548,(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3760,Z7075,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3877,(R Z7124 u89 89),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u32 Z1216 32),Z5265,(R Z7731 u89 89),(R u32 Z1216 32)⟩,⟨Z2013,Z5857,Z2013,Z2013⟩,⟨(R Z2677 u115 115),Z6602,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z356,Z4831,Z7253,Z356⟩,⟨Z1476,Z5423,Z1476,Z1476⟩,⟨Z2156,(R Z6058 u89 89),Z2156,Z2156⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z6760 u68 68),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z618,Z5025,(R Z7368 u75 75),Z618⟩,⟨(R u96 Z1644 96),Z5555,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2287 112),Z6218,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z6862 u68 68),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z775 u75 75),Z5153,(R (R Z7519 u82 82) u89 89),(R Z775 u75 75)⟩,⟨Z1850,Z5727,Z1850,Z1850⟩,⟨(R u48 Z2409 48),(R Z6364 u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3395,Z7002,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4224,Z7151,(R u65 Z238 65)⟩,⟨Z1307,Z5293,Z7766,Z1307⟩,⟨(R u48 Z2032 48),Z5887,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2795,Z6652,Z2795,Z2795⟩⟩,⟨⟨Z459,Z4903,Z7280,Z459⟩,⟨(R (R Z1517 u85 85) u89 89),Z5459,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2180,Z6102,Z2180,Z2180⟩,⟨Z2996,(R (R Z6779 u68 68) u82 82),Z2996,Z2996⟩⟩,⟨⟨Z657,Z5066,(R Z7394 u75 75),Z657⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5597,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2319,(R Z6256 u75 75),Z2319,Z2319⟩,⟨(R u54 Z3166 54),Z6893,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5188,(R Z7537 u82 82),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1905,Z5751,Z1905,Z1905⟩,⟨(R u48 Z2466 48),(R Z6391 u82 82),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3510,(R Z7037 u75 75),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z289,Z4753,(R Z7180 u75 75),Z289⟩,⟨(R (R Z1358 u82 82) u89 89),Z5323,Z7806,(R (R Z1358 u82 82) u89 89)⟩,⟨(R u112 Z2074 112),(R (R Z5966 u68 68) u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2834 u115 115),(R Z6713 u68 68),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z501,Z4932,(R Z7306 u75 75),Z501⟩,⟨(R u96 Z1557 96),Z5480,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2212,Z6136,Z2212,Z2212⟩,⟨Z3041,(R (R Z6802 u68 68) u82 82),Z3041,Z3041⟩⟩,⟨⟨Z695,Z5098,(R Z7436 u89 89),Z695⟩,⟨Z1756,Z5641,Z1756,Z1756⟩,⟨Z2341,(R Z6290 u75 75),Z2341,Z2341⟩,⟨Z3229,(R Z6923 u75 75),Z3229,Z3229⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5221,(R Z7561 u82 82),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u54 Z1934 54),Z5796,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u112 Z2485 112),(R Z6518 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3708,(R Z7058 u75 75),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z309,Z4781,(R Z7207 u82 82),Z309⟩,⟨(R u32 Z1426 32),Z5388,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2130,(R Z6018 u68 68),Z2130,Z2130⟩,⟨Z2891,(R (R Z6737 u68 68) u89 89),Z2891,Z2891⟩⟩,⟨⟨(R u3 Z529 3),Z4982,(R (R Z7349 u75 75) u89 89),(R u3 Z529 3)⟩,⟨(R u96 Z1600 96),Z5503,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2248 48),Z6176,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3077,(R Z6842 u68 68),Z3077,Z3077⟩⟩,⟨⟨Z736,Z5128,Z7459,Z736⟩,⟨(R (R Z1815 u67 67) u115 115),Z5696,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2375 112),Z6322,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6950 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1148,Z5243,(R Z7702 u89 89),Z1148⟩,⟨Z1978,Z5831,Z1978,Z1978⟩,⟨Z2647,Z6564,Z2647,Z2647⟩,⟨Z3764,Z7081,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R Z7088 u82 82),(R u65 Z21 65)⟩,⟨(R Z1173 u19 19),Z5253,(R Z7708 u89 89),(R Z1173 u19 19)⟩,⟨Z1990,Z5836,Z1990,Z1990⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6572,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z335,Z4800,(R Z7213 u82 82),Z335⟩,⟨(R u96 Z1444 96),Z5409,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2136,Z6030,Z2136,Z2136⟩,⟨(R u113 Z2930 113),(R Z6742 u68 68),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z573,Z4992,(R Z7354 u75 75),Z573⟩,⟨(R u96 Z1605 96),Z5508,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2259 48),Z6194,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3099,(R Z6848 u68 68),Z3099,Z3099⟩⟩,⟨⟨Z741,Z5139,Z7471,Z741⟩,⟨Z1824,Z5707,Z1824,Z1824⟩,⟨(R u112 Z2386 112),Z6336,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6956 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3882,Z7134,(R u3 Z146 3)⟩,⟨(R u96 Z1236 96),Z5277,Z7747,(R u96 Z1236 96)⟩,⟨Z2018,Z5863,Z2018,Z2018⟩,⟨(R u113 Z2724 113),Z6620,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z378,Z4858,Z7258,Z378⟩,⟨Z1482,Z5432,Z1482,Z1482⟩,⟨Z2166,Z6068,Z2166,Z2166⟩,⟨Z2984,(R (R (R Z6765 u68 68) u75 75) u82 82),Z2984,Z2984⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5053,(R Z7374 u75 75),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1649 96),Z5564,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2305,Z6230,Z2305,Z2305⟩,⟨Z3146,(R Z6878 u68 68),Z3146,Z3146⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5161,(R Z7524 u82 82),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1869 u68 68),Z5738,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u112 Z2430 112),(R Z6372 u82 82),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3436,Z7008,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z267,Z4512,Z7161,Z267⟩,⟨Z1316,Z5304,Z7774,Z1316⟩,⟨(R u48 Z2047 48),Z5938,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z6670,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4911,Z7292,(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1523 32),Z5464,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2186,Z6110,Z2186,Z2186⟩,⟨Z3006,(R Z6786 u68 68),Z3006,Z3006⟩⟩,⟨⟨Z667,Z5071,(R Z7401 u82 82),Z667⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5615,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨Z2329,(R Z6266 u75 75),Z2329,Z2329⟩,⟨Z3190,Z6900,Z3190,Z3190⟩⟩,⟨⟨Z1002,Z5203,(R Z7543 u82 82),Z1002⟩,⟨Z1917,Z5765,Z1917,Z1917⟩,⟨(R u112 Z2474 112),(R Z6398 u82 82),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3615,Z7044,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z294,Z4763,(R Z7186 u75 75),Z294⟩,⟨Z1376,Z5363,Z7816,Z1376⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R Z5986 u68 68) u89 89),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2840,(R Z6721 u68 68),Z2840,Z2840⟩⟩,⟨⟨Z506,Z4942,(R (R Z7313 u75 75) u82 82),Z506⟩,⟨Z1570,Z5491,Z1570,Z1570⟩,⟨Z2227,Z6148,Z2227,Z2227⟩,⟨(R Z3050 u115 115),(R (R Z6830 u68 68) u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z705,Z5105,(R Z7442 u89 89),Z705⟩,⟨Z1761,Z5652,Z1761,Z1761⟩,⟨Z2346,(R Z6296 u82 82),Z2346,Z2346⟩,⟨Z3236,(R Z6929 u75 75),Z3236,Z3236⟩⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z5230,(R Z7566 u82 82),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z1951,Z5805,Z1951,Z1951⟩,⟨(R u113 Z2515 113),(R Z6530 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3724,(R Z7064 u75 75),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3862,(R Z7093 u82 82),(R u65 Z32 65)⟩,⟨(R u83 Z1192 83),Z5258,(R Z7712 u89 89),(R u83 Z1192 83)⟩,⟨Z1996,Z5847,Z1996,Z1996⟩,⟨Z2670,Z6580,Z2670,Z2670⟩⟩,⟨⟨(R Z347 u67 67),Z4806,(R Z7240 u89 89),(R Z347 u67 67)⟩,⟨(R u96 Z1451 96),Z5413,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2141,(R Z6038 u75 75),Z2141,Z2141⟩,⟨Z2946,(R (R Z6748 u68 68) u75 75),Z2946,Z2946⟩⟩,⟨⟨Z590,Z5002,(R Z7359 u75 75),Z590⟩,⟨(R u32 Z1627 32),Z5538,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2273 112),Z6202,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3105,(R Z6854 u68 68),Z3105,Z3105⟩⟩,⟨⟨Z748,Z5143,Z7485,Z748⟩,⟨Z1839,Z5713,Z1839,Z1839⟩,⟨(R u112 Z2390 112),Z6344,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3335,(R Z6990 u89 89),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z160,Z3886,Z7142,Z160⟩,⟨(R u96 Z1244 96),Z5282,Z7753,(R u96 Z1244 96)⟩,⟨Z2022,Z5867,Z2022,Z2022⟩,⟨(R u54 Z2750 54),Z6637,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z403,Z4868,Z7263,Z403⟩,⟨(R u21 Z1486 21),Z5440,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2170,Z6088,Z2170,Z2170⟩,⟨Z2989,(R (R Z6771 u68 68) u75 75),Z2989,Z2989⟩⟩,⟨⟨Z648,Z5059,(R Z7379 u75 75),Z648⟩,⟨(R u96 Z1653 96),Z5581,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2311,(R (R Z6238 u75 75) u82 82),Z2311,Z2311⟩,⟨Z3154,(R Z6883 u68 68),Z3154,Z3154⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5177,(R Z7529 u82 82),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z5744,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2434 112),(R Z6377 u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3452,Z7018,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z277,Z4733,Z7170,Z277⟩,⟨Z1330,Z5308,Z7793,Z1330⟩,⟨(R u112 Z2061 112),Z5951,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2817,Z6696,Z2817,Z2817⟩⟩,⟨⟨Z491,Z4919,(R Z7298 u75 75),Z491⟩,⟨(R u32 Z1534 32),Z5473,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2191,(R Z6125 u89 89),Z2191,Z2191⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z6792 u68 68),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z671,Z5083,(R Z7405 u82 82),Z671⟩,⟨Z1749,Z5625,Z1749,Z1749⟩,⟨Z2333,(R Z6278 u75 75),Z2333,Z2333⟩,⟨(R Z3208 u118 118),Z6908,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z1014 u19 19),Z5212,(R Z7548 u82 82),(R Z1014 u19 19)⟩,⟨Z1922,Z5784,Z1922,Z1922⟩,⟨(R u112 Z2478 112),(R Z6498 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3619,Z7049,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z298,Z4771,Z7192,Z298⟩,⟨(R u83 Z1404 83),Z5371,Z7827,(R u83 Z1404 83)⟩,⟨Z2115,(R Z5996 u68 68),Z2115,Z2115⟩,⟨(R u54 Z2852 54),(R Z6727 u68 68),(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨Z510,Z4957,(R (R Z7318 u75 75) u82 82),Z510⟩,⟨(R u32 Z1576 32),Z5496,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2237 u75 75),Z6162,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3055,(R (R Z6835 u68 68) u89 89),Z3055,Z3055⟩⟩,⟨⟨Z715,Z5116,Z7446,Z715⟩,⟨Z1770,Z5670,Z1770,Z1770⟩,⟨(R u48 Z2351 48),Z6312,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3258,(R Z6935 u89 89),Z3258,Z3258⟩⟩,⟨⟨(R u54 Z1114 54),Z5234,(R Z7693 u89 89),(R u54 Z1114 54)⟩,⟨Z1959,Z5812,Z1959,Z1959⟩,⟨(R u113 Z2550 113),Z6540,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3741,(R Z7068 u82 82),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3874,(R Z7120 u89 89),(R u65 Z70 65)⟩,⟨(R u32 Z1209 32),Z5262,(R Z7727 u89 89),(R u32 Z1209 32)⟩,⟨Z2007,Z5853,Z2007,Z2007⟩,⟨Z2674,Z6596,Z2674,Z2674⟩⟩,⟨⟨(R Z352 u67 67),Z4812,Z7248,(R Z352 u67 67)⟩,⟨(R u96 Z1458 96),Z5417,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2146,(R Z6045 u82 82),Z2146,Z2146⟩,⟨Z2965,(R Z6755 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R Z614 u75 75),Z5015,(R Z7363 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1636 32),Z5547,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2281 112),Z6208,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3121,(R Z6859 u68 68),Z3121,Z3121⟩⟩,⟨⟨(R Z772 u75 75),Z5147,(R (R Z7515 u82 82) u89 89),(R Z772 u75 75)⟩,⟨Z1845,Z5721,Z1845,Z1845⟩,⟨(R u48 Z2405 48),(R (R Z6360 u82 82) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3392,Z6999,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4172,Z7148,(R u65 Z227 65)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5289,Z7763,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2027,Z5871,Z2027,Z2027⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z6644,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨(R u65 Z441 65),Z4893,Z7269,(R u65 Z441 65)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5455,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2177,Z6098,Z2177,Z2177⟩,⟨Z2993,(R (R Z6776 u68 68) u75 75),Z2993,Z2993⟩⟩,⟨⟨Z653,Z5063,(R Z7385 u75 75),Z653⟩,⟨(R u96 Z1657 96),Z5585,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2315,(R Z6253 u75 75),Z2315,Z2315⟩,⟨Z3158,(R Z6887 u82 82),Z3158,Z3158⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5184,(R Z7533 u82 82),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1899,Z5748,Z1899,Z1899⟩,⟨(R u48 Z2457 48),(R Z6388 u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3458,Z7034,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z284,Z4742,(R (R Z7177 u75 75) u89 89),Z284⟩,⟨(R (R Z1355 u82 82) u89 89),Z5317,Z7800,(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2070 112),(R Z5960 u68 68),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2827,Z6708,Z2827,Z2827⟩⟩,⟨⟨Z497,Z4926,(R Z7303 u75 75),Z497⟩,⟨(R u96 Z1548 96),Z5477,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2204,Z6130,Z2204,Z2204⟩,⟨Z3032,(R (R Z6798 u68 68) u82 82),Z3032,Z3032⟩⟩,⟨⟨Z680,Z5093,(R Z7410 u82 82),Z680⟩,⟨Z1753,Z5635,Z1753,Z1753⟩,⟨Z2338,(R Z6283 u75 75),Z2338,Z2338⟩,⟨Z3223,(R (R Z6918 u75 75) u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u21 Z1044 21),Z5218,(R Z7553 u82 82),(R u21 Z1044 21)⟩,⟨(R u54 Z1930 54),Z5788,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u112 Z2482 112),(R Z6508 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3658,(R Z7053 u75 75),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u3 Z306 3),Z4776,(R (R Z7204 u82 82) u89 89),(R u3 Z306 3)⟩,⟨(R u32 Z1420 32),Z5380,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2122,(R Z6004 u68 68),Z2122,Z2122⟩,⟨Z2885,(R Z6731 u68 68),Z2885,Z2885⟩⟩,⟨⟨Z519,Z4969,(R (R Z7345 u75 75) u89 89),Z519⟩,⟨(R u32 Z1581 32),Z5500,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2241 u75 75),(R Z6170 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3066,(R Z6839 u68 68),Z3066,Z3066⟩⟩,⟨⟨Z723,Z5123,Z7455,Z723⟩,⟨Z1796,Z5678,Z1796,Z1796⟩,⟨(R u48 Z2361 48),Z6316,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3262,Z6945,Z3262,Z3262⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5240,(R Z7698 u89 89),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z1974 u118 118),Z5819,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2628,Z6556,Z2628,Z2628⟩,⟨Z3761,Z7076,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3878,(R Z7125 u89 89),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u32 Z1218 32),Z5266,Z7733,(R u32 Z1218 32)⟩,⟨Z2014,Z5858,Z2014,Z2014⟩,⟨(R Z2678 u115 115),Z6604,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z357,Z4848,Z7254,Z357⟩,⟨(R u21 Z1477 21),Z5426,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2159,(R Z6060 u89 89),Z2159,Z2159⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z6761 u68 68),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z621,Z5027,(R Z7369 u75 75),Z621⟩,⟨(R u96 Z1645 96),Z5557,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2295,Z6220,Z2295,Z2295⟩,⟨Z3133,(R Z6865 u68 68),Z3133,Z3133⟩⟩,⟨⟨Z777,Z5156,(R (R Z7520 u82 82) u89 89),Z777⟩,⟨Z1852,Z5728,Z1852,Z1852⟩,⟨(R u48 Z2410 48),(R Z6365 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3397,Z7003,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z247,Z4236,Z7152,Z247⟩,⟨Z1311,Z5298,Z7767,Z1311⟩,⟨(R u48 Z2035 48),Z5895,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2796,Z6660,Z2796,Z2796⟩⟩,⟨⟨Z471,Z4904,Z7281,Z471⟩,⟨(R (R Z1518 u85 85) u89 89),Z5460,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2182,Z6103,Z2182,Z2182⟩,⟨Z2997,(R (R Z6782 u68 68) u89 89),Z2997,Z2997⟩⟩,⟨⟨Z660,Z5067,(R Z7395 u75 75),Z660⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5601,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2320,(R Z6258 u75 75),Z2320,Z2320⟩,⟨(R u54 Z3167 54),Z6894,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5189,(R Z7538 u82 82),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1906,Z5752,Z1906,Z1906⟩,⟨(R u48 Z2467 48),(R Z6392 u82 82),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3536,Z7038,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z290,Z4754,(R Z7181 u75 75),Z290⟩,⟨(R Z1359 u82 82),Z5324,Z7807,(R Z1359 u82 82)⟩,⟨Z2083,(R (R Z5968 u68 68) u75 75),Z2083,Z2083⟩,⟨(R Z2835 u115 115),(R (R Z6715 u68 68) u75 75),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z502,Z4933,(R (R (R Z7309 u75 75) u82 82) u89 89),Z502⟩,⟨(R u96 Z1558 96),Z5484,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2217,Z6138,Z2217,Z2217⟩,⟨Z3044,(R (R Z6803 u68 68) u82 82),Z3044,Z3044⟩⟩,⟨⟨Z697,Z5100,(R Z7437 u89 89),Z697⟩,⟨Z1757,Z5643,Z1757,Z1757⟩,⟨Z2342,(R Z6292 u75 75),Z2342,Z2342⟩,⟨Z3232,(R Z6924 u75 75),Z3232,Z3232⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5222,(R Z7562 u82 82),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u54 Z1936 54),Z5798,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u112 Z2487 112),(R Z6520 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3710,(R Z7059 u75 75),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z310,Z4782,(R Z7208 u82 82),Z310⟩,⟨(R u32 Z1430 32),Z5393,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2131,(R Z6020 u68 68),Z2131,Z2131⟩,⟨(R Z2892 u118 118),(R Z6738 u68 68),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u3 Z530 3),Z4984,(R (R Z7350 u75 75) u89 89),(R u3 Z530 3)⟩,⟨(R u96 Z1601 96),Z5504,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2249 48),(R Z6178 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3078,(R Z6844 u68 68),Z3078,Z3078⟩⟩,⟨⟨Z737,Z5132,Z7462,Z737⟩,⟨(R (R Z1817 u67 67) u115 115),Z5700,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2376 112),Z6324,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6951 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u21 Z1151 21),Z5244,(R Z7703 u89 89),(R u21 Z1151 21)⟩,⟨Z1980,Z5832,Z1980,Z1980⟩,⟨Z2648,Z6566,Z2648,Z2648⟩,⟨Z3829,(R (R Z7084 u82 82) u89 89),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R Z7089 u82 82),(R u65 Z23 65)⟩,⟨(R u83 Z1180 83),Z5254,(R Z7709 u89 89),(R u83 Z1180 83)⟩,⟨Z1991,Z5837,Z1991,Z1991⟩,⟨Z2667,Z6574,Z2667,Z2667⟩⟩,⟨⟨Z336,Z4802,(R Z7214 u82 82),Z336⟩,⟨(R u96 Z1445 96),Z5410,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2138,Z6032,Z2138,Z2138⟩,⟨(R u113 Z2933 113),(R Z6744 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z574,Z4996,(R Z7355 u75 75),Z574⟩,⟨(R u96 Z1606 96),Z5514,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2260 48),Z6196,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3101,(R Z6849 u68 68),Z3101,Z3101⟩⟩,⟨⟨Z742,Z5140,Z7473,Z742⟩,⟨Z1828,Z5709,Z1828,Z1828⟩,⟨(R u112 Z2387 112),Z6338,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6983 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3883,Z7136,(R u3 Z147 3)⟩,⟨(R u96 Z1238 96),Z5278,Z7750,(R u96 Z1238 96)⟩,⟨Z2019,Z5864,Z2019,Z2019⟩,⟨(R (R Z2731 u85 85) u118 118),Z6624,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z379,Z4861,Z7259,Z379⟩,⟨(R u21 Z1483 21),Z5434,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2167,Z6074,Z2167,Z2167⟩,⟨Z2985,(R (R (R Z6768 u68 68) u75 75) u89 89),Z2985,Z2985⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5056,(R Z7375 u75 75),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1650 96),Z5565,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2306,Z6232,Z2306,Z2306⟩,⟨Z3151,(R Z6879 u68 68),Z3151,Z3151⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5163,(R Z7525 u82 82),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1870 u68 68),Z5741,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u112 Z2431 112),(R Z6373 u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3437,Z7009,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4536,Z7167,(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1317,Z5305,Z7775,Z1317⟩,⟨(R u48 Z2048 48),Z5942,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z6672,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z486,Z4912,(R (R Z7293 u75 75) u82 82),Z486⟩,⟨(R u32 Z1531 32),Z5467,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2187,Z6112,Z2187,Z2187⟩,⟨Z3009,(R Z6789 u68 68),Z3009,Z3009⟩⟩,⟨⟨Z668,Z5072,(R Z7402 u82 82),Z668⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5618,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2330,(R Z6268 u75 75),Z2330,Z2330⟩,⟨Z3191,(R Z6901 u75 75),Z3191,Z3191⟩⟩,⟨⟨Z1004,Z5208,(R Z7544 u82 82),Z1004⟩,⟨Z1918,Z5767,Z1918,Z1918⟩,⟨(R u112 Z2475 112),(R Z6400 u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3616,Z7045,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z295,Z4767,(R Z7187 u75 75),Z295⟩,⟨Z1379,Z5368,Z7817,Z1379⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z5990 u68 68),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u54 Z2841 54),(R Z6722 u68 68),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z507,Z4948,(R (R Z7314 u75 75) u82 82),Z507⟩,⟨(R u32 Z1573 32),Z5492,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2229,Z6156,Z2229,Z2229⟩,⟨(R Z3051 u115 115),(R (R Z6831 u68 68) u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z706,Z5106,(R Z7443 u89 89),Z706⟩,⟨Z1762,Z5653,Z1762,Z1762⟩,⟨Z2347,(R Z6306 u89 89),Z2347,Z2347⟩,⟨Z3248,(R Z6930 u75 75),Z3248,Z3248⟩⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5231,(R Z7688 u89 89),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1954,Z5807,Z1954,Z1954⟩,⟨(R u113 Z2516 113),(R Z6532 u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3733,(R Z7065 u75 75),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3863,(R Z7094 u82 82),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u83 Z1193 83),Z5259,(R Z7714 u89 89),(R u83 Z1193 83)⟩,⟨Z2002,Z5848,Z2002,Z2002⟩,⟨Z2671,Z6588,Z2671,Z2671⟩⟩,⟨⟨(R Z348 u67 67),Z4807,(R Z7242 u89 89),(R Z348 u67 67)⟩,⟨(R u96 Z1452 96),Z5414,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2142,(R Z6040 u75 75),Z2142,Z2142⟩,⟨Z2958,(R (R Z6750 u68 68) u82 82),Z2958,Z2958⟩⟩,⟨⟨Z591,Z5003,(R Z7360 u75 75),Z591⟩,⟨(R u32 Z1628 32),Z5540,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2274 112),Z6203,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3108,(R Z6855 u68 68),Z3108,Z3108⟩⟩,⟨⟨Z749,Z5144,(R (R Z7512 u82 82) u89 89),Z749⟩,⟨Z1840,Z5716,Z1840,Z1840⟩,⟨(R u48 Z2402 48),Z6346,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3337,Z6994,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z161,Z3984,Z7144,Z161⟩,⟨(R u96 Z1245 96),Z5283,Z7755,(R u96 Z1245 96)⟩,⟨Z2023,Z5868,Z2023,Z2023⟩,⟨(R u54 Z2754 54),Z6639,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨(R Z404 u68 68),Z4874,Z7264,(R Z404 u68 68)⟩,⟨Z1502,Z5441,Z1502,Z1502⟩,⟨Z2171,Z6090,Z2171,Z2171⟩,⟨Z2990,(R (R Z6772 u68 68) u75 75),Z2990,Z2990⟩⟩,⟨⟨Z650,Z5060,(R Z7380 u75 75),Z650⟩,⟨(R u96 Z1654 96),Z5582,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2312,(R (R Z6240 u75 75) u82 82),Z2312,Z2312⟩,⟨Z3155,Z6884,Z3155,Z3155⟩⟩,⟨⟨Z894,Z5178,(R Z7530 u82 82),Z894⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z5745,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2435 112),(R Z6379 u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3454,Z7019,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z281,Z4734,Z7172,Z281⟩,⟨Z1349,Z5309,Z7795,Z1349⟩,⟨(R u112 Z2064 112),(R Z5954 u68 68),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2821,Z6698,Z2821,Z2821⟩⟩,⟨⟨Z492,Z4920,(R Z7299 u75 75),Z492⟩,⟨(R u32 Z1535 32),Z5474,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2201,(R Z6126 u89 89),Z2201,Z2201⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z6795 u68 68) u82 82) u89 89),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z676,Z5084,(R Z7407 u82 82),Z676⟩,⟨Z1750,Z5632,Z1750,Z1750⟩,⟨Z2334,(R Z6280 u75 75),Z2334,Z2334⟩,⟨(R Z3210 u118 118),Z6909,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u83 Z1022 83),Z5213,(R Z7549 u82 82),(R u83 Z1022 83)⟩,⟨Z1923,Z5785,Z1923,Z1923⟩,⟨(R u112 Z2479 112),(R Z6500 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3620,Z7050,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z299,Z4773,Z7195,Z299⟩,⟨(R (R Z1409 u75 75) u89 89),Z5372,Z7828,(R (R Z1409 u75 75) u89 89)⟩,⟨Z2116,(R Z5998 u68 68),Z2116,Z2116⟩,⟨(R u54 Z2853 54),(R Z6728 u68 68),(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z511,Z4959,(R (R Z7319 u75 75) u82 82),Z511⟩,⟨(R u32 Z1578 32),Z5497,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2238 u75 75),Z6164,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3056,(R (R Z6836 u68 68) u89 89),Z3056,Z3056⟩⟩,⟨⟨Z719,Z5118,Z7452,Z719⟩,⟨(R u3 Z1774 3),Z5671,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2352 48),Z6313,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3259,Z6936,Z3259,Z3259⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5236,(R Z7695 u89 89),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1968,Z5813,Z1968,Z1968⟩,⟨(R u113 Z2551 113),Z6542,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3758,(R Z7071 u89 89),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3875,(R Z7121 u89 89),(R (R Z87 u68 68) u82 82)⟩,⟨(R u32 Z1212 32),Z5263,(R Z7729 u89 89),(R u32 Z1212 32)⟩,⟨Z2009,Z5855,Z2009,Z2009⟩,⟨(R Z2675 u115 115),Z6598,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z353,Z4817,Z7249,Z353⟩,⟨Z1466,Z5420,Z1466,Z1466⟩,⟨Z2150,(R Z6046 u82 82),Z2150,Z2150⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z6756 u68 68),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5016,(R Z7364 u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u32 Z1642 32),Z5550,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2285 112),Z6210,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z6860 u68 68),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z773 u75 75),Z5148,(R (R Z7516 u82 82) u89 89),(R Z773 u75 75)⟩,⟨Z1846,Z5722,Z1846,Z1846⟩,⟨(R u48 Z2407 48),(R Z6361 u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3393,Z7000,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4200,Z7149,(R u65 Z231 65)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5290,Z7764,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2028,Z5872,Z2028,Z2028⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z6648,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨(R u65 Z450 65),Z4900,Z7271,(R u65 Z450 65)⟩,⟨(R Z1515 u89 89),Z5456,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2178,Z6100,Z2178,Z2178⟩,⟨Z2994,(R (R Z6777 u68 68) u75 75),Z2994,Z2994⟩⟩,⟨⟨Z654,Z5064,(R Z7392 u75 75),Z654⟩,⟨(R u96 Z1658 96),Z5586,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2316,(R Z6254 u75 75),Z2316,Z2316⟩,⟨(R u54 Z3163 54),(R Z6890 u89 89),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5185,(R Z7535 u82 82),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1900,Z5749,Z1900,Z1900⟩,⟨(R u48 Z2458 48),(R Z6389 u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3460,Z7035,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z286,Z4750,(R Z7178 u75 75),Z286⟩,⟨(R Z1356 u89 89),Z5320,Z7802,(R Z1356 u89 89)⟩,⟨(R u112 Z2071 112),(R Z5962 u68 68),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2828,Z6710,Z2828,Z2828⟩⟩,⟨⟨Z498,Z4927,(R Z7304 u75 75),Z498⟩,⟨(R u96 Z1549 96),Z5478,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2205,Z6132,Z2205,Z2205⟩,⟨Z3035,(R (R Z6799 u68 68) u82 82),Z3035,Z3035⟩⟩,⟨⟨Z692,Z5095,(R Z7434 u89 89),Z692⟩,⟨Z1754,Z5636,Z1754,Z1754⟩,⟨Z2339,(R Z6284 u75 75),Z2339,Z2339⟩,⟨Z3225,(R (R Z6921 u75 75) u89 89),Z3225,Z3225⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5219,(R Z7554 u82 82),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1931,Z5792,Z1931,Z1931⟩,⟨(R u112 Z2483 112),(R Z6510 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3660,(R (R Z7054 u75 75) u82 82),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u3 Z307 3),Z4779,(R Z7205 u82 82),(R u3 Z307 3)⟩,⟨(R u32 Z1424 32),Z5381,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2125,(R Z6008 u68 68),Z2125,Z2125⟩,⟨(R Z2887 u118 118),(R (R Z6732 u68 68) u75 75),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R u3 Z520 3),Z4980,(R (R Z7346 u75 75) u89 89),(R u3 Z520 3)⟩,⟨(R u32 Z1582 32),Z5501,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2243 48),(R Z6172 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3068,(R Z6840 u68 68),Z3068,Z3068⟩⟩,⟨⟨Z724,Z5125,Z7457,Z724⟩,⟨(R Z1812 u115 115),Z5679,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2362 48),Z6318,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3264,(R (R Z6948 u82 82) u89 89),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5241,(R Z7699 u89 89),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R Z1976 u118 118),Z5828,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2645,Z6558,Z2645,Z2645⟩,⟨Z3762,Z7078,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3879,Z7129,(R u3 (R u1 Z99 1) 3)⟩,⟨(R u32 Z1221 32),Z5267,Z7735,(R u32 Z1221 32)⟩,⟨Z2015,Z5859,Z2015,Z2015⟩,⟨(R Z2679 u115 115),Z6606,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z372,Z4850,Z7255,Z372⟩,⟨Z1478,Z5427,Z1478,Z1478⟩,⟨Z2162,Z6062,Z2162,Z2162⟩,⟨Z2978,(R Z6762 u68 68),Z2978,Z2978⟩⟩,⟨⟨Z622,Z5045,(R Z7370 u75 75),Z622⟩,⟨(R u96 Z1646 96),Z5561,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2300,Z6222,Z2300,Z2300⟩,⟨Z3139,(R Z6866 u68 68),Z3139,Z3139⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5158,(R (R Z7521 u82 82) u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1856,Z5730,Z1856,Z1856⟩,⟨(R u48 Z2411 48),(R Z6366 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3399,Z7005,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z261,Z4240,Z7155,Z261⟩,⟨Z1312,Z5299,Z7768,Z1312⟩,⟨(R u48 Z2038 48),Z5914,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2797,Z6662,Z2797,Z2797⟩⟩,⟨⟨Z472,Z4906,Z7288,Z472⟩,⟨(R u32 Z1520 32),Z5461,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2183,Z6104,Z2183,Z2183⟩,⟨Z2998,(R Z6783 u68 68),Z2998,Z2998⟩⟩,⟨⟨Z663,Z5068,(R Z7396 u75 75),Z663⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5602,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2326,(R Z6260 u75 75),Z2326,Z2326⟩,⟨(R u54 Z3175 54),Z6897,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5192,(R Z7539 u82 82),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1907,Z5757,Z1907,Z1907⟩,⟨(R u48 Z2471 48),(R Z6393 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3564,(R Z7039 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z291,Z4757,(R Z7182 u75 75),Z291⟩,⟨Z1360,Z5325,Z7812,Z1360⟩,⟨Z2084,(R Z5970 u68 68),Z2084,Z2084⟩,⟨(R Z2836 u115 115),(R Z6716 u68 68),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z503,Z4934,(R (R Z7310 u75 75) u82 82),Z503⟩,⟨(R u96 Z1559 96),Z5486,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2218,Z6140,Z2218,Z2218⟩,⟨(R Z3046 u115 115),(R (R Z6804 u68 68) u82 82),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z702,Z5101,(R Z7438 u89 89),Z702⟩,⟨Z1758,Z5647,Z1758,Z1758⟩,⟨Z2343,(R Z6293 u82 82),Z2343,Z2343⟩,⟨Z3233,(R Z6925 u75 75),Z3233,Z3233⟩⟩,⟨⟨Z1095,Z5224,(R Z7563 u82 82),Z1095⟩,⟨Z1937,Z5799,Z1937,Z1937⟩,⟨(R u113 Z2507 113),(R Z6522 u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3715,(R Z7060 u75 75),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u3 Z319 3),Z4783,(R Z7209 u82 82),(R u3 Z319 3)⟩,⟨(R u32 Z1431 32),Z5394,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2133,(R Z6024 u68 68),Z2133,Z2133⟩,⟨(R u113 Z2921 113),(R Z6739 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,Z4985,(R (R Z7351 u75 75) u89 89),Z531⟩,⟨(R u96 Z1602 96),Z5505,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2253 48),(R Z6180 u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3080,(R Z6845 u68 68),Z3080,Z3080⟩⟩,⟨⟨Z738,Z5133,Z7465,Z738⟩,⟨Z1818,Z5703,Z1818,Z1818⟩,⟨(R u112 Z2377 112),Z6326,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6952 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u21 Z1152 21),Z5245,(R Z7704 u89 89),(R u21 Z1152 21)⟩,⟨Z1981,Z5833,Z1981,Z1981⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z6568,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3830,(R Z7085 u82 82),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R Z7091 u82 82),(R u65 Z28 65)⟩,⟨(R u83 Z1181 83),Z5256,(R Z7710 u89 89),(R u83 Z1181 83)⟩,⟨Z1992,Z5845,Z1992,Z1992⟩,⟨Z2668,Z6576,Z2668,Z2668⟩⟩,⟨⟨Z342,Z4804,(R Z7238 u89 89),Z342⟩,⟨(R u96 Z1446 96),Z5411,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2139,Z6034,Z2139,Z2139⟩,⟨(R u113 Z2936 113),(R Z6745 u68 68),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z581,Z5000,(R Z7356 u75 75),Z581⟩,⟨(R u96 Z1607 96),Z5534,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2261 48),Z6200,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3103,(R Z6852 u68 68),Z3103,Z3103⟩⟩,⟨⟨Z743,Z5141,Z7478,Z743⟩,⟨Z1830,Z5711,Z1830,Z1830⟩,⟨(R u112 Z2388 112),Z6340,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3331,(R Z6984 u89 89),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z158,Z3884,Z7137,Z158⟩,⟨(R u96 Z1241 96),Z5280,Z7751,(R u96 Z1241 96)⟩,⟨Z2020,Z5865,Z2020,Z2020⟩,⟨(R u54 Z2748 54),Z6628,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z382,Z4862,Z7261,Z382⟩,⟨(R u21 Z1484 21),Z5436,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2168,Z6076,Z2168,Z2168⟩,⟨Z2986,(R (R Z6769 u68 68) u75 75),Z2986,Z2986⟩⟩,⟨⟨Z645,Z5057,(R Z7376 u75 75),Z645⟩,⟨(R u96 Z1651 96),Z5577,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2308,(R Z6234 u75 75),Z2308,Z2308⟩,⟨Z3152,(R Z6880 u68 68),Z3152,Z3152⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5167,(R Z7527 u82 82),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1871,Z5742,Z1871,Z1871⟩,⟨(R u112 Z2432 112),(R Z6375 u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3439,Z7010,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4720,Z7168,(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1325,Z5306,Z7780,Z1325⟩,⟨(R u48 Z2050 48),Z5946,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z6690,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z488,Z4915,(R (R Z7296 u75 75) u89 89),Z488⟩,⟨(R u32 Z1532 32),Z5471,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2188,(R Z6114 u82 82),Z2188,Z2188⟩,⟨Z3018,(R Z6790 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z669,Z5077,(R Z7403 u82 82),Z669⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5621,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2331,(R Z6270 u75 75),Z2331,Z2331⟩,⟨(R Z3205 u118 118),(R Z6903 u82 82),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z1005,Z5209,(R Z7545 u82 82),Z1005⟩,⟨Z1919,Z5772,Z1919,Z1919⟩,⟨(R u112 Z2476 112),(R Z6494 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3617,Z7046,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z296,Z4769,(R Z7188 u82 82),Z296⟩,⟨Z1383,Z5369,Z7819,Z1383⟩,⟨Z2110,(R Z5992 u68 68),Z2110,Z2110⟩,⟨(R u54 Z2843 54),(R Z6723 u68 68),(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨Z508,Z4953,(R (R Z7316 u75 75) u82 82),Z508⟩,⟨(R u32 Z1574 32),Z5493,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2232,Z6158,Z2232,Z2232⟩,⟨Z3052,(R (R Z6832 u68 68) u89 89),Z3052,Z3052⟩⟩,⟨⟨Z707,Z5107,Z7444,Z707⟩,⟨Z1763,Z5658,Z1763,Z1763⟩,⟨(R u48 Z2349 48),(R Z6308 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3251,(R Z6931 u75 75),Z3251,Z3251⟩⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5232,(R Z7689 u89 89),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1955,Z5809,Z1955,Z1955⟩,⟨(R u113 Z2518 113),Z6534,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3735,(R Z7066 u75 75),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3864,(R Z7118 u89 89),(R u65 Z66 65)⟩,⟨(R Z1198 u85 85),Z5260,(R Z7717 u89 89),(R Z1198 u85 85)⟩,⟨Z2004,Z5849,Z2004,Z2004⟩,⟨Z2672,Z6590,Z2672,Z2672⟩⟩,⟨⟨(R Z349 u67 67),Z4808,(R Z7245 u89 89),(R Z349 u67 67)⟩,⟨(R u96 Z1456 96),Z5415,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2144,Z6042,Z2144,Z2144⟩,⟨Z2959,(R (R Z6753 u68 68) u89 89),Z2959,Z2959⟩⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z5007,(R Z7361 u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨(R u32 Z1629 32),Z5541,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2275 112),Z6204,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3109,(R Z6856 u68 68),Z3109,Z3109⟩⟩,⟨⟨Z764,Z5145,(R (R Z7513 u82 82) u89 89),Z764⟩,⟨Z1843,Z5718,Z1843,Z1843⟩,⟨(R u48 Z2403 48),Z6348,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3339,Z6995,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4124,Z7145,(R u65 Z221 65)⟩,⟨Z1255,Z5287,Z7757,Z1255⟩,⟨Z2024,Z5869,Z2024,Z2024⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z6640,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨(R Z405 u68 68),Z4879,Z7265,(R Z405 u68 68)⟩,⟨Z1508,Z5442,Z1508,Z1508⟩,⟨Z2172,Z6092,Z2172,Z2172⟩,⟨Z2991,(R (R Z6773 u68 68) u75 75),Z2991,Z2991⟩⟩,⟨⟨Z651,Z5061,(R Z7382 u75 75),Z651⟩,⟨(R u96 Z1655 96),Z5583,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2313,(R (R Z6250 u75 75) u89 89),Z2313,Z2313⟩,⟨Z3156,(R Z6885 u75 75),Z3156,Z3156⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5179,(R Z7531 u82 82),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z5746,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2436 112),(R Z6380 u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3455,Z7021,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z282,Z4736,(R Z7173 u75 75),Z282⟩,⟨Z1352,Z5310,Z7796,Z1352⟩,⟨(R u112 Z2065 112),(R Z5956 u68 68),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2822,Z6700,Z2822,Z2822⟩⟩,⟨⟨Z495,Z4923,(R Z7300 u75 75),Z495⟩,⟨(R u96 Z1546 96),Z5475,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2202,(R Z6127 u89 89),Z2202,Z2202⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R Z6796 u68 68) u82 82),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z678,Z5089,(R Z7408 u82 82),Z678⟩,⟨Z1751,Z5633,Z1751,Z1751⟩,⟨Z2335,(R Z6281 u75 75),Z2335,Z2335⟩,⟨Z3211,Z6910,Z3211,Z3211⟩⟩,⟨⟨(R u83 Z1024 83),Z5215,(R Z7550 u82 82),(R u83 Z1024 83)⟩,⟨Z1924,Z5786,Z1924,Z1924⟩,⟨(R u112 Z2480 112),(R Z6504 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3654,Z7051,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z300,Z4774,Z7199,Z300⟩,⟨Z1413,Z5374,Z7840,Z1413⟩,⟨Z2119,(R Z6000 u68 68),Z2119,Z2119⟩,⟨Z2865,(R Z6729 u68 68),Z2865,Z2865⟩⟩,⟨⟨(R u3 Z517 3),Z4964,(R (R Z7343 u75 75) u89 89),(R u3 Z517 3)⟩,⟨(R u32 Z1579 32),Z5498,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2239 u75 75),Z6166,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3060,(R (R Z6837 u68 68) u89 89),Z3060,Z3060⟩⟩,⟨⟨Z720,Z5120,Z7453,Z720⟩,⟨(R u3 Z1783 3),Z5673,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2359 48),Z6314,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3260,Z6937,Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5238,(R Z7696 u89 89),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R Z1971 u118 118),Z5814,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u113 Z2556 113),Z6544,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3759,Z7072,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3876,(R Z7122 u89 89),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u32 Z1215 32),Z5264,(R Z7730 u89 89),(R u32 Z1215 32)⟩,⟨Z2010,Z5856,Z2010,Z2010⟩,⟨(R Z2676 u115 115),Z6600,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z354,Z4829,Z7250,Z354⟩,⟨(R u21 Z1474 21),Z5422,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2153,(R Z6048 u82 82),Z2153,Z2153⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z6757 u68 68),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z617 u68 68),Z5017,(R Z7366 u75 75),(R Z617 u68 68)⟩,⟨(R u96 Z1643 96),Z5551,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2286 112),Z6212,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z6861 u68 68),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z774,Z5152,(R (R Z7518 u82 82) u89 89),Z774⟩,⟨Z1847,Z5723,Z1847,Z1847⟩,⟨(R u48 Z2408 48),(R Z6362 u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3394,Z7001,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4212,Z7150,(R u65 Z233 65)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5291,Z7765,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2030,Z5883,Z2030,Z2030⟩,⟨Z2787,Z6650,Z2787,Z2787⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z4901,Z7272,(R (R Z455 u75 75) u89 89)⟩,⟨(R Z1516 u85 85),Z5458,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2179,Z6101,Z2179,Z2179⟩,⟨Z2995,(R (R Z6778 u68 68) u75 75),Z2995,Z2995⟩⟩,⟨⟨Z656,Z5065,(R Z7393 u75 75),Z656⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5591,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2318,(R Z6255 u75 75),Z2318,Z2318⟩,⟨Z3165,Z6891,Z3165,Z3165⟩⟩,⟨⟨(R u83 Z967 83),Z5186,(R Z7536 u82 82),(R u83 Z967 83)⟩,⟨Z1901,Z5750,Z1901,Z1901⟩,⟨(R u48 Z2461 48),(R Z6390 u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3465,Z7036,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z288,Z4751,(R Z7179 u75 75),Z288⟩,⟨(R (R Z1357 u82 82) u89 89),Z5322,Z7804,(R (R Z1357 u82 82) u89 89)⟩,⟨(R u112 Z2073 112),(R Z5964 u68 68),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2833,Z6712,Z2833,Z2833⟩⟩,⟨⟨Z500,Z4929,(R Z7305 u75 75),Z500⟩,⟨(R u96 Z1556 96),Z5479,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2209,Z6134,Z2209,Z2209⟩,⟨Z3037,(R (R Z6800 u68 68) u82 82),Z3037,Z3037⟩⟩,⟨⟨Z694,Z5097,(R Z7435 u89 89),Z694⟩,⟨Z1755,Z5637,Z1755,Z1755⟩,⟨Z2340,(R Z6288 u75 75),Z2340,Z2340⟩,⟨Z3228,(R Z6922 u75 75),Z3228,Z3228⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5220,(R Z7555 u82 82),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u54 Z1932 54),Z5794,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u112 Z2484 112),(R Z6512 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3680,(R (R Z7057 u75 75) u89 89),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z308,Z4780,(R Z7206 u82 82),Z308⟩,⟨(R u32 Z1425 32),Z5386,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2128,(R Z6016 u68 68),Z2128,Z2128⟩,⟨(R Z2890 u118 118),(R (R Z6734 u68 68) u82 82),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z522,Z4981,(R (R Z7347 u75 75) u89 89),Z522⟩,⟨(R u96 Z1599 96),Z5502,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2247 48),Z6174,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3075,(R Z6841 u68 68),Z3075,Z3075⟩⟩,⟨⟨Z735,Z5127,Z7458,Z735⟩,⟨(R (R Z1814 u67 67) u115 115),Z5692,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2364 48),Z6320,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6949 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5242,(R Z7701 u89 89),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1977,Z5830,Z1977,Z1977⟩,⟨Z2646,Z6560,Z2646,Z2646⟩,⟨Z3763,Z7079,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3880,Z7130,(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1232 96),Z5272,Z7738,(R u96 Z1232 96)⟩,⟨Z2016,Z5860,Z2016,Z2016⟩,⟨(R u113 Z2718 113),Z6608,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z375,Z4852,Z7256,Z375⟩,⟨(R u21 Z1480 21),Z5429,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2164,Z6064,Z2164,Z2164⟩,⟨Z2979,(R Z6763 u68 68),Z2979,Z2979⟩⟩,⟨⟨Z628,Z5050,(R Z7371 u75 75),Z628⟩,⟨(R u96 Z1647 96),Z5562,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2303,Z6224,Z2303,Z2303⟩,⟨Z3143,(R Z6868 u68 68),Z3143,Z3143⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5159,(R Z7522 u82 82),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1865,Z5731,Z1865,Z1865⟩,⟨(R u112 Z2428 112),(R Z6368 u82 82),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3433,Z7006,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z262,Z4248,Z7157,Z262⟩,⟨Z1314,Z5301,Z7769,Z1314⟩,⟨(R u48 Z2039 48),Z5922,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2807,Z6664,Z2807,Z2807⟩⟩,⟨⟨Z475,Z4909,Z7289,Z475⟩,⟨(R u32 Z1521 32),Z5462,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2184,(R Z6106 u75 75),Z2184,Z2184⟩,⟨Z2999,(R Z6784 u68 68),Z2999,Z2999⟩⟩,⟨⟨Z665,Z5069,(R Z7397 u75 75),Z665⟩,⟨Z1712,Z5603,Z1712,Z1712⟩,⟨Z2327,(R Z6262 u75 75),Z2327,Z2327⟩,⟨(R u54 Z3176 54),Z6898,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5197,(R Z7540 u82 82),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1911,Z5759,Z1911,Z1911⟩,⟨(R u112 Z2472 112),(R Z6395 u82 82),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3572,(R Z7042 u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z292,Z4758,(R Z7184 u75 75),Z292⟩,⟨Z1364,Z5348,Z7813,Z1364⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R Z5974 u68 68) u82 82),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R Z2838 u115 115),(R (R Z6717 u68 68) u82 82),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z504,Z4935,(R (R Z7311 u75 75) u82 82),Z504⟩,⟨(R u96 Z1560 96),Z5487,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2223,Z6142,Z2223,Z2223⟩,⟨(R Z3047 u115 115),(R (R Z6805 u68 68) u82 82),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z703,Z5103,(R Z7440 u89 89),Z703⟩,⟨Z1759,Z5648,Z1759,Z1759⟩,⟨Z2344,(R Z6294 u82 82),Z2344,Z2344⟩,⟨Z3234,(R Z6926 u75 75),Z3234,Z3234⟩⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5225,(R Z7564 u82 82),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R u54 Z1941 54),Z5800,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u113 Z2508 113),(R Z6524 u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3716,(R Z7061 u75 75),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z320,Z4795,(R Z7211 u82 82),Z320⟩,⟨(R u32 Z1432 32),Z5399,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2134,(R Z6026 u68 68),Z2134,Z2134⟩,⟨(R u113 Z2924 113),(R Z6740 u68 68),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u3 Z532 3),Z4987,(R (R Z7352 u75 75) u89 89),(R u3 Z532 3)⟩,⟨(R u96 Z1603 96),Z5506,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2254 48),(R Z6190 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3081,(R Z6846 u68 68),Z3081,Z3081⟩⟩,⟨⟨Z739,Z5137,Z7467,Z739⟩,⟨Z1821,Z5704,Z1821,Z1821⟩,⟨(R u112 Z2378 112),Z6328,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6953 u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u21 Z1163 21),Z5247,(R Z7705 u89 89),(R u21 Z1163 21)⟩,⟨Z1988,Z5834,Z1988,Z1988⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z6569,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3831,(R Z7086 u82 82),Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39024 ok39024)
