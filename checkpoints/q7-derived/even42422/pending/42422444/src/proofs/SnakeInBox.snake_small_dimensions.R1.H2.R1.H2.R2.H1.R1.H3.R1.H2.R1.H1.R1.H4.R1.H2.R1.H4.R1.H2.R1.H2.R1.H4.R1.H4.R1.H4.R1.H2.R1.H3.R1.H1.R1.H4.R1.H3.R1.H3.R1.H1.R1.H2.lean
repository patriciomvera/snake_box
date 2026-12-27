import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s40107 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3473729) (lf 9224471030620763357266) (lf 2113540)) (node (lf 163831125213227) (lf 9371873816738053865500) (lf 163831125213227) (lf 163831125213227)) (node (lf 119310502125705) (lf 1125988426924900364) (lf 119310502125705) (lf 119310502125705)) (node (lf 1108016365720617126) (lf 9224137725765430362124) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9887797112474236461060) (lf 3219847) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8781442908838841073806) (lf 8855419026968287068190) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131406606491847) (lf 1157536166049300518) (lf 131406606491847) (lf 131406606491847)) (node (lf 2007157) (lf 115458251046926) (lf 2007157) (lf 2007157))) (node (node (lf 3557007365) (lf 8855220860888101011472) (lf 3557007365) (lf 3557007365)) (node (lf 16577388695) (lf 9371927869829187059758) (lf 16577388695) (lf 16577388695)) (node (lf 119311441748119) (lf 16510099574) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204578791643) (lf 91270471270436) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 999903581619609742) (lf 8043618169236979400728) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8523341871) (lf 9150666037728258162766) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 9002902895471056437256) (lf 6241820749) (lf 6241820749)) (node (lf 3383707) (lf 9002902914162754109482) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208351879) (lf 3260747) (lf 11208351879) (lf 11208351879)) (node (lf 24741897609229) (lf 7895963155152276619294) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416439435) (lf 17248141326) (lf 120410416439435) (lf 120410416439435)) (node (lf 16174915757) (lf 9002956940865608237068) (lf 16174915757) (lf 16174915757))) (node (node (lf 25840603766799) (lf 3506559) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702673) (lf 9371873823335123632168) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 945849391041364010) (lf 7583965257) (lf 7583965257)) (node (lf 1135043461982617780) (lf 8781388851895389683734) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118209782145171) (lf 9371900831738748370960) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622839) (lf 7822347328837284118582) (lf 16711622839) (lf 16711622839)) (node (lf 9076770979996205891734) (lf 6051162634893771505672) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020102025498824769596) (lf 9076689887159191650340) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 3020201989) (lf 6346391615862070296604) (lf 3020201989) (lf 3020201989)) (node (lf 1564857) (lf 9372081016405773746266) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 135249057988616) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 137450362978346) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205152083657170948) (lf 3408225) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 6936768500368374268044) (lf 7379517371482252951582) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679563) (lf 1157536164975558678) (lf 1679563) (lf 1679563)) (node (lf 132507192058063) (lf 7748308128972945932302) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113811198697607) (lf 6862891436130552741904) (lf 113811198697607) (lf 113811198697607)) (node (lf 16308953235) (lf 9372080991117006307372) (lf 16308953235) (lf 16308953235)) (node (lf 185823237144659) (lf 17248600134) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204310323383) (lf 9076563778673043652630) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 972865490711134344) (lf 6198817661073102192664) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 138001528610987) (lf 7896134307331279798330) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368585) (lf 6051207670890045292552) (lf 14564368585) (lf 14564368585)) (node (lf 140204578824383) (lf 9076870031144286797860) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 127005875314855) (lf 6420241642551826022428) (lf 127005875314855) (lf 127005875314855)) (node (lf 14228750536) (lf 909801896485855240) (lf 14228750536) (lf 14228750536)) (node (lf 14967038111) (lf 6124994649384040972300) (lf 14967038111) (lf 14967038111)) (node (lf 3293467) (lf 134153707094086) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9597722763) (lf 3506545) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221931) (lf 9371783745845017919518) (lf 131403519221931) (lf 131403519221931)) (node (lf 61029271330887) (lf 891802894830452772) (lf 61029271330887) (lf 61029271330887)) (node (lf 13577380161132323012656) (lf 7748380186566983991310) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 114908697059469) (lf 6420223621556246741008) (lf 114908697059469) (lf 114908697059469)) (node (lf 1098981675520925860) (lf 8855337970971087274030) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832804051) (lf 1107996569813041226) (lf 14832804051) (lf 14832804051)) (node (lf 1153058410315055288) (lf 9076743922658138800150) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 103364831715468) (lf 9371702677753190219800) (lf 103364831715468) (lf 103364831715468)) (node (lf 12685058221) (lf 7896161336625625464904) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139091) (lf 9076536749378697986056) (lf 138003542139091) (lf 138003542139091)) (node (lf 3162371) (lf 8781559997477323096102) (lf 3162371) (lf 3162371))) (node (node (lf 92919941079177) (lf 7896026204447548293148) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023109831) (lf 1157518572118163468) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105561) (lf 8781388846397831544844) (lf 2105561) (lf 2105561)) (node (lf 3244331) (lf 135253487173706) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 9799024774) (lf 3211591) (lf 137454926381166) (lf 9799024774)) (node (lf 102815948431499) (lf 8043744272225569259548) (lf 102815948431499) (lf 102815948431499)) (node (lf 1663051) (lf 738678859104550926) (lf 1663051) (lf 1663051)) (node (lf 1925291) (lf 8781541968785162420236) (lf 1925291) (lf 1925291))) (node (node (lf 112709673787531) (lf 3342715) (lf 112709673787531) (lf 112709673787531)) (node (lf 1450033) (lf 9298239963929923944478) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 17248337958) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121131061) (lf 130851414065166) (lf 8121131061) (lf 8121131061))) (node (node (lf 1243039680132481028) (lf 7600896307069098344464) (lf 1243039680132481028) (lf 1243039680132481028)) (node (lf 9076653869361651826838) (lf 9372080992216517935150) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068499) (lf 1157559260625666158) (lf 135804653068499) (lf 135804653068499)) (node (lf 9372081034555501134042) (lf 7305676355290286866468) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 270365) (lf 9298086838244058185752) (lf 270365) (lf 270365)) (node (lf 12819325087) (lf 9372081009808703979598) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 111059801817096) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 111062083518506) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 13356032135) (lf 13356032135)) (node (lf 11879686315) (lf 8043555122140730982430) (lf 11879686315) (lf 11879686315)) (node (lf 1053962173263995018) (lf 1157559254183215118) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 131957100478636) (lf 134149814779916) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 1215997190170869775) (lf 6420151563962208682000) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16174686381) (lf 9371909852132142661672) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 1071950180607967274) (lf 14027448521) (lf 14027448521)) (node (lf 66528440148023) (lf 6272640665065582018582) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7895918115861830975622) (lf 9372062961325334003728) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416524441) (lf 7896161326730020814902) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 7453115184498247565320) (lf 5973401685) (lf 5973401685)) (node (lf 16980598973) (lf 8781559996377811468324) (lf 16980598973) (lf 16980598973))) (node (node (lf 11544101029) (lf 6862900449926877265948) (lf 11544101029) (lf 11544101029)) (node (lf 1548473) (lf 88520216551438) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 9076897037348888281096) (lf 6376054863) (lf 6376054863)) (node (lf 3277079) (lf 7748542346939895201862) (lf 3277079) (lf 3277079)))) (node (node (node (lf 92919001325703) (lf 3514795) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026184060971) (lf 8043600158137004769310) (lf 61026184060971) (lf 61026184060971)) (node (lf 1712333) (lf 17248206870) (lf 1712333) (lf 1712333)) (node (lf 140203773485231) (lf 9224047654872394416142) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7600842263877932630150) (lf 8043483056850111528976) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133053122248850) (lf 7600878309163263246382) (lf 133053122248850) (lf 133053122248850)) (node (lf 118211795902611) (lf 1107994370789785670) (lf 118211795902611) (lf 118211795902611)) (node (lf 9372063017957968363702) (lf 8781541974282720559126) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3959676957) (lf 7600770210677578252312) (lf 3959676957) (lf 3959676957)) (node (lf 4094124085) (lf 9371873833230728282170) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 7748308125674411048968) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099733975230) (lf 7305676356389798494246) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 819750800968704134) (lf 9297933718055750565916) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1630279) (lf 10805641224) (lf 1630279) (lf 1630279)) (node (lf 761945) (lf 7748308127873434304524) (lf 761945) (lf 761945)) (node (lf 3490079) (lf 9076870049835984470086) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 105015105904807) (lf 7896134291938117009438) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858300615) (lf 17248321572) (lf 114912858300615) (lf 114912858300615)) (node (lf 16174948529) (lf 7748398200965493506062) (lf 16174948529) (lf 16174948529))) (node (node (lf 6493974569610265067656) (lf 8043537100045640073232) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11437260579666835849238) (lf 8043708253324154880046) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 16443482325) (lf 14094180434) (lf 16443482325) (lf 16443482325)) (node (lf 69827377979451) (lf 135249997512726) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 990895282853224588) (lf 7822203197156533583896) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16980091053) (lf 9372062994310682837068) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356811) (lf 8781397851398063046664) (lf 138003676356811) (lf 138003676356811)) (node (lf 3252619) (lf 9002956955159259398182) (lf 3252619) (lf 3252619))) (node (node (lf 101716168319113) (lf 7822257242551085383708) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035941177416278150) (lf 945844441829752844) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9445732885817342951584) (lf 91268860657676) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391789) (lf 9224444004624952574026) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 106501) (lf 3342663) (lf 9224471046013926146158) (lf 106501)) (node (lf 129205167055019) (lf 9150566931048665137180) (lf 129205167055019) (lf 129205167055019)) (node (lf 181425459003467) (lf 1157518572252381198) (lf 181425459003467) (lf 181425459003467)) (node (lf 16846250187) (lf 7748542315054057996300) (lf 16846250187) (lf 16846250187))) (node (node (lf 112711552868493) (lf 3441021) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703087) (lf 7822203205952626606120) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125265038) (lf 1157559255793827878) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104933028053) (lf 9003083042754686468110) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 47830836387863) (lf 7896107262643771342864) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639449) (lf 8043744285419708792884) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164759) (lf 1157562559160598638) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298289549712696230074) (lf 8781415881189735350308) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319069) (lf 8043744270026546003992) (lf 1319069) (lf 1319069)) (node (lf 17114325175) (lf 9372081013107238862932) (lf 17114325175) (lf 17114325175)) (node (lf 16980353243) (lf 9224281838754483224584) (lf 16980353243) (lf 16980353243)) (node (lf 3293455) (lf 9224281857446180896810) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40134925950981) (lf 3227987) (lf 40134925950981) (lf 40134925950981)) (node (lf 103915460059277) (lf 7822203200455068467230) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132458688525) (lf 1157562552718147598) (lf 51132458688525) (lf 51132458688525)) (node (lf 69826572574799) (lf 9076870017950147264524) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 87420906365067) (lf 7822104113566684741648) (lf 87420906365067) (lf 87420906365067)) (node (lf 12550856885) (lf 8043618180232095678508) (lf 12550856885) (lf 12550856885)) (node (lf 16174948557) (lf 1107978977626996778) (lf 16174948557) (lf 16174948557)) (node (lf 1684415537855774774) (lf 9076545764274534137878) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 7896026205551422750854) (lf 6420169582758764707864) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8254890043) (lf 9371909859828724056118) (lf 8254890043) (lf 8254890043)) (node (lf 5973385241) (lf 9002641686692668473352) (lf 5973385241) (lf 5973385241)) (node (lf 69827243729007) (lf 115459727441956) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 30239724216359) (lf 8043492070646436053020) (lf 30239724216359) (lf 30239724216359)) (node (lf 1515697) (lf 1157502079175065608) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 6272532573176966791180) (lf 6375989279) (lf 6375989279)) (node (lf 3424537) (lf 9076707920249398837318) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110511187435657) (lf 3260783) (lf 110511187435657) (lf 110511187435657)) (node (lf 61027123585067) (lf 9371765731446508404766) (lf 61027123585067) (lf 61027123585067)) (node (lf 1679501) (lf 1107974029086474262) (lf 1679501) (lf 1679501)) (node (lf 131407143362735) (lf 7453223274187839537166) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1187857) (lf 6420178585559972954128) (lf 1187857) (lf 1187857)) (node (lf 7852171301) (lf 9371765740242601426990) (lf 7852171301) (lf 7852171301)) (node (lf 1089988771796639890) (lf 945866983227408458) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9372058511608756486326) (lf 7748542320551616135190) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 155035032076316) (lf 8855148807692109463576) (lf 155035032076316) (lf 155035032076316)) (node (lf 4094074925) (lf 9371909862027747311674) (lf 4094074925) (lf 4094074925)) (node (lf 8255152219) (lf 6125057697579801018376) (lf 8255152219) (lf 8255152219)) (node (lf 1056895) (lf 9224137740059081523238) (lf 1056895) (lf 1056895))) (node (node (lf 1035927981531652230) (lf 7600842270470639566876) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 179226167279687) (lf 1125988426656464904) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827025) (lf 9076473701182937939980) (lf 1827025) (lf 1827025)) (node (lf 3211559) (lf 9224480031222948347974) (lf 3211559) (lf 3211559)))) (node (node (node (lf 15944059559941) (lf 3375481) (lf 15944059559941) (lf 15944059559941)) (node (lf 131404458746027) (lf 9298086841542593069086) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912858267791) (lf 1157560355171254308) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662547) (lf 7748524301755060109326) (lf 16443662547) (lf 16443662547))) (node (node (lf 7674638256168252833928) (lf 7600833256674315042832) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16577405111) (lf 7896161322331974303790) (lf 16577405111) (lf 16577405111)) (node (lf 65426915254343) (lf 1108000967859552338) (lf 65426915254343) (lf 65426915254343)) (node (lf 1702429936701104186) (lf 9224443976037650251798) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 6375596047) (lf 7379517368183718068248) (lf 6375596047) (lf 6375596047)) (node (lf 4228341815) (lf 8855401038958056620110) (lf 4228341815) (lf 4228341815)) (node (lf 1126021967399051474) (lf 93467615510536) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3318163) (lf 135251071254566) (lf 3318163) (lf 3318163))) (node (node (lf 828755251310133384) (lf 9297996768450533867548) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535120453641) (lf 9396297740) (lf 44535120453641) (lf 44535120453641)) (node (lf 16242262246) (lf 9224119711366920847372) (lf 16242262246) (lf 16242262246)) (node (lf 3359031) (lf 130855977467986) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 10134560903) (lf 3539273) (lf 10134560903) (lf 10134560903)) (node (lf 1053937981860438154) (lf 9372080982320913285148) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 129207314784459) (lf 1157536164438687758) (lf 129207314784459) (lf 129207314784459)) (node (lf 16980467885) (lf 9076707888363561631756) (lf 16980467885) (lf 16980467885))) (node (node (lf 918828891648401546) (lf 3359103) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7583703081) (lf 9297978760649094119464) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 1157562554328760358) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982863572) (lf 7305649325995941199894) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1252047979033067543) (lf 7600977371862391160848) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8120639513) (lf 7896044233139708969014) (lf 8120639513) (lf 8120639513)) (node (lf 135804116066455) (lf 1126035157578367094) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227619420) (lf 7748524313849688014884) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 24741763391493) (lf 9371909843336049639448) (lf 24741763391493) (lf 24741763391493)) (node (lf 9371806279240076607646) (lf 9150666042126304673878) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832803997) (lf 9076743914961557405704) (lf 14832803997) (lf 14832803997)) (node (lf 3490065) (lf 9224317886243199926314) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686285) (lf 9371729702649489375262) (lf 11879686285) (lf 11879686285)) (node (lf 1495245659191222284) (lf 765700457405693974) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1648386740367253550) (lf 6124994650483552600078) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 113810124972175) (lf 5829873768000938803216) (lf 113810124972175) (lf 113810124972175)) (node (lf 16308986037) (lf 7896161321232462676012) (lf 16308986037) (lf 16308986037)) (node (lf 16174948497) (lf 1157536168196784198) (lf 16174948497) (lf 16174948497)) (node (lf 136905775440055) (lf 7748398205363540017174) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 5972893705) (lf 7600761203478323494936) (lf 5972893705) (lf 5972893705)) (node (lf 16845873339) (lf 9372062982216054931510) (lf 16845873339) (lf 16845873339)) (node (lf 14564384981) (lf 7305550239107557474312) (lf 14564384981) (lf 14564384981)) (node (lf 140204578889967) (lf 130852890460196) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 161631833538599) (lf 7379454319987958022172) (lf 161631833538599) (lf 161631833538599)) (node (lf 2105521) (lf 738678858701897736) (lf 2105521) (lf 2105521)) (node (lf 17114587355) (lf 78074720927756) (lf 17114587355) (lf 17114587355)) (node (lf 3162395) (lf 9002956972751445442630) (lf 3162395) (lf 3162395)))) (node (node (node (lf 900803498022609030) (lf 3408241) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 91276186993368266130636814) (lf 8043618172535514284062) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 52232104534087) (lf 747687708901818404) (lf 52232104534087) (lf 52232104534087)) (node (lf 9372026984762365821102) (lf 9076536752677232869390) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 82209907429036952849072140) (lf 7822131135164449013776) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16443220149) (lf 8855274920576303972398) (lf 16443220149) (lf 16443220149)) (node (lf 5973385299) (lf 13557047370) (lf 5973385299) (lf 5973385299)) (node (lf 13872528070710125068344) (lf 9076707893861119770646) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1286173) (lf 6862945483724127797272) (lf 1286173) (lf 1286173)) (node (lf 12685107381) (lf 9371927876426256826426) (lf 12685107381) (lf 12685107381)) (node (lf 6107586635) (lf 7748371176069194350600) (lf 6107586635) (lf 6107586635)) (node (lf 2105599) (lf 9002902911963730853926) (lf 2105599) (lf 2105599))) (node (node (lf 31338833174537) (lf 9297942725255005323292) (lf 31338833174537) (lf 31338833174537)) (node (lf 113812943986823) (lf 738678858970333196) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810641) (lf 7305649320498383061004) (lf 1810641) (lf 1810641)) (node (lf 3326247) (lf 9076743951245441122378) (lf 3326247) (lf 3326247)))) (node (node (node (lf 42334217707533) (lf 3473785) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384938639) (lf 8043744273325080887326) (lf 131403384938639) (lf 131403384938639)) (node (lf 113813078204559) (lf 1157518573862993958) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023667) (lf 9224263827654508593166) (lf 2023667) (lf 2023667))) (node (node (lf 1946361861) (lf 7600842263873569800208) (lf 1946361861) (lf 1946361861)) (node (lf 12819292311) (lf 8855401021365870575662) (lf 12819292311) (lf 12819292311)) (node (lf 65426781003799) (lf 15973228654) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067229371) (lf 6272640672762163413028) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 122606218043535) (lf 8855256894083166552088) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309039) (lf 8855419053356566134862) (lf 4228309039) (lf 4228309039)) (node (lf 6241869909) (lf 7453376393276635529224) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 7453376411968333201450) (lf 3449251) (lf 3449251))) (node (node (lf 32438747504683) (lf 9371864809538799108124) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027399367) (lf 1098955282677243916) (lf 14027399367) (lf 14027399367)) (node (lf 16040911015) (lf 93467883945996) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 9003083080138081812562) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1138823) (lf 3506497) (lf 9224480037820018114642) (lf 1138823)) (node (lf 163831125229611) (lf 7896161312436369653788) (lf 163831125229611) (lf 163831125229611)) (node (lf 14027399305) (lf 1157562552583929868) (lf 14027399305) (lf 14027399305)) (node (lf 1958123) (lf 7453376395475658784780) (lf 1958123) (lf 1958123))) (node (node (lf 9887797121270329483268) (lf 3244411) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781505959783715651726) (lf 9150566932148176764958) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609439662223) (lf 945847192018108454) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389599349) (lf 8781596013080202592270) (lf 8389599349) (lf 8389599349))) (node (node (lf 5704491013) (lf 9371729694952907980816) (lf 5704491013) (lf 5704491013)) (node (lf 105015642742935) (lf 9150666020136072118318) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415303) (lf 17248993398) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204578791611) (lf 8781397866791225835556) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 8191210140627843072142) (lf 7896107267041817853976) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341855) (lf 9298239990318203011150) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 9076689871766028861448) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 9076689890457726533674) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3293515) (lf 13355835527) (lf 13355835527)) (node (lf 90671650296583557193433100) (lf 9297915704756752678942) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1053962173398221003) (lf 1071945231530573838) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16980222125) (lf 9076743917160580661260) (lf 16980222125) (lf 16980222125))) (node (node (lf 43432789811215) (lf 3539327) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686383) (lf 7896161319033439420456) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 1157540564364312618) (lf 5436416017) (lf 5436416017)) (node (lf 2023543) (lf 9002749780780306956310) (lf 2023543) (lf 2023543))) (node (node (lf 118209782210711) (lf 8043744265628499492880) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622761) (lf 7896134305132256542774) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061472918) (lf 6124949611188743929864) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599029) (lf 9224263839749136498724) (lf 16980599029) (lf 16980599029))) (node (node (lf 10773132750418941878276) (lf 6420178592157042720796) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1564849) (lf 9372063014101892137072) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 137448081276936) (lf 6376087631) (lf 6376087631)) (node (lf 3293461) (lf 9003083058147849257002) (lf 3293461) (lf 3293461)))) (node (node (node (lf 84122371432583) (lf 3440993) (lf 84122371432583) (lf 84122371432583)) (node (lf 1433647) (lf 7600878300367170224158) (lf 1433647) (lf 1433647)) (node (lf 13758980237) (lf 945844442500841494) (lf 13758980237) (lf 13758980237)) (node (lf 132507192058031) (lf 82472901722126) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 113811198828687) (lf 7379400270195359711248) (lf 113811198828687) (lf 113811198828687)) (node (lf 16308986003) (lf 7600869301964008489006) (lf 16308986003) (lf 16308986003)) (node (lf 185823505580115) (lf 1071965573770756166) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204310192311) (lf 7453376400973216923670) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 972878685320454294) (lf 6420178589958019465240) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16845856939) (lf 8043708259921224646714) (lf 16845856939) (lf 16845856939)) (node (lf 16711885013) (lf 6124994647185017716744) (lf 16711885013) (lf 16711885013)) (node (lf 140203773386943) (lf 9224443983734231646244) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 127004935774343) (lf 6862963500321660567580) (lf 127004935774343) (lf 127004935774343)) (node (lf 1671368) (lf 909815644542287880) (lf 1671368) (lf 1671368)) (node (lf 17114587343) (lf 6272568601973985820684) (lf 17114587343) (lf 17114587343)) (node (lf 3326235) (lf 135253218738246) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11476770955) (lf 3539313) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 7600977379558972555294) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197523471) (lf 909817295487451172) (lf 61028197523471) (lf 61028197523471)) (node (lf 1657395039200477232) (lf 91268994875406) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 97316511015049) (lf 6641584550441164013584) (lf 97316511015049) (lf 97316511015049)) (node (lf 1499191) (lf 9371846805035894243374) (lf 1499191) (lf 1499191)) (node (lf 134705007206611) (lf 1157560357721391178) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153058410180837560) (lf 9224317875248083648534) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 120957017759884) (lf 7895981166252251250712) (lf 120957017759884) (lf 120957017759884)) (node (lf 12685058205) (lf 9372026963314640552008) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139083) (lf 9224110701968642834440) (lf 138003542139083) (lf 138003542139083)) (node (lf 3195139) (lf 9224281855247157641254) (lf 3195139) (lf 3195139))) (node (node (lf 97318121824393) (lf 9297978754052024352796) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023044231) (lf 891801246301208588) (lf 127008023044231) (lf 127008023044231)) (node (lf 1777825) (lf 9076536751577721241612) (lf 1777825) (lf 1777825)) (node (lf 3260715) (lf 137452510462026) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 872488965) (lf 3227975) (lf 135256305746036) (lf 872488965)) (node (lf 129205167038635) (lf 9298122869240100470812) (lf 129205167038635) (lf 129205167038635)) (node (lf 50033081294923) (lf 747686058359308302) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846282987) (lf 9002902897670079692812) (lf 16846282987) (lf 16846282987))) (node (node (lf 95118293049483) (lf 3375485) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288719405) (lf 9372026940224896368670) (lf 3288719405) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 1071947981584711718) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389566549) (lf 134149948997646) (lf 8389566549) (lf 8389566549))) (node (node (lf 1243039680132513796) (lf 7896044212248988041232) (lf 1243039680132513796) (lf 1243039680132513796)) (node (lf 3825655849) (lf 8043618184630142189620) (lf 3825655849) (lf 3825655849)) (node (lf 122609976631447) (lf 1108016361022341230) (lf 122609976631447) (lf 122609976631447)) (node (lf 9372081034555501134010) (lf 7453250307880231714852) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 270361) (lf 9371873814539030609944) (lf 270361) (lf 270361)) (node (lf 17114325179) (lf 9298122900026426048596) (lf 17114325179) (lf 17114325179)) (node (lf 8389369885) (lf 8781559980984648679432) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 8781559999676346351658) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915460059301) (lf 9371720695450234617886) (lf 103915460059301) (lf 103915460059301)) (node (lf 1053962173398212746) (lf 1107974028549603342) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 138554170245292) (lf 135249326424076) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 1216014782356914191) (lf 6715299469142098378768) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 11879653521) (lf 9372026945722454507560) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 1157555957527330858) (lf 16174948559) (lf 16174948559)) (node (lf 69826975031351) (lf 7748380190965030502422) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7896026205551489900690) (lf 9372080975723843518480) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16711622825) (lf 9371900852629469298742) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 7748263089678137262088) (lf 5973401625) (lf 5973401625)) (node (lf 16980549853) (lf 9002920925262728740900) (lf 16980549853) (lf 16980549853))) (node (node (lf 12080971941) (lf 7600770212876601507868) (lf 12080971941) (lf 12080971941)) (node (lf 1548465) (lf 91270270689318) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 9224479997138087886856) (lf 8523604055) (lf 8523604055)) (node (lf 3293463) (lf 111063962566726) (lf 3293463) (lf 3293463)))) (node (node (node (lf 110511187370119) (lf 3539297) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941189316623) (lf 8855256897381701435422) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432077) (lf 1071945232067444758) (lf 14027432077) (lf 14027432077)) (node (lf 131407411798191) (lf 6125057700878335901710) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 7600842271574581174410) (lf 9371648630159615164432) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 133053390684306) (lf 7822239238048180518958) (lf 133053390684306) (lf 133053390684306)) (node (lf 120410819158163) (lf 1157560357452955718) (lf 120410819158163) (lf 120410819158163)) (node (lf 9372063017957968232630) (lf 9002902903167637831702) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 6107160605) (lf 7822131139562495524888) (lf 6107160605) (lf 6107160605)) (node (lf 4094124077) (lf 8043744288718243676218) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 82472499068936) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099197104318) (lf 7748398214159633039398) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1035927981531660455) (lf 9371720694350722990108) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 47834058006599) (lf 17248092168) (lf 47834058006599) (lf 47834058006599)) (node (lf 106390194915959185433296928) (lf 82472767504396) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522847) (lf 9224444002425929318470) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13624500363) (lf 3277175) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 8043708244528061857822) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967755) (lf 1071946882073083940) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153054011731607728) (lf 93468018163726) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7674566190327676371080) (lf 9150341744470226436112) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93696104730989123407757334) (lf 9150512897748741242926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269854716114) (lf 17248698450) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727731871803) (lf 137449020801046) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1302559) (lf 7895990173451506008088) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 9372081008709192351820) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855819) (lf 9076545756577952743432) (lf 138003407855819) (lf 138003407855819)) (node (lf 3260675) (lf 9224317884044176670758) (lf 3260675) (lf 3260675))) (node (node (lf 6789194545579406164104) (lf 8043618171436002656284) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1035945575462789254) (lf 1157540562351046668) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1925351) (lf 8781397853597086302220) (lf 1925351) (lf 1925351)) (node (lf 3457325) (lf 9076897073632771997770) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 2483134469) (lf 3424585) (lf 9224480053213180903534) (lf 2483134469)) (node (lf 129205167022219) (lf 9298140883638609985564) (lf 129205167022219) (lf 129205167022219)) (node (lf 181425459019851) (lf 891801246435426318) (lf 181425459019851) (lf 181425459019851)) (node (lf 16846250155) (lf 111060070252556) (lf 16846250155) (lf 16846250155))) (node (node (lf 112711552966797) (lf 3473789) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288703017) (lf 9297942731852075089960) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092016033906830) (lf 1107976778603741222) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028021) (lf 9076897040647423164430) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47832447000599) (lf 8855337954478412857360) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639541) (lf 9371909858729212428340) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068487) (lf 1108019659557224564) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372076526007534436538) (lf 9076563786369625047076) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1319065) (lf 8855401009271242670104) (lf 1319065) (lf 1319065)) (node (lf 12819226783) (lf 8855419057754612645974) (lf 12819226783) (lf 12819226783)) (node (lf 14832853149) (lf 115457848393736) (lf 14832853149) (lf 14832853149)) (node (lf 3408145) (lf 115460130095146) (lf 3408145) (lf 3408145)))) (node (node (node (lf 22541666230281) (lf 3277139) (lf 22541666230281) (lf 22541666230281)) (node (lf 12684992683) (lf 7895990176750040891422) (lf 12684992683) (lf 12684992683)) (node (lf 1495245659191222346) (lf 738678859641421846) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 69826572574767) (lf 9076897039547911536652) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96216999387275) (lf 7895891089861657165840) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282405011) (lf 8043708252224643252268) (lf 12282405011) (lf 12282405011)) (node (lf 14027432081) (lf 1157560355573907498) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672231) (lf 9224119716864478986262) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1253401) (lf 6715317487938654404632) (lf 1253401) (lf 1253401)) (node (lf 4228341803) (lf 9298140897932261146678) (lf 4228341803) (lf 4228341803)) (node (lf 8120901705) (lf 9076428662987640897544) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711704186634616894) (lf 8781596025174830497828) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1324087980348211239) (lf 9150296715071022415900) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1515681) (lf 725157614459142152) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 7305550241306580729868) (lf 8523603999) (lf 8523603999)) (node (lf 3473689) (lf 9224281872839343685702) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110512261177481) (lf 3285391) (lf 110512261177481) (lf 110512261177481)) (node (lf 61026049810447) (lf 7527109338470707314718) (lf 61026049810447) (lf 61026049810447)) (node (lf 1695823) (lf 1157560354231730198) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017742) (lf 7748371179367729233934) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9346855575561) (lf 6862900443329807499280) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622757) (lf 7600896323561772761134) (lf 12416622757) (lf 12416622757)) (node (lf 1089990970819895442) (lf 1157540566511796298) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 13872528070710259515448) (lf 111060741341206) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 155037179559964) (lf 9297870665461944008728) (lf 155037179559964) (lf 155037179559964)) (node (lf 8389107765) (lf 8855419042361449857082) (lf 8389107765) (lf 8389107765)) (node (lf 6376087635) (lf 6272631650169745866760) (lf 6376087635) (lf 6376087635)) (node (lf 1056893) (lf 7453376409769309945894) (lf 1056893) (lf 1056893))) (node (node (lf 1384489) (lf 7822203199355556839452) (lf 1384489) (lf 1384489)) (node (lf 179226167328839) (lf 1157562552315494408) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105567) (lf 9224047653772882788364) (lf 2105567) (lf 2105567)) (node (lf 3227943) (lf 115462277578826) (lf 3227943) (lf 3227943)))) (node (node (node (lf 42332338626565) (lf 3408249) (lf 42332338626565) (lf 42332338626565)) (node (lf 131403384971407) (lf 9371873817837565493278) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405666967695) (lf 1125990077601628196) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007283) (lf 108861181181966) (lf 2007283) (lf 2007283))) (node (node (lf 1237139) (lf 6715398548333900709904) (lf 1237139) (lf 1237139)) (node (lf 101717107859607) (lf 9298113871936450363438) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641470487) (lf 1157560358258262098) (lf 52232641470487) (lf 52232641470487)) (node (lf 1702428837122097210) (lf 9076897045045469675542) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 6375858207) (lf 7600878297068635340824) (lf 6375858207) (lf 6375858207)) (node (lf 4228341807) (lf 9150548944137946316878) (lf 4228341807) (lf 4228341807)) (node (lf 1126021967399051466) (lf 8781415865796572561416) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3326211) (lf 137450094542886) (lf 3326211) (lf 3326211))) (node (node (lf 828759099802173576) (lf 9371783744745506291740) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 48933166964745) (lf 17248124940) (lf 48933166964745) (lf 48933166964745)) (node (lf 958501) (lf 7305676342096147333132) (lf 958501) (lf 958501)) (node (lf 3424567) (lf 134154512400466) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 11208302727) (lf 3162443) (lf 11208302727) (lf 11208302727)) (node (lf 1053944578930204810) (lf 6420223629252828135454) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 120410282221707) (lf 945844441963970574) (lf 120410282221707) (lf 120410282221707)) (node (lf 15772262573) (lf 9224281840953506480140) (lf 15772262573) (lf 15772262573))) (node (node (lf 918828892453707914) (lf 3383707) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7583703057) (lf 9371765736944066543656) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 891806195512819754) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982863540) (lf 7453223278585886048278) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1252047979033116695) (lf 7822347307946563190800) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639157) (lf 8043618185729653817398) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571270) (lf 1157562559697469558) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020102025499227619388) (lf 108862657576996) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 3020234789) (lf 9372026936926361485336) (lf 3020234789) (lf 3020234789)) (node (lf 466993) (lf 9372026971011221946454) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 9224317867551502254088) (lf 16980353229) (lf 16980353229)) (node (lf 3522833) (lf 130853293113386) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9740061028098951421956) (lf 3424599) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12684992677) (lf 6862999530218191224862) (lf 12684992677) (lf 12684992677)) (node (lf 14027432139) (lf 891801246972297238) (lf 14027432139) (lf 14027432139)) (node (lf 1648379043718479918) (lf 6272568603073497448462) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 96217938911371) (lf 6198808649475800924176) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308936851) (lf 9371927868729675431980) (lf 16308936851) (lf 16308936851)) (node (lf 1728595) (lf 945864784204152902) (lf 1728595) (lf 1728595)) (node (lf 136905775308983) (lf 93468555034646) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 84628054252200188107210760) (lf 7895909108658213191704) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001394393259) (lf 9372080996614564446262) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564384969) (lf 7453124191697502322696) (lf 14564384969) (lf 14564384969)) (node (lf 140204578889951) (lf 134151425392676) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 100617059377319) (lf 7600815248872875294748) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105505) (lf 747686057956655112) (lf 2105505) (lf 2105505)) (node (lf 14967070879) (lf 8781289767206029213708) (lf 14967070879) (lf 14967070879)) (node (lf 3195163) (lf 9076743949046417866822) (lf 3195163) (lf 3195163)))) (node (node (node (lf 900812294115631238) (lf 3441009) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 91277957943850287122137102) (lf 8855274911780210950174) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197556295) (lf 765702107411333156) (lf 61028197556295) (lf 61028197556295)) (node (lf 9372026984762097385646) (lf 9224110705267177717774) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 82209907429036952849072136) (lf 7895918111459421437968) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16443154597) (lf 9297996778346138517550) (lf 16443154597) (lf 16443154597)) (node (lf 6241820755) (lf 17248632906) (lf 6241820755) (lf 6241820755)) (node (lf 136905775554777) (lf 9224281846451064619030) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 237581) (lf 7895963151853741735960) (lf 237581) (lf 237581)) (node (lf 12685107373) (lf 9372026955618059157562) (lf 12685107373) (lf 12685107373)) (node (lf 8255135827) (lf 90169080578056) (lf 8255135827) (lf 8255135827)) (node (lf 2105597) (lf 9224263840848648126502) (lf 2105597) (lf 2105597))) (node (node (lf 10920724719606218129416) (lf 9371729701549977747484) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 127008023060679) (lf 1157515273583230988) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105565) (lf 7453223273088327909388) (lf 2105565) (lf 2105565)) (node (lf 3522857) (lf 9224317903835385970762) (lf 3522857) (lf 3522857)))) (node (node (node (lf 42333143932933) (lf 3506553) (lf 42333143932933) (lf 42333143932933)) (node (lf 131404458745999) (lf 8855401012569777553438) (lf 131404458745999) (lf 131404458745999)) (node (lf 131406606491851) (lf 891803996489564198) (lf 131406606491851) (lf 131406606491851)) (node (lf 16846315731) (lf 7748542316153569624078) (lf 16846315731) (lf 16846315731))) (node (node (lf 3557007385) (lf 7822203192758487072784) (lf 3557007385) (lf 3557007385)) (node (lf 16577454263) (lf 9150548926545760272430) (lf 16577454263) (lf 16577454263)) (node (lf 65426780905495) (lf 17248927854) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105067163867) (lf 7305658340891777351716) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 855771900802154638) (lf 9150404799263056248856) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4228309023) (lf 9150566958536455831630) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 7748524298456525225992) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 7748524317148222898218) (lf 3482023) (lf 3482023))) (node (node (lf 1342104577880981547) (lf 7896134290838605381660) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14564270279) (lf 1098955283550339084) (lf 14564270279) (lf 14564270279)) (node (lf 16577781959) (lf 8781415867995595816972) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 9076870056433054236754) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 1204359) (lf 3522881) (lf 134156391448686) (lf 1204359)) (node (lf 102816082665643) (lf 8043735265026314502172) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564270217) (lf 725162012908371982) (lf 14564270217) (lf 14564270217)) (node (lf 2056427) (lf 7748524300655548481548) (lf 2056427) (lf 2056427))) (node (node (lf 9887797121271134789636) (lf 3277179) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 8781505959783715618958) (lf 9298140884738121613342) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532684431) (lf 1157540564095877158) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867093) (lf 9076743918260092289038) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1243022086335823876) (lf 7379517363785671557136) (lf 1243022086335823876) (lf 1243022086335823876)) (node (lf 135802505322663) (lf 9372026949020989390894) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441649815) (lf 16778535034) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204578660539) (lf 9076545771971115532324) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1318945) (lf 7896134288639582126104) (lf 1318945) (lf 1318945)) (node (lf 12819325111) (lf 9372026966613175435342) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 9224263824355973709832) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 9224263843047671382058) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3342667) (lf 11208417415) (lf 11208417415)) (node (lf 11068316686594672508940) (lf 6420241643651337650206) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 981897982156300426) (lf 1157555955648282638) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 138554573144268) (lf 9224317869750525509644) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 43433863553039) (lf 5756068777307456864272) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686313) (lf 9371900844932887904296) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 11409825834) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511255) (lf 9076536757075279380502) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118209782145159) (lf 9371927853336512643088) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416622745) (lf 9298086854736732602422) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 6272523563778688778248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245757) (lf 7748542328248197529636) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 99517413531813) (lf 6641539521041959993372) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564833) (lf 9372081028500401651824) (lf 1564833) (lf 1564833)) (node (lf 8523604059) (lf 9003083039456151584776) (lf 8523604059) (lf 8523604059)) (node (lf 3326229) (lf 9076870034442821681194) (lf 3326229) (lf 3326229)))) (node (node (node (lf 92918464454791) (lf 3473761) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941189349415) (lf 7822239229252087496734) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832738507) (lf 1157540563022135318) (lf 14832738507) (lf 14832738507)) (node (lf 132507191861423) (lf 8781325797102559870990) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 6420178585566483398790) (lf 7600761199080276983824) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 102266796671122) (lf 9371756733043346669614) (lf 102266796671122) (lf 102266796671122)) (node (lf 185823505596499) (lf 1157555959406379078) (lf 185823505596499) (lf 185823505596499)) (node (lf 135805189939383) (lf 7748524306153106620438) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7969822190145161576584) (lf 6862900447727854010392) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126004373065261226) (lf 8855364999165921312826) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14564368537) (lf 7305586267904576503816) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099734106334) (lf 9224471005331995918372) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 100617059360903) (lf 7895981168451274506268) (lf 100617059360903) (lf 100617059360903)) (node (lf 1736904) (lf 909801900177178632) (lf 1736904) (lf 1736904)) (node (lf 14966972575) (lf 7305586270103599759372) (lf 14966972575) (lf 14966972575)) (node (lf 3359007) (lf 137452242026566) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13624254603) (lf 3211639) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221927) (lf 8043699237328807100446) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644900102929465358) (lf 945846092506480676) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194321) (lf 8781397854696597929998) (lf 16175194321) (lf 16175194321))) (node (node (lf 114908697059465) (lf 6862945479326081286160) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424767508519) (lf 7822347324439237607470) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443416787) (lf 1126010968322555978) (lf 16443416787) (lf 16443416787)) (node (lf 2056315) (lf 130851950936086) (lf 2056315) (lf 2056315))) (node (node (lf 120958896832669) (lf 6715398552731947221016) (lf 120958896832669) (lf 120958896832669)) (node (lf 16980091061) (lf 9372081006510169096264) (lf 16980091061) (lf 16980091061)) (node (lf 122610245066955) (lf 7748380183268449107976) (lf 122610245066955) (lf 122610245066955)) (node (lf 3219847) (lf 115459861659686) (lf 3219847) (lf 3219847))) (node (node (lf 101716168335497) (lf 9371765730346996776988) (lf 101716168335497) (lf 101716168335497)) (node (lf 1035945575865450695) (lf 909815644810723340) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 2105553) (lf 9224110704167666089996) (lf 2105553) (lf 2105553)) (node (lf 3309867) (lf 9003083075740035301450) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 73733) (lf 3260743) (lf 137455329034356) (lf 73733)) (node (lf 129204227498123) (lf 9371909845535072895004) (lf 129204227498123) (lf 129204227498123)) (node (lf 1486237360290627659) (lf 1157516373229092878) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16040943819) (lf 9076689873965052117004) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479093899) (lf 3391869) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288719401) (lf 9372080983420424912926) (lf 3288719401) (lf 3288719401)) (node (lf 8781587041621250719886) (lf 1157555957258895398) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7852433461) (lf 135249460641806) (lf 7852433461) (lf 7852433461))) (node (node (lf 1237015) (lf 8043618164838932889616) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 8855364995867386429492) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164807) (lf 1157560360137310318) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372081034555501002938) (lf 7748398213060121411620) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 270353) (lf 7896161310237346398232) (lf 270353) (lf 270353)) (node (lf 12819292335) (lf 9371909876321398472788) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 9002920909869565952008) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 9002920928561263624234) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122313) (lf 3162451) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 6715398556030482104350) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1157560353694859278) (lf 1679437) (lf 1679437)) (node (lf 138554572898476) (lf 137448349712396) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 1216014783430656015) (lf 6862873421732043227152) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16174686377) (lf 9372080988917983051816) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 1098971778372239402) (lf 14027448465) (lf 14027448465)) (node (lf 1684415537923153974) (lf 91269531746326) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 7896026202252887867526) (lf 5829873772398985314328) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622809) (lf 8043744286519220420662) (lf 16711622809) (lf 16711622809)) (node (lf 5973385289) (lf 76974940848136) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345000124) (lf 9076707901557701165092) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12081004709) (lf 7822131141761518780444) (lf 12081004709) (lf 12081004709)) (node (lf 1548449) (lf 2105377) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 5534662810227242549260) (lf 6376054815) (lf 6376054815)) (node (lf 3326231) (lf 8781560015069509140550) (lf 3326231) (lf 3326231)))) (node (node (node (lf 110512261111943) (lf 3211631) (lf 110512261111943) (lf 110512261111943)) (node (lf 25841409253391) (lf 9150404802561591132190) (lf 25841409253391) (lf 25841409253391)) (node (lf 1810637) (lf 1157555956185153558) (lf 1810637) (lf 1810637)) (node (lf 140203773452495) (lf 6272631653468280750094) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7600842271574581174406) (lf 6198817656675055681552) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 133053390700690) (lf 7896026214343152943150) (lf 133053390700690) (lf 133053390700690)) (node (lf 1089990970954121427) (lf 1126008769299300422) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9150697582724241866934) (lf 9076689879462610255894) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107389981) (lf 7895918115857467949080) (lf 6107389981) (lf 6107389981)) (node (lf 4094124061) (lf 8855401027962940342330) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 8781325793804024987656) (lf 1794139) (lf 1794139)) (node (lf 9445881518900173848766) (lf 93469628776486) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1035923583082487942) (lf 6715398554930970476572) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1468220762757857351) (lf 1071945231127920648) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827037) (lf 8781325796003048243212) (lf 1827037) (lf 1827037)) (node (lf 3178789) (lf 9076897071433748742214) (lf 3178789) (lf 3178789)))) (node (node (node (lf 909820592747806859) (lf 3309943) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 131403384971431) (lf 8855364983772758523934) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858300559) (lf 1157555957124677668) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577896691) (lf 9076563774274997141518) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674638256168252850316) (lf 9297915697060171284496) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639143) (lf 9298086850338686091310) (lf 12416639143) (lf 12416639143)) (node (lf 1761367) (lf 1071972170840522834) (lf 1761367) (lf 1761367)) (node (lf 69827243499579) (lf 9003083047152732979222) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 2080563215) (lf 8855220865286147522584) (lf 2080563215) (lf 2080563215)) (node (lf 9298010295745849426076) (lf 7896161339924160348238) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9224371956933029675210) (lf 7305676339897124077576) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3285391) (lf 130853024677926) (lf 3285391) (lf 3285391))) (node (node (lf 828759099802173604) (lf 8855274910680699322396) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1035945575865442438) (lf 9395511308) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1990887) (lf 9002758782482003574796) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 9224471026222716846154) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 303109) (lf 3457353) (lf 9224480056511715786868) (lf 303109)) (node (lf 837765199746654346) (lf 9371927859933582409756) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 120410416455883) (lf 1157533965415399438) (lf 120410416455883) (lf 120410416455883)) (node (lf 15772246187) (lf 8781559983183671934988) (lf 15772246187) (lf 15772246187))) (node (node (lf 774704907479523466) (lf 3506557) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288702993) (lf 7822239234749645635624) (lf 3288702993) (lf 3288702993)) (node (lf 5436465229) (lf 1157560355305472038) (lf 5436465229) (lf 5436465229)) (node (lf 136905641074869) (lf 6125057705276382412822) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47832447049751) (lf 9298059812248247402512) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825541145) (lf 9372026952319524274228) (lf 3825541145) (lf 3825541145)) (node (lf 122609976533143) (lf 1157560360539963508) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072701) (lf 9224137738959569895460) (lf 2072701) (lf 2072701))) (node (node (lf 1319057) (lf 9150548914451132366872) (lf 1319057) (lf 1319057)) (node (lf 17114325167) (lf 9298140915524447191126) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 8781596009781667708936) (lf 14832804045) (lf 14832804045)) (node (lf 3440913) (lf 8781596028473365381162) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40133852274697) (lf 3293523) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611234445) (lf 8043564129339985739806) (lf 11611234445) (lf 11611234445)) (node (lf 12249052440094493458444) (lf 747686058896179222) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129856700463) (lf 9224470992137856385036) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113809185431691) (lf 8043465042451602014224) (lf 113809185431691) (lf 113809185431691)) (node (lf 16308953269) (lf 8855364991469339918380) (lf 16308953269) (lf 16308953269)) (node (lf 16174948553) (lf 1157562554597195818) (lf 16174948553) (lf 16174948553)) (node (lf 140204444672183) (lf 7305676347593705472022) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1677910025) (lf 6862891440528599253016) (lf 1677910025) (lf 1677910025)) (node (lf 8254873643) (lf 9371927874227233570870) (lf 8254873643) (lf 8254873643)) (node (lf 5973286937) (lf 9224002615577585745928) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711704186097745982) (lf 9076743930354720194596) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 161631296618535) (lf 9297870667660967264284) (lf 161631296618535) (lf 161631296618535)) (node (lf 2105529) (lf 1157503178686709768) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 7453124193896525578252) (lf 14967070935) (lf 14967070935)) (node (lf 3490073) (lf 115462009143366) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261243017) (lf 3309935) (lf 110512261243017) (lf 110512261243017)) (node (lf 34637770711055) (lf 7822257243650597011486) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523139655) (lf 1125988427595989014) (lf 44535523139655) (lf 44535523139655)) (node (lf 9372026984762366017710) (lf 90169483231246) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 44531361898505) (lf 7526983229984559317008) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443187381) (lf 7896044228741662457902) (lf 16443187381) (lf 16443187381)) (node (lf 1089990970954113170) (lf 13556596769) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 113643749955258445950812216) (lf 8781559988681230073878) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 155037179789340) (lf 9371657641756916432920) (lf 155037179789340) (lf 155037179789340)) (node (lf 8389107757) (lf 9150566947541339553850) (lf 8389107757) (lf 8389107757)) (node (lf 8255168603) (lf 7305649318299359805448) (lf 8255168603) (lf 8255168603)) (node (lf 1056889) (lf 108862791794726) (lf 1056889) (lf 1056889))) (node (node (lf 22542605918217) (lf 7895990175650529263644) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211393167559) (lf 725157614727577612) (lf 118211393167559) (lf 118211393167559)) (node (lf 1826977) (lf 6125057699778824273932) (lf 1826977) (lf 1826977)) (node (lf 3260711) (lf 8781596046065551425610) (lf 3260711) (lf 3260711)))) (node (node (node (lf 24740957921293) (lf 3424633) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015105872015) (lf 7896161313535881281566) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439695047) (lf 1157562554194542628) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846348531) (lf 8781541969884674048014) (lf 16846348531) (lf 16846348531))) (node (node (lf 14161207443) (lf 7379481334988652527632) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 9371900848231422787630) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003847) (lf 1126015366369067090) (lf 65426781003847) (lf 65426781003847)) (node (lf 1702429936633724986) (lf 9224470997635414523926) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 86441664369572614550765582) (lf 7822239225953552613400) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228341791) (lf 9298122896727891165262) (lf 4228341791) (lf 4228341791)) (node (lf 1126020867820241098) (lf 9002776794681489833992) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3350935) (lf 9076870032243798425638) (lf 3350935) (lf 3350935))) (node (node (lf 828759099802157192) (lf 7896107269240841109532) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12101460473106039095304) (lf 1071945231396356108) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16577847527) (lf 7453250294686092181516) (lf 16577847527) (lf 16577847527)) (node (lf 3473719) (lf 135254024044626) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 13355786375) (lf 3195211) (lf 13355786375) (lf 13355786375)) (node (lf 1053944579064422538) (lf 6715371534432717832222) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 129206375243915) (lf 1157540562485264398) (lf 129206375243915) (lf 129206375243915)) (node (lf 16980517069) (lf 115458116829196) (lf 16980517069) (lf 16980517069))) (node (node (lf 918828892453732493) (lf 3408255) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879702701) (lf 7822347321140702724136) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 1157533967294447658) (lf 7583965261) (lf 7583965261)) (node (lf 1117027414004367540) (lf 7748371183765775745046) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 118209782161559) (lf 8043708236831480463376) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639145) (lf 9297996782744185028662) (lf 12416639145) (lf 12416639145)) (node (lf 8191327264458147414166) (lf 5239505895649074839560) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658288700) (lf 8781541981979301953572) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3557105701) (lf 9372062965723380514840) (lf 3557105701) (lf 3557105701)) (node (lf 96718788214909369626001440) (lf 9372081014206750490710) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832738461) (lf 130851011411976) (lf 14832738461) (lf 14832738461)) (node (lf 3178773) (lf 134151828045866) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740205143287027277828) (lf 3318163) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11611185293) (lf 7600869293167915466782) (lf 11611185293) (lf 11611185293)) (node (lf 14027432139) (lf 1157533965952270358) (lf 14027432139) (lf 14027432139)) (node (lf 1648386740299874350) (lf 7305586271203111387150) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 113810124955787) (lf 6420169578360718196752) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550856851) (lf 9372026947921477763116) (lf 12550856851) (lf 12550856851)) (node (lf 1522266157846528083) (lf 1157540566243360838) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 135805995245751) (lf 8781415873493153955862) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 119307280507017) (lf 8043483061248158040088) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819325099) (lf 8043699252721969889338) (lf 12819325099) (lf 12819325099)) (node (lf 16711885015) (lf 7748272096877392019464) (lf 16711885015) (lf 16711885015)) (node (lf 140204578889919) (lf 135250937036836) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 96218610196615) (lf 7895963154052764991516) (lf 96218610196615) (lf 96218610196615)) (node (lf 9445588753034933305504) (lf 765700456466169864) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 9002650696090946486284) (lf 14967038159) (lf 14967038159)) (node (lf 3244315) (lf 9224317901636362715206) (lf 3244315) (lf 3244315)))) (node (node (node (lf 900812294652502150) (lf 3457393) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 97318524510375) (lf 9150422816960100646942) (lf 97318524510375) (lf 97318524510375)) (node (lf 43435743043599) (lf 891802890870751265) (lf 43435743043599) (lf 43435743043599)) (node (lf 9372022478413690945710) (lf 7305658328797149446158) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 82209907429036952849055752) (lf 8043492064049366286352) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 134702591025317) (lf 9371783754641110941742) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433491) (lf 1071967772794011722) (lf 7852433491) (lf 7852433491)) (node (lf 1153058410315284696) (lf 115458787917846) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 499741) (lf 8043537104443686584344) (lf 499741) (lf 499741)) (node (lf 12685107357) (lf 8855365006862502707272) (lf 12685107357) (lf 12685107357)) (node (lf 8255135819) (lf 8781388844198808289288) (lf 8255135819) (lf 8255135819)) (node (lf 2105593) (lf 7748542329347709157414) (lf 2105593) (lf 2105593))) (node (node (lf 97318121824421) (lf 6862999529118679597084) (lf 97318121824421) (lf 97318121824421)) (node (lf 118210990497927) (lf 747686058225090572) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810593) (lf 7748371178268217606156) (lf 1810593) (lf 1810593)) (node (lf 3162411) (lf 130855440597066) (lf 3162411) (lf 3162411)))) (node (node (node (lf 42334217805837) (lf 3539321) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 9298122870339612098590) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439694991) (lf 1157533967026012198) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056435) (lf 111060204470286) (lf 2056435) (lf 2056435))) (node (node (lf 5704491033) (lf 7895990169053459496976) (lf 5704491033) (lf 5704491033)) (node (lf 12282290327) (lf 9298122879135705120814) (lf 12282290327) (lf 12282290327)) (node (lf 103367511432038939215052822) (lf 16375881844) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067032763) (lf 7453232293481722200100) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 999887088878010510) (lf 9297978751853001097240) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8523341879) (lf 9298140911126400680014) (lf 8523341879) (lf 8523341879)) (node (lf 8389369947) (lf 108860778528776) (lf 8389369947) (lf 8389369947)) (node (lf 3514795) (lf 108863060230186) (lf 3514795) (lf 3514795))) (node (node (lf 1342104577880981547) (lf 8043708243428550230044) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 13490512009) (lf 1157559254048997388) (lf 13490512009) (lf 13490512009)) (node (lf 16577781927) (lf 9002776796880513089548) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 9224444009022999085138) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 1204363) (lf 3547567) (lf 135255903092846) (lf 1204363)) (node (lf 96218878664843) (lf 9371900838335818137628) (lf 96218878664843) (lf 96218878664843)) (node (lf 972891882211819656) (lf 1157507577135939598) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1925323) (lf 108861046964236) (lf 1925323) (lf 1925323))) (node (node (lf 95117487743115) (lf 3309947) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 9371927861033094037534) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131406606491791) (lf 11141390374) (lf 131406606491791) (lf 131406606491791)) (node (lf 68727597867061) (lf 9224317870850037137422) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1243039678521868292) (lf 7822239221555506102288) (lf 1243039678521868292) (lf 1243039678521868292)) (node (lf 135801968320663) (lf 9372062977818008420398) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631495) (lf 17249026170) (lf 122609976631495) (lf 122609976631495)) (node (lf 138004481663163) (lf 9224119724561060380708) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 270367) (lf 8855364980474223640600) (lf 270367) (lf 270367)) (node (lf 12819325103) (lf 9372062995410194464846) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 7748542312855034740744) (lf 8389369933) (lf 8389369933)) (node (lf 3326217) (lf 7748542331546732412970) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3391821) (lf 13355901063) (lf 13355901063)) (node (lf 97318390292645) (lf 6862963501421172195358) (lf 97318390292645) (lf 97318390292645)) (node (lf 1053955576194228362) (lf 1098966829294845966) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 138554573144236) (lf 130851279847436) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 43433863667727) (lf 5829855753602429288464) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879686289) (lf 9298122875837170237480) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 17248370730) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511223) (lf 9224110709665224228886) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 6715326495144419672198) (lf 9372026932528314974224) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711622837) (lf 9371873831031705026614) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 7305541231908302716936) (lf 1777753) (lf 1777753)) (node (lf 16980599005) (lf 111061680865316) (lf 16980599005) (lf 16980599005))) (node (node (lf 98967590600869) (lf 6715326497336932417564) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105535) (lf 9372081032898448162936) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 9076870015751124008968) (lf 6376087583) (lf 6376087583)) (node (lf 3211543) (lf 9076897056040585953322) (lf 3211543) (lf 3211543)))) (node (node (node (lf 110510650499207) (lf 3490145) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941189349391) (lf 7896026205547059920926) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980237) (lf 10805755926) (lf 13758980237) (lf 13758980237)) (node (lf 140203773485263) (lf 9076473702282449567758) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7600770206283894702214) (lf 7822122127965194256400) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133053390700724) (lf 7379517380278345973806) (lf 133053390700724) (lf 133053390700724)) (node (lf 120410953392339) (lf 1098987171535028294) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372063017957968363734) (lf 108861718052886) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 972878685320454280) (lf 7379409281792660979736) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548349) (lf 9298086856935755857978) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 7453160220494521352200) (lf 16711885001) (lf 16711885001)) (node (lf 9445881521099734106302) (lf 9224480012531250675748) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 127005875364007) (lf 8043555121041219354652) (lf 127005875364007) (lf 127005875364007)) (node (lf 1736908) (lf 945844441561317384) (lf 1736908) (lf 1736908)) (node (lf 17114587295) (lf 7453160222693544607756) (lf 17114587295) (lf 17114587295)) (node (lf 3440927) (lf 9003083073541012045894) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11476787339) (lf 3228023) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221903) (lf 7822347315643144585246) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929432590) (lf 11007172644) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194289) (lf 7305676343195658960910) (lf 16175194289) (lf 16175194289))) (node (node (lf 97316510998665) (lf 7822176171160722800656) (lf 97316510998665) (lf 97316510998665)) (node (lf 65424633159703) (lf 7896134300734210031662) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443449557) (lf 1157562556744679498) (lf 16443449557) (lf 16443449557)) (node (lf 69827377979483) (lf 134150485868566) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 990895282853224588) (lf 7600842268271616311320) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12684992669) (lf 9371927886321861476428) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356819) (lf 91268592222216) (lf 138003676356819) (lf 138003676356819)) (node (lf 3227907) (lf 8781596026274342125606) (lf 3227907) (lf 3227907))) (node (node (lf 97318121808009) (lf 7527109337371195686940) (lf 97318121808009) (lf 97318121808009)) (node (lf 963883583378350214) (lf 1157536164304470028) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1712289) (lf 7748380185467472363532) (lf 1712289) (lf 1712289)) (node (lf 3326251) (lf 9076870052035007725642) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 2483101701) (lf 3293511) (lf 137455463252086) (lf 2483101701)) (node (lf 102816082649227) (lf 8855419025868775440412) (lf 102816082649227) (lf 102816082649227)) (node (lf 181424653697099) (lf 765700456868823054) (lf 181424653697099) (lf 181424653697099)) (node (lf 16040943787) (lf 9224263826554996965388) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835723) (lf 3416479) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288719377) (lf 7600842277067709333544) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125297806) (lf 1098969579348983846) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104664576213) (lf 137448483930126) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 30238650343447) (lf 7600959357463881646096) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639543) (lf 9371873829932193398836) (lf 8120639543) (lf 8120639543)) (node (lf 118211661586583) (lf 1126030759531855982) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372081034554964132026) (lf 93469494558756) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1319071) (lf 9371900836136794882072) (lf 1319071) (lf 1319071)) (node (lf 12819292319) (lf 9372026969911710318676) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 9076707886164538376200) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 9076707904856236048426) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40133315338245) (lf 3195219) (lf 40133315338245) (lf 40133315338245)) (node (lf 11611234469) (lf 7600842271570151194654) (lf 11611234469) (lf 11611234469)) (node (lf 44535388921869) (lf 1125988427059118094) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 9003083041655174840332) (lf 1957999) (lf 1957999))) (node (node (lf 1216014783430770703) (lf 7600743184681767469072) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16174686353) (lf 7527055302971760164908) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 1157559256062263338) (lf 14027432137) (lf 14027432137)) (node (lf 1684412239320891446) (lf 8781397859094644441110) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 7896026205551489900678) (lf 6198808653873847435288) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1531963) (lf 8855401025763917086774) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 8781280757807751200776) (lf 8120901717) (lf 8120901717)) (node (lf 2089087) (lf 9224281854147646013476) (lf 2089087) (lf 2089087))) (node (node (lf 1368103) (lf 7895918118056491204636) (lf 1368103) (lf 1368103)) (node (lf 2105533) (lf 725156514947497992) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 6051171644292049518604) (lf 8523604047) (lf 8523604047)) (node (lf 3375385) (lf 9002920943954426413126) (lf 3375385) (lf 3375385)))) (node (node (node (lf 92919001391241) (lf 3244399) (lf 92919001391241) (lf 92919001391241)) (node (lf 61026049810471) (lf 9297978755151535980574) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832738445) (lf 1157559254720086038) (lf 14832738445) (lf 14832738445)) (node (lf 140203773452463) (lf 7305649321597894688782) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7600842271574514024582) (lf 6346391609265000529936) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1482805) (lf 9150404811357684154414) (lf 1482805) (lf 1482805)) (node (lf 981902380739747986) (lf 1157562556476244038) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9372063017957162926262) (lf 9224263832052555104278) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 6107389983) (lf 8043492068447412797464) (lf 6107389983) (lf 6107389983)) (node (lf 8389107771) (lf 9298122885732774887482) (lf 8389107771) (lf 8389107771)) (node (lf 6241869907) (lf 9076473698983914684424) (lf 6241869907) (lf 6241869907)) (node (lf 2105473) (lf 8781415882289246978086) (lf 2105473) (lf 2105473))) (node (node (lf 1035927981128999046) (lf 7527055294175667142684) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 179225630408775) (lf 1107974028146950152) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827033) (lf 9002686724887965515788) (lf 1827033) (lf 1827033)) (node (lf 3309861) (lf 9224471024023693590598) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155085) (lf 3342711) (lf 1155085) (lf 1155085)) (node (lf 105015105904783) (lf 9150512888952648220702) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967751) (lf 1107975679092113444) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846332147) (lf 7453376396575170412558) (lf 16846332147) (lf 16846332147))) (node (node (lf 7674638256168252850312) (lf 6420241635954756255760) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639127) (lf 9371873826633658515502) (lf 12416639127) (lf 12416639127)) (node (lf 48934106587159) (lf 1157555960211685458) (lf 48934106587159) (lf 48934106587159)) (node (lf 1702429936701104218) (lf 9076870023447705403414) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 4228112399) (lf 8043591147639215128600) (lf 4228112399) (lf 4228112399)) (node (lf 1564735) (lf 8043744299713359953998) (lf 1564735) (lf 1564735)) (node (lf 999920078253867210) (lf 7748398197666958622728) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293443) (lf 134151559610406) (lf 3293443) (lf 3293443))) (node (node (lf 792726454291169416) (lf 9150422815860589019164) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1646665) (lf 10805673996) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 9076545758776975998988) (lf 1990891) (lf 1990891)) (node (lf 3522863) (lf 9224480033421971603530) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 9597689991) (lf 3490121) (lf 9597689991) (lf 9597689991)) (node (lf 1053944579064430763) (lf 9372026939125384740892) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 113813212455051) (lf 909815644944941070) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175161517) (lf 9002920912068589207564) (lf 16175161517) (lf 16175161517))) (node (node (lf 918820095555379338) (lf 3539325) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3288670225) (lf 7896026211044618059816) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 1125991177113255974) (lf 5436465225) (lf 5436465225)) (node (lf 139104664330421) (lf 6272631657866327261206) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1252030385236410391) (lf 9371846788543219826704) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8120639529) (lf 9372080995515052818484) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068439) (lf 1157562559563251828) (lf 135804653068439) (lf 135804653068439)) (node (lf 68727732084829) (lf 7453376408669798318116) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1351717) (lf 9298122867041077215256) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 9371927891819419615318) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 9002956938666584981512) (lf 16980353237) (lf 16980353237)) (node (lf 3457297) (lf 9002956957358282653738) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134926016521) (lf 3342675) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686309) (lf 8855220868584682405918) (lf 11879686309) (lf 11879686309)) (node (lf 12249052440094493458444) (lf 1157516373765963798) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 69826438094895) (lf 6051207674188580175886) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113809185431687) (lf 9371630615761105649680) (lf 113809185431687) (lf 113809185431687)) (node (lf 12550840467) (lf 9371873825534146887724) (lf 12550840467) (lf 12550840467)) (node (lf 14027399313) (lf 909835987185123398) (lf 14027399313) (lf 14027399313)) (node (lf 136905775440087) (lf 7453250300183650320406) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 3825410057) (lf 7379400274593406222360) (lf 3825410057) (lf 3825410057)) (node (lf 12685107371) (lf 9372026953419035902006) (lf 12685107371) (lf 12685107371)) (node (lf 8120901657) (lf 6051171642093026263048) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711701987074490430) (lf 9224317882944665042980) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 161631833489447) (lf 9371657643955939688476) (lf 161631833489447) (lf 161631833489447)) (node (lf 1450145) (lf 725162012505718792) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 7748272099076415275020) (lf 14967070927) (lf 14967070927)) (node (lf 3522841) (lf 8781596043866528170054) (lf 3522841) (lf 3522841)))) (node (node (node (lf 756688309946753158) (lf 3342703) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 61026049777679) (lf 7896044219945569435678) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523106831) (lf 1157562553255018518) (lf 44535523106831) (lf 44535523106831)) (node (lf 8855513644349823500462) (lf 8781388847497343172622) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82208726765350394861289480) (lf 7600770206279531741200) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12685058213) (lf 8043618181331607306286) (lf 12685058213) (lf 12685058213)) (node (lf 1744981) (lf 13557309514) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259286072) (lf 9002920917566147346454) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 155037179789342) (lf 6715371531134182948888) (lf 155037179789342) (lf 155037179789342)) (node (lf 8389107741) (lf 9298140900131284402234) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694859) (lf 7453223270889304653832) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056881) (lf 8781541983078813581350) (lf 1056881) (lf 1056881))) (node (node (lf 26940786663433) (lf 8855220867485170778140) (lf 26940786663433) (lf 26940786663433)) (node (lf 127007486189767) (lf 725162012774154252) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810649) (lf 6272631652368769122316) (lf 1810649) (lf 1810649)) (node (lf 3309863) (lf 9002956974950468698186) (lf 3309863) (lf 3309863)))) (node (node (node (lf 42333143965709) (lf 3449251) (lf 42333143965709) (lf 42333143965709)) (node (lf 131404458746023) (lf 8043735266125826129950) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532717255) (lf 765703206922960934) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 9076689875064563744782) (lf 16577880275) (lf 16577880275))) (node (node (lf 1728659) (lf 7527055287578597376016) (lf 1728659) (lf 1728659)) (node (lf 12819292327) (lf 8043744282121173909550) (lf 12819292327) (lf 12819292327)) (node (lf 47834326425623) (lf 1157562557281550418) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204713140411) (lf 9224480004834669281302) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 105014031999119) (lf 7896026202248525037592) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341883) (lf 9371909873022863589454) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967331868874) (lf 9076563770976462258184) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3416479) (lf 9224443984833743274022) (lf 3416479) (lf 3416479))) (node (node (lf 1400875) (lf 8043699236229295472668) (lf 1400875) (lf 1400875)) (node (lf 1477229061658451976) (lf 1157555955514064908) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16040911047) (lf 7748398199865981878284) (lf 16040911047) (lf 16040911047)) (node (lf 3522871) (lf 137453047332946) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 10134610055) (lf 3244363) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 7822176178857304195102) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 10805690382) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980517037) (lf 8781596011980690964492) (lf 16980517037) (lf 16980517037))) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 9298086847040151207976) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 909820594022334506) (lf 5436448785) (lf 5436448785)) (node (lf 1135041812513849524) (lf 90170020102166) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118208171532435) (lf 9371873810140984098832) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639129) (lf 9371846809433940754486) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571222) (lf 5534653800828964536328) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025499227422780) (lf 9002902910864219226148) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 2751766533) (lf 9372080980121890029592) (lf 2751766533) (lf 2751766533)) (node (lf 1564861) (lf 9372026973210245202010) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 134149546344456) (lf 16980353181) (lf 16980353181)) (node (lf 3227925) (lf 135251339690026) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740205152083120300036) (lf 3375457) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12684992653) (lf 8043591150937750011934) (lf 12684992653) (lf 12684992653)) (node (lf 14832738507) (lf 909815645481811990) (lf 14832738507) (lf 14832738507)) (node (lf 140203907735783) (lf 7453160223793056235534) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113811198697611) (lf 6641530507245635469328) (lf 113811198697611) (lf 113811198697611)) (node (lf 16308986039) (lf 9372062976718496792620) (lf 16308986039) (lf 16308986039)) (node (lf 1522266157846528083) (lf 13288874054) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204310323415) (lf 9002776802378071228438) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 828750302635278472) (lf 9371648634557661675544) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16845889723) (lf 9371864826031473524794) (lf 16845889723) (lf 16845889723)) (node (lf 14564384921) (lf 78074452492296) (lf 14564384921) (lf 14564384921)) (node (lf 140204578824415) (lf 137449960325156) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 127005338443943) (lf 9371702679952213475356) (lf 127005338443943) (lf 127005338443943)) (node (lf 14295867593) (lf 891801246032773128) (lf 14295867593) (lf 14295867593)) (node (lf 17114587351) (lf 6051207673089068548108) (lf 17114587351) (lf 17114587351)) (node (lf 3277083) (lf 130855172161606) (lf 3277083) (lf 3277083)))) (node (node (node (lf 900812294652559497) (lf 3482023) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 97318524510351) (lf 9297996769550045495326) (lf 97318524510351) (lf 97318524510351)) (node (lf 61028197556239) (lf 891802896977936420) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974385) (lf 7453232281387094294542) (lf 1974385) (lf 1974385))) (node (node (lf 79724190736521) (lf 9371657637358869921808) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460773) (lf 7600959373956556062766) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564368595) (lf 1157555959674814538) (lf 14564368595) (lf 14564368595)) (node (lf 9445854497302812229816) (lf 8781596017478249103382) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 761885) (lf 9297915701458217795608) (lf 761885) (lf 761885)) (node (lf 16980091067) (lf 9371873840927309676616) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439179) (lf 9002749773083725561864) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105585) (lf 111061815083046) (lf 2105585) (lf 2105585))) (node (node (lf 101716168335525) (lf 8043591149838238384156) (lf 101716168335525) (lf 101716168335525)) (node (lf 127007083520135) (lf 765700456734605324) (lf 127007083520135) (lf 127007083520135)) (node (lf 1777873) (lf 90169349013516) (lf 1777873) (lf 1777873)) (node (lf 3195179) (lf 134153975529546) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9887652997286160605188) (lf 3187075) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8781505959783715651750) (lf 9371909846634584522782) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405532717199) (lf 909818394999078950) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990867) (lf 9224281842053018107918) (lf 1990867) (lf 1990867))) (node (node (lf 5704687641) (lf 8043564121643404345360) (lf 5704687641) (lf 5704687641)) (node (lf 16577388711) (lf 9371909855430677545006) (lf 16577388711) (lf 16577388711)) (node (lf 119311441748167) (lf 17248977012) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204578857179) (lf 7748380198661611896868) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 999903581619609750) (lf 9371765728147973521432) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4228243487) (lf 9371927887421373104206) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 8781541966586139164680) (lf 6241869853) (lf 6241869853)) (node (lf 3547567) (lf 8781541985277836836906) (lf 3547567) (lf 3547567))) (node (node (lf 163830319906859) (lf 9298086840443081441308) (lf 163830319906859) (lf 163830319906859)) (node (lf 114912455614601) (lf 1107974028415385612) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 9076563773175485513740) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 9076897078030818508882) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p40107 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27224e1c9c306aa27c2367c5d30eb21b3a8d3c3a70ba606028d2c5992325468e11e81a8a34314e41e2519d8b964674399519f8b26466a8cec899107d466e1b19190a3330d8c8cbc1910b3205928cac29f037607ca8c9c35d232306440b25177a2ee15ba8c7c67d0591463605280a31285462e33785f0a31320241e851878a8213aa8c2d029219d45d625485b722fe45d42f48415230715041e351818ba617541de517f8b1a163c1e3517d8c1e19528bdc9490142259a3fec7fd073945e608a8972a2eb12a48ba85e8a2ef133c268867b0ae51fee3fd839ca2471b2c89186c90cee00241ee851c82fb063c0be517587f6122a8b9c3d900111b3e24584910c1a1952365c6cb0bda1b3a425c77f109545c63bc8874a2df110c245484783221674049c09302cd1df63be88470b9545b62ae876ca2d712a41ec84068ff71fec44cc89b113145a620a856e8f4f22043d351679e6e1564797516583e600a420351638a8e1b828b0c15722bf20c43dec8690f79457619f867d05ee0b1a8adc6050c55456619f82f722af19f4166515585ae06b28a9c6050c512f6e1528361034a2f665ed8bd9077945461528361034a09028a7cc7318ea0ef2894c193225217841de514d834a07d28a5c6750be1452630985f0a28315148a051478bfe17c28a2c361054a0ef209fc193027d05ee0c7817aa28718142f851418a920f1289fc77d100544f62dd856ea277063c0c98940a27331dc63c83bca26f00a4004513583be06aa899c60b222144c626290a7a14e1e9a897c7bf10a61f8a896c42d0821418e2079063040144ae30585f9214944a60c98144a24f0e1c1a25125831e0e240bd478d8f1a220440e51238bfa17ec890c02b0011447e85387d0a23b207c418511b8f82446641e8886a22f02bc88ad1071015444e813881ca15713dc85583d0a22317dc2f8510f8c2a17c2886c60f0be1442e30790fca21302bc3e9910790d21e3a882c24321e9440e30691018cf243f287fc615085513ce308842a89df13cc27785caa1fb17d42f850fb879e1d964048765103a103a87cc7390bea1b4287ac61321e943de28684d4a1eb0d0c10e50f38c1617c239bc7510e6d43c61ce885d10be2002877c23d03591db60ab87bf0eda208420950ed9062220e4348882a1d7018c1168094a1d319e42f84839913620e2873c6790d9920a644d8828a1cb418c20850e380ca110c04b5077849a41da870c7df03fd41de0ff90770fbd437e2fa86cca1bb1f543d4c8530f51436e3af875b0eb22e243198b829823093c12b8c10a1b3176c2e980f70ae1435e2ad90aea0db17941dd83b9012203b23b4d06d0c1619f43b485f0a17342e41e7480f907a203a86ac2e302611dd63ec84c50eea20da867c24d04051dc600b80c68ed341b4305875b0eb219f438487690e160d0c197854d0ee1433620383c4a1970044841d09d000241ec3de50718012005c0f947718ebe1d6c66d8ca720e21d7c3ad87e50ee2208c84184108ed3432c83685f70bea182c3ad87590cfa1c2c1a1832f0e1215340d7875f0bc2174c1dc83a70ad6146c86690cf1a0613d485784c508a620bc41886590eca1da413e87d10f7a06e417182e7189203cc00f813121a705ac0ab50d18eea1f9a867c75f0eb2090c32c845308fe42bc659824d18594336836860b0eb61d6433e87090ad633aa865d06d0bee3302864c7e5218f00043b7c7710edd41ce8398412a18b104c8318202a1871dd43ec50c18fb20f4c85fc77510211eee0b68157015e1eec85ec8810f1942ee2878027026142e6407883d0fad42de26b83c6a16b0f3c1f783c2a16720243b2881d082542c685483d2a15f13d4856c3d321571314854c809214f2204417481f90d2207a836c75b0eb21814836867d0e11429633e85f0a147110c1e350a18886189284fc83109851f763e687dca1231d7c3ad90908f731ee43cec87f0f3942760ad8154a13700640045099803207ca84bc83d106942561028626a127214c4195091845e189a836d06d0c0a176c2e9908d0add423e12781fea11b1d7c3ad84410c49422e12b81b8a0db18143ad87590cf61c2c2b5834320d9132e2658008a113056c008810aa10f01340f95085801208240d647cd90fe1f32841c42d0c49420643f8788a0ff104483ec001103e41ee4348766a0eb011c077506d865e15343af875b20da32ac83a8624a0f3037c00b8061019141de81381b4a0eb337c3af875b085a1044839c8230ee21f94838c20120df087c313506d8ebe1d6c312832f194e153421690210fca1dc4411841119b541ae3558b06a0d3018482f50678eba1d6c16d869aa0cb418420950638fca418641e8822a0bf008c004505d81be101a82dc45b20b3104c82bc3d320ab40dc40e50538eba1d6428686c6a0a3087c0ff504f8bca174c07a80270a1e0fb4098848f017a0022826c50f07d9412e2728698a093116c31d504781e6411600f8008a087056c042504180c240fe00b8008a07b0184004503b837240a410150398fca080a81bc88110111f8643487e0a06b337c2ac8cee95871d743ad8ac315d61a1c576503396fe18cc5bc50318d8e0c0428e502f8a1e1352816d021205706e4814c7df204f22043e8502588b60f4a811c75f0eb209b432a5021849e080a80fc3d1203b0fbc1e2501b8eba1d6c3ac86cb05621a6a80cc5fd0d91405e25082990cc1) (ReplayFast.packedGroup 6 0x9f48d38b05151602844938089010e18b20e1c7590ebe02344cd8c490386088c06b80090bb60eec1d78461162a03ec0b28a1688c31d7c3ac85d307760e9c159809302fe043c5454297821e024a111c75b0eb21d7c5d285db0ba60ebc1d3806300c201946068769068a15cc6188b5b0dd62e7a0e1cc490eb21d7c2e983bb074e027c0c1816d151506f63af87590bee45f206bc0d7011a485c3ac875f0bca174c1dd83b9074e03bc00c81832419035e3ac875f124e035c0de804d16c6128c2e98017074e0eec00c81831516006c00e802d011a266c1dc83b503da070c13e8b050142088c6068c07182248542fa8c2484471d7c3ac81bd00360ee41d38017124e00b406b804d16c6128c1da81ed038609f400e85e508c1070e0cb87590ebe02344cd818b00de1d6c5d281f7045a2af41aa8295044603743f4888f0f2506f606b87590ebe249c2f283b9076a0a5c36a8b6309461de40f981bd0386118636784608ef30014001802120e11b568b280d688c3035c3ac875f124e1d745d1808d133614dc0c5806f0eb62e943a78b850daa2c1432c80a5051e309460a80d908c2116c3cb8c190ef6110c42289f90b0e172a36ac75f0eb20ee41d381bd04fa0a143078652852f0ee41da8b6881af1d643af8927000a000c046899b031601bc5558033052e1b548f68c910ef21e5406e80d70936027c5c291732411324601987590eba1d7c5d183190a6e062c2f285e10f6204ec0868407000a000c3af87590ba60eec1d3917300462e145da818301462a2a36ac7590ebe249c5558297011a266c01980030eba2e8c18c8537031601bc3ad8ba50e9e176c1dd83af002e006400e801b00be324406e87950ef21ec443a813b242a1a8c36a8685171e0efc0b2809699231d643af85e51921485e0118017004217942f083b9076a07cc20391eca42b1d7c3ac85e10ba60ed41d3852306122e6c0898092a4131d643af85e507720eec07789271923174c24d849f170a45bc4fc408da38a4824079808c8fef1dfc3fb408da41204343af87590eba1d6c2ed85d3077600240308065011a469c50b8a8b242205bc3f88093029605245cf8b5b0ade0ac433f869a9137094c64647f186f61d643ae875f17460c3c3ad8ba506ae162c3a785db0ba6052c5cf85730dca1da438e82e911161e0644d87f082df1d6c3ac875f174a0d5c2c583bb234e2a2c086875d17461d3c2ed85d31852052c0b78b9f0ae61b943b4871d1922222c17e878101261fc418782e8a4231d643af83bb234e2a2c3ad8ba50eba2e8c2f085db0d021a143438b8f162a13ac908813124270ac40a48b5aa4231d643af83bb234e2a2c907c4c702962e7a046c75b0ebe0232906ca8b241731240b68c20a4130eec1da85e102850236046808b0c59481e1488662a3a301a48e852058ebe1d642fc82790ca92a6e6608cdb08b633ea2e4c68706262a6c2e486d895371a1c54d514d87720ed48a652038ebe1d6c31352018f8a20fa8ffc061234d47f63bd87968f8b226c3e251fb8012005c2034865910221928fcc1e1035547de01b8bca933b26743548998a3eb00d45e551f38d522e6a8f8c75d0eb61d645d386a9173944a61dc83b5075e0e9c00d8025225147be18c91d8a3db1d7c3ac899b15562d8c01c8bcaa3d7043c3548c52a3d300cc5e551e7803e03ba8f2c5e507760ee404e809b00c203ba811c60f204545962f285e107720ed4026916496d300a40f949f98ebe1d6c1dc83af0c5a27e45b491ab23c3419c1204b698eb61d643ae8b69239e2daa5b3c75b0ebe47843164b3f8ebe1d743ad869b0bde18924fcc75b0ebe18b411a87590bb60eec1d786250c0a181c59f816513f12cfe3ac85db0ba60ebc1d383450ae62cfc0a68b66a3c71dec42e51e187720ebc8d58240a3bf1b648eec3f710f2205642f8814a3b7011400451d180420022838c3b9076a41c259cc5e107760ed40a191c5166b03cc004452f81e6426a049cb350eb21d7459c875f0eb618942978092963f0a6c252866295370d4c3904093a3a21d7c3ad8b350c4a189c3ac85db07760ebc8ed8a9b0126279254dc7590eba2ce43af8b370eb62cec3a785e107760ed42c583570e424764446839b062e0c643bb8a9b12fe21640a3866300aa128458f51db8eb21d7459c875b167617842ed86810d0a13ac59551d986ae162c36c872110e6475e447888c8a5f14bc2998b2b077e2c7a8eac5e507760ee404880f0a3a31d6c3ae91d123a719c482551d18eb21d7459c875b1676473e3418cfea38f1d743ad83b9076a17c434d85ff17fb06940f64b358eba17bc3ad86090c0a2ff48e386990c0e1d642ed85d309ca15b459a91cd9a0e472666d855719d52ff63ac875d16721d6c59d868317fa1d7c3ad91c897fb419c5fe51cb868a0b328e4c23d08a218b28e3c3b5075e0e9c170865b868a0b1a32cc65b0bd619625fec759075e176c1dd816913ca056c5fe51c58bc20eec1da81430032051a8e1c06700114706667845b1a21419e3399066a37f1d7c3ad86030c4946f62628833800220cc429876aa37717d432951b98ebe1d6c3ac860b0ca617b438551b78bee0fb28dac7e1106146ce09a800100821d843c1c87f0f0542fe3ec90bf07a146c61dc83a70052008c13e51af804e0fb28d6c557098546ae3af875b0c1218928d4c7590b8617a24e4c3890301270e4e1834f0696)) (q (ReplayFast.packedGroup 6 0x21243cc4795877617941dc9074886b0014001875b0eb202343ae85e10ba60ee41d3862f0c6a2c241429129038a009400d8029133e2cec89184348dab17942e983d90921036614d84a501b11b4e08885898a462e7221ac5230da90c4e1dd85db075e0594189439b989213dc67543138eb61d641dd85e507720c4c8e2899f0b120e6c21a8b6501e2459449586a1a3d22ab22c4c75b0eb20c4c1dd85d3074e006400b84ef8306482c54644358eb21d6c18991c5133e000c50c83bb0bca17841dc839b16ca101c350802301de025a1cdc7590eb647144cf875d174e0c64340808d0e9e0eec2f283b9111a00d409a892b23ce3122189c7590eb60c4c58b8a1903121a043ae8ba7011a1d3c3cb843516ca128429984ef005a22341fb839b062e0c644098aad133e21dc02787951256056c06e44ef8eb61d6467583bb0bca17842ed85d307720ed40a38bcb133e00e401a8aad1256453407891e50886336c2b78559174110d63cb87590eb628640c486810eba2e9c046874f077617942f085db0ba60ed42778147080e267c0de83190a6e01bc3508b6b093a162467586d910e621d44478877104e210c21a85cb0812154c2b78ba08d431d6c3ac83bf01fa2e42277c75b0eb21d745d384ef062e0c645568055133d13be3ad87590eba2e9c350899f0a6e0ff4016879703121a04046874f0bc2174c67586d901fa21d443d8b9110ee21241df88430f6a2dac09d849d0b120434277851d17391a861fe802d0f2e0624340875b0eb21d745d3808d0e9e0144495829b094a33ac66086a11a061b4c33688750d3221dc1df879516d601dc06e46a18eb61d642f085d30d4613d428d8b9c86271d6c3ac8a190d021d745d3808d0e9e0eec2f083b5059e0c4c35080fb133e051c016888d16ca0efc59f488d894214cc8ef47f1955a47dc5b247cb8a1e04a23d8c3fd07851b563ad875923e21b545ce477f8cda17c23bdc3fd00b91c3e3ae875913391b560898c5289971d7c3ad85eb0c4d070e2ff9142837b070c33981bd0eba1d6c34d81f9856e00220e1c5db075e0eec0b381bd0eb207e436a84cb038617b42f7821d0e1e1c363868a1513e6053c4db470f8ba60eec1d3817f234e030c1f6811f00111c3658a8a6102962d620e1c1f90c1207e40de875d0eb6086c34c91c7045e176c1d783bb02ce17941dc8b67077e2ce402e80f101ae070a36ac75b0eb219bc309870a8997176c2e981bd0ae219c43ae875b09961a620fcc1f90bb606f43ae875b0eb2174c33986d50e16184434c84cb0add1b562ed85d30f2e15c20fcc5db075e0eec0b381bd0eb207e436a8b5913e6052c3bd8a608dab0ebc83385db0776059c0de87590daa28543bd8b148dab0ebc1dc82410eb61d641da83a7029a28644e586eb196a300c110914e83f31d6c3ac866f0e1906f61dc83af037a019c8f081f88cc71d6c3ac87b0883b1d6c3ac85db0ba615cc2b786050cf61c2a187c77f0f9507e60de806900ce027c2ed83af0776059c340875f0eba1d6c3ac85d3074e480c2f585ef0d3218b430283bf0ae60d143cb83e907d602d405e80bf0ffe198c20e830f17ce2f845f581f90ab22d62187c75d0eb61d643a785e107760ed4187814700ea24a44958917116e14cc8f7441d8eb228ac0a58aba861f062404682910eba1d6c3ac874f0bc20eec1da802d00b2050c08e8093061e129403a80db15822afc3cc8357227e1b52187c75d0eb61d643a789291256245c187853323b106f63af875b037a1c3c3bb841d0c4d1dde3af875b0c591c3e036875f0eb618243134663811a1d6c3ac874f1196270c252829b0e1e22343bb88590cc51c3e3ad875914321d3c2ed85d30e421c6c2be86e50ae62852106d0f10cc506f61dd85e5077203b42ed875b0eb2174c1da8b0500d6083410481bd045e1e5c0f6856f0e1e1fc45adc3fd00b52c560a68149150d06f6582806b0ba6179410381bd091e0ee41da85ff07d207341fe822f03e92c160368abd8c0e42323ffc7590ffe276a50bcc9918f2249e19a8200924b17dc32947ff8eb22c040a68adc8fe3174c2ed856d0bca0ee41dd80ed0eb22fcc66d8bcb184233ac68380d30aae24920e1c759137e232c8f4893e811b1d7c3ac85db07760ebc04681c302ce285a3d8c6050e1d1b5618783790739118600b91c2852f03dc004422380d600220e1c08d01af056c5f9408d8eb21d7c046899b01ae2c5436a816f8bb60eec1d7816481af1d643af82231516070c046899b0bc2176c2e983bb075e1fa40b28a1701fa2e3c06b810d02222e6c907851e81af1d643af83af0bb60eec06b808d1336070c3f4816f052e00240b28a1700ca1a041118a8b0fe2484c049429781e603dc15984610f62024a0b7c7590ebe088c54580d7011a266c3ff816f001203cc1598297189d05be3ac875f04462a2c2ed83bb075e01840328c2902ca05b450b816f189d1ffe0e187e90eb21d7c1118a8b01ae02344cd875b174a1d745d185e10bb60eec1d78685171e13ac07b903d02ca285c908814902962d6c5cf82b1098e024c8f58b9a8fd31d743ac85fd05fe19e436447b18eb21d743af8ba30bc2174c629851f23e51e5e3ae875b23a51e4e43b87b08447035c111877b80121de62e983bb074e03cc0bf46d581f6285a367c7ff0739088e1dd91fe8387035c0e18b350ebe1d6c3ac83bb07720e9c03180610446) (q (ReplayFast.packedGroup 6 0x2352446c0670bca01ac2f5875f0eb61d642e9888d0bee122c32c8903840e189a446c06b0bb6174c2b983bb00ce469c1d7806302ce0ee42f280ed0eb20e9c247888d19ce306466f8903041e0a1438685fd0e62338a481c75f0eb224244948c8104ae240447c8631120524a63ac85ff0bfa32e467184630e62247a484c75f0eb224a405180a5146e18c451c488d80d6176c2e985730776019c8d380630772179407683a7111a242422f845d1a2233142ae85ff050a23fe49588dd014e23fa495c0a3014a28d2484c75907720e9c6128c3108b6157460a85ff0bf60a146168731011a18d4580488d80d6174c03385e5091e176c2b983bb234e0ebc0318167077203b43ad8759111a2fdc6128d110aba2df44fe8b7f123a29ac374807501422d0c559820515d1223603585db0ba615cc1dd8067234e0ebc031816707721794076888d1862132c1038209122e24a44848149118924a648b80a113a2052c57449178ebe1d645398a6d0c6628ba446c55d0ebe1d6c3ac8b7916fa2dfc31986e915d2083c5a148758bd617942e988130bee122a42ecadf16be18cc5ae481982da1e3e057800120f61e3a409c75f0eb20ee41d386590ca617e413e468f8d1e17c23f8c2a701d91f6e31d840f20c221523dbc5b90e991ed6567906b15f51ece81481fc8f370be41668389024d1e5625c82af01dd1dde257858f0bd11c7e25b80ec8daf1a5c2cb872c82d306440b446d5877a0b4c12046d3826204ac00c8325028d1a8633c866381ee1352330c3570e3d162629d85bd095217a2277c6030cb912762ff85f7050910d600f80c4883b172c900817487eb01942124313802e038c0f3805a828b33ec1278c8881af42fc0db40438eb21d6c1fa8b91062633fc06b8145008617942f084dd19d60f1407b91fa87eb035c021875b0eb20fd40048017003e47145e58c49026a267a1fac3130bc2176c07b84ea81af1d6c3ac85db008601841d783bb01ad0516021875b0eb20eec2ed83af0046051481e80d6828b051418985e10bb603dc1ecc4eb07890c5e135821c8533107433141458086008c1fe875b0eb20ee41da8145155a07cc2ff8bcb00861d6c3ac83bb0bc20ed40a3899f026a312407982fd0012049c05d81d0828b051402183130eb61d641dd85e50bb60ee40e981a90532267c8f4892b01e2024481e83c701ee461a14cc3bb0bc20ed40a3404d8bf601320edc063001105be2f98c688087010c0a2c31319fe31a43ad8759076a0ebc14c404b8c124242024c6152119010e024804306261d6c3ac83bb0bca17842ed83b9009624ac07780ed07fa0f141e184eb01120a5a025c75b0eb20ebc2ed83bb0096051406bc16901ae28620a2c02d011a129414d818d00920f243ad87590eba2e9c03780dd0f36201c40c814516ca14cc1fa414587fa0122025c04b0289013633b905280971d6c3ac806f009a2d941dd83b50bc2051c4cf80d102de012c350404d8eb21d6c1dd83b50bc2051c4cf875d174e013404641458eb21d6c1dd83b50bc2051c4cf81970bb60ebc0b48a1901fa03ec5c88b17028a01d403b8ac116d606941df87f0828b1d6c3ac875d174e02341da83a7176201340198b65155a0efc5ed8776809305143ac875b0bca0ee41dd804901de24ac6108bcb01a62fca0a2c75b0eb201bc2f283b907760124077892b0eba2e9c04685e1076a051c4cf804d080e2d92026c537094a0a6c0c6803501ba0fdc3cd88071031012e189875b0eb20ed41d78a1901fa03ec5c88b17077e0b840d2809c80930124026808d0eb61d643a783bb0bca174c1dc8c211982012c0a28661094a126424e892b17122dac8b780ec828b01241898cff009a00b43ad87590eba2e9c1da83af10ba218c42f88070fb605144cf8055155a0c5c0ed819705330b841688b16828b1ecc43c8bad19821d6c3ac875d174e1d3c2f085d3063214dc36b813b0d4613ec0868588809b02343ad875905320a6c556805312550126016875b0eb21d745d3808d0e9e2d9425085330092267c6108cc107ee205c42488610096198480b829b155a013c495404b8eb61d642f285d30c5e118c2488b8880930124046875b0eb22d94250802d0eba2e9c299810d03160c6409d87b7100e20641fb40498eb61d642e983a7077613ba021c75b0eb21d745d3808d0e9e0eec2f285e10ba60e9c0258b65094214cc026802d003a00640c18a8d1842330462483d9133e010c024892b155a0a6c051831717121244317866110ba217c43c81450dad0f663ad87590eba2e9c299808d09421d3c2f085d3063204445ce85230d46477436b41458d4613ec2c4404d8eb61d640258b65077617942f083b9076a03bc495804d004e05148fa899e809b1d6c3ac85e50ba63084660804d19b6122c22e8b88809b1d643ad85e507720eec077892b009630845e580d30786110c5f9404b8bca178421a83d9080e10d436a862f07b202343ac875b0f2a24ac252829b031a1d745d3874f077617842e983a7005a0064026804b03062ab44cf8a8d062e14dc330885d10be21e43d986d702761a8c36944358eb21d6c2f285e1171210d43da8027080d1ed63ad8759171210d43ca892b077617842e983b5074e05140c1899f151a028c5da803322ca2ab221ac435011a12643ac875b0f2a24ac14d818d0e9e0eec2e983a7005a00640c18a8d0146198406d88610f33) (ReplayFast.packedGroup 6 0xb8c15e82b3043a1a6c12184eb122e43fc229901d169a326458a899c969b42e40dc499d8eb61d6453689f316a21b9c5a749178bc2174c28e85db0ae217942448d07169a2c540dc87d90ff2215c5d3863d08b6334c27b8c408c7b1d6c31e891713e626725d3ccef09ee31325a6c75f0eb229b481a89f316a22d343188b40972b2e541e9484f90d2213a58dc55916dd20264048600959f1cc42ad84f9172d20261da83a7159e03cc184877921b217842e98ba70a36020c2f685eb0ebe1d743ad875904e6196410e845308fe0adc34d8b6b1012333c63e8cbd187a32e42ab82e709f22cb2404cbdb16361d6c2f5875f07a62024440881d0c4a10b486b840f19a52b3e56782730c012b3e5d38acf0c012e663af87591a1a338c679845b0aae2e625d1cbdb2382339a567c75f0eb21964229847f19822f6c5678ba297ef13d46754be7a0fa104a5d1cb1b17452f8686b8c8497b7346c67b8ce7176315648574ba78bda03dc5d384d5176218025dac7310de92ec63af87590bb6174c139865908fe15ca5d3c0f70106174c2f090450a452e8e1e98809110220745d0ccdb173715742094b99a0662ba2536c75b0eb229b45a5476f80021dbc3eb4b9590162e163988869109e18f25b3cb1b16ce332a58dcb6516352d2604185eb0a9a155c2158c188f6b1d7c3ac87b515cd2236653888d169217f458e4b73a08a14725b1c22104012d263ac85ed0bd61d6c44687090a9a1c2c197875d167e17e42ff8c2116922d1c15e82b70ef203cc34d8b6b16c633ea591cb230d4e2dca5bec75f0eba2e643538b2e96c733046758b6313ae42ba5b5c5e10bb613ac1dd83b50286174c28d8ccb19e6314c68a84dd09ee29d4594810f13192da65b28b67997a13e461e4b6589ea13ec6224b63998233ac27a8203236a13125afc2fd02612d7666d8a9b21892d2607b8b4780422aea5a1c4f715b52cfe58e888c9677008c55d4b1d8ed2322258dccf309ee314a58bc6f521da131258acc3709ee32120fec5eb0ebe1d6c66083d3101222043ef906f03f92c1627d8ada911b206c4464add8bf617b43ae87590bc2174c3658add05991f9e3f386f50ff2222256fc2e305992b7607980f70a392b6e1e98ad980022024440876295af22048c447758eea06e2569c08307720ed429781f2959f007c55d4ac18eb61d645778aed0dd21b9c8624abf8e6218f255dc08300111aa63ae87590d511ed65bb863316e11aa63da86a90d4e1a9456646a98eb21d743da80930d522bfa426c88110992ace86081b894db2e543748b96946f1f4444087df20de07fa515c4ed07a5285e04185e50bc247ea4fec75b01262c6c3738b1c93e71bb43758042911b22344958ca69397245c5bf899d8dd22df2495ccdb0bd61d7c3ad8d070c4a189c216821f03fe1f9441e882312531574208488d994e090c1d783a7068a17ac3af875b111a24a43128627085a211c10f89cb104620f43f2892b040124a62ed85d30ae6339c66f8335049e275c64089fd122f1d6c3ac8b4316921b9c5a3490191020fbc40483ce911b090c3af87590cb2114c2f5875b0c4a189c216821f1256418c66d40838bda17ac3af875b0eb2020c384899d122e336a43fc75900862c043758adc882f1d743ac80430d062c1a041c5eb0ebe1d6c0418626811718c448080a3146d020e041809f111a17ac3af875b0116105c43f408b93e617ac04587ff8882108a045c3af111a0e9c1a283b90106027c4948283122e329c66f806d01161ffa4f9c5eb0ebe1d6c2ed85d30ae6267620d86249253020c04f888d0bd61d7c3ad8875082e204a48bc083013e2234204887513e6329c2f685eb0ebe1d6c3ac89170ed21c2c384832f0a9a41cc22f845d191a17fc66249178772027c1d382830812176c2e983af068a15cc48b892915a62d0c129899c925310242ed85d30ae60eec04f91a708be267452c80a715ad245e20485db0ba615cc1dd809f234e24a4129845f122e053c57449fd8bca174c2fc85ff0911020e4fe8069010627cc66d49fd810627cc2f5875f0eb6306420bc4170c4927ce22985eb0ebe1d6c313888d194e10242f5875f0eb6087c312842d081e208c41e87e504020cbc14c892b866a341a43fc5e50ba621d42474083810621fc0348cda8fff339c19a85db0ba615cc3ad87ff0e62338c2fe8c81049e2b5c3738ada8fff1d6404687ff0c6a2d2248cc881059a1f44484c2e3037121fe0418c19103717ac84640838bd61d7c3ad86270bd61d7c3ad8083011f023c3124083843e223465385ed0bd61d7c3ad87590c4a10b448c80830e161c24197854d0f13439410040838ebe1d6c2f583b9111a18942168909043e329c1d38083048609fc0ff85ff0fca20f44118411081e15748e040838bb6174c1d7888d074e0d141dd81670ebe1d6c2f58625085a242410f8ca70006272c411881b107a21fc3f28789040224ac0bf80cd01a2020c19a8c028107004404149cb8812176c2e985730822103c4ce89cb13af18dc31a808c93971d7c3ff863115b205344eb499d8aba3442495c3af111a0e9c1a28ca7000e17b40ff8201059a0bf450b824f12530cd46884919911a10240364909843e223465385ed0bd61d7c3ad87590cb2090c0ff86250fca10b441e882308221534384855d1a0d223644687590bda17ac3ad870b0412132a47bc4070785235647b8919014e)))) (q (q (ReplayFast.packedGroup 6 0x33ea40dc259013e17fc1d383b90bee0a142fd875907c2322467d8d0304ae2bfc39887f51a0d05960b285fd03fa206a43ac70b0ae1206e12c81650bf2174c04f85e10bfa146c1dc83a710360a0c2e985e504b2027c2fc84910d0a17e43da8cfa903717ac2e987590bda1d6c40d85db13fa1c22342c6851981206e0b285fd10ea1de440d85d30bca096404f85f90922020c3ad87590bb615c487f83532392272a43ac165010617ac40d821d038e17842e985fd0a3617e42ed857110e922363ad875916822ddc5ba86e91a0d21d62e985e504b2027c24880830eba1d6487f899d06a6346c5918b7686f30de46864857814a029c46d481b8ba605942fe85e504b2027c2fc8491010617ac3af875b0bb615c487f8353103642542f085d30a361d6c3ac87d915de2bb457486e70ef1206e2e985db0ae2178428d875f0eba1d6412187d90ef247245bd8b7916fe1a943198d0c8fb31ed41748d108fa32b3c6594779999e1de468d463d9626325225ec235043507f66608bf71a0505960b285f5097a18f427686c515ba0cbc0fe8cc104b21a162318cfa83fb096438781fd194d18f612c81650bea12f4387809f074e0ee414285d30bca12443ae87590d960b8c1808685103606e43ec87d10ff2220442b87df10ea1d642f685eb0eb61c2c2e985e504b2027c24880830bb615c4215892b06a632ac31e8cb490eb09642fa85d30bca027c24887590eba1b2c18086850bda0cbc80d82b110ea2b0c44690cf193922362318ba690eb433c6574835875e0e9c3b4834490372c5463e46858ebe1d645738af915fe18c467d44bd84b2027c1d383b902ca17d414285d30bca124404185db0fea15c487f8353097a1a12409d1c91a2d0d4e40d835319891a162e985db0ae2473457444bd8ba6176c2b885e5013e12443af8759097a31f46468c851932118c2ad9032897b095c67d416582ca340a174c5db0ba615c45a741658bc2174c28d8259013e17ac3af875b07720e9c174827d02ca1c3c35482e3097a0de45678b13146e422a25ec6a905c6174c2f28259013e124404185ed0bd61d7c3ae875b0eb22b9c57c8aff15fa2bec3188c8d198a33bc0dc845d0fae337c41e842b106a153425e84d70d0a1a64684470f8e1e093412b8caa8e1f226c63c416585d2096404f85e10ba6146c2f588751026114c0b28abb05c62b4c3878acf162609340dc87d111021f7c44681a904b22c661269050911b17ac3af875b111a189a589cc7d09ea3212567cca309ea3272387c259198232243878ab295770ee41d38259013e09f4354870f994e0934644416584b2027c17485eb1026114c2f085d30a3617b43ad8759076a0e9c18481650e1215343b48c7d215e32120b2cb6904b2027c2f5881308a617b41dd85db075e2aec16690d902ca1c3c59689e1029a2c6255dc3a7075e0d12536c3d3122f40dc3ef488d8bd61d7c3ad83b9075e4284120481b88be118c65c47f58bda17ac3ad875910110ba62f5909105d11c3e1cd870f17c21fb617390d718891c3e63e82e718790ba62e98259013e020c2f585db07720e9c1748243050a1944387821b068615c487f881b05c61fb412c8cc119121fd466d481b8776096404f91a70ba6178428d881b01e604ac8e2813090372da412c8c891892336c1738cc10feb1174559470f8772096404f83a705d20a1432882430bc2174c28d820523721c3c17187f50a9a1fb42f6875d0eb632246758c6903721f5c41e8835097a135c34c85f319fd1fd63f6899d1a0d1fb65fb8cc08ef313d467b470f8bda0b3486c80f30e1e245c683470f87362da44ce439b99320b9c62b4379998a13d4677435388ba337a174c5d304b2027c3af87590bca180432c881b091509662f685eb0eb61d6444688091842096407b8b47073509662ed85d30ae20e6c2fe85ff0bc2174c28d85f90eb2179412c8c31182a30942488c2d183a2d2439884f5172d09661cd888d04d6008455d80830bd6223410e839b0bfa17fc2f085d30a3617e40d781f70bda1d743ad82bd056e1de4079869b16722dac3548cfb04b218cc3988b7d16ca333a12cc7590e9e010c04680930e1e0a441bc818b061a09643f6885f10021fd41ce82e906a6044c589439b963a0e6a4fec81b0add132e167869a87370e6c2658b3b1841245e4fe89f30eb6024c4fe86e91665132e1cd85fb0bee22343ac85e10ba6436407980f70a3e132c6188c25185a301c5678c1c8997436404184cb08f243fa265c3af0776176c0b280f701e61de486c85fb0bee1d6426589171a0e340c50bc7310e19245e2e985e10a3e34446869035189a33bc27c8a6c899703dc2f6875b0eba0adc34d85e10bb613ac3bc80050106132c10280cf07ae0f121cdc88d0bda17ac3ad8759073620261a1870a8737223461085db0ba60e6c40d85728737206c1cd88090d421b1456e85eb0ebe1d6c84a85e5101217d42e98489074e0eec1cd86a10a2205fc07b8a1716990e6e66085d30bb615c440489171a0e020c2f085d316e61d743ac86cb06022f6c1cd899c97b71d643ae86cb06020e6c2fa85eb0ebe1d6c67d909517271d7c3ac8ceb0ab62bdc5cb863317252d4641e8823174121763af875910b92d3e3ad875916ea2ddc3738b6e969b020c2f58219019e032c00b91d50785245e2e985db0ae220242fa80830bda17ac3ae875b0eb21784079851d0d96) (q (ReplayFast.packedGroup 6 0x2cce13c81cc9647114c1f44b1f830204c258ec67d01e62c6e17e82cc962b087c0d64b13a12e130257dc2cf03592be62078ad787de10b41e1488f95ae1d8a440c3fd003a016243bc67d10d303cc166485f8ab21312429c45d07a521268f185ca908b1ac4262872f0a9a1c4a421c58f0ae11b561b086d4811718dc04548418ea647622e4c7550b9120f68c6917a8fa301243e8479b81e61e6a330c7530cc1205e3ab9206900f0c8c8a246d98eaa1b62399c7510e651cd63a887348e371d4c38d40dd831a037209dc18b02751c763a9871c8e431d4c39047198ea61c623f7c8070fdd1fe642488168f9321243e447738ff21dca3e1c7f90f851eb63fc87ac8f4b1fe43d247878ff21e1a3e0c83d0f811eae41e87aa8f4720f43d1482b90be20aa3f5c85f0fd520ee43b883a8fe721dc3f94827911e209a3dfc8530f7d1e8642987a08f1721a43c5478591021e122e5c8450b9520fe42185ca900721042e54801907e172a1cec80307391d86400839c80031d8400047738ee600023b1c7630001036e0c680da82eb061c0ba47b78eb21eda36bc75b0dad2b9e3ae91628fe306543f8471f832a1c7a06cc18d01b12b763ab8b1e95a7009c82649c9831e2722567c9d721b503c60ca80f081d7065407540e9832a03a2077c19501dd03b60ca80ec82c706440b14161832205820c1c18f030505fe0c7817e8cd71d7c33541478326051a0a0c1930281050e0c981428dc71d74371474d8eb21d32370c75d0dc11b7e3ae86de8dbb1d7436e4181831e06023a5c7590e951d263ac87488e8f1d643a347458eb21d12396c75b0e5912f603184bc8f2b06543ca484786ce211a55dc06b21fd212e2fc9022900b0e742e5884b100928de1ce8807100922362fb848510eb008c1f647ed80c2037c04c47d98822130c3bcc42d216d124e209911d0989123627a855720b10d4e12b82531e910a1e24985d109190a0614083a3050d0c5e0b68a2e8093330430480488183019c1358021019d0126041804901820ba633b85f0841f019c18b40c18092020c3ae87590bc2174c3f64049809203041748a370bca21d42e984890bc21aa468d8ce706a6470433f80f7041e0b3417e852318ae13ec446435385d21aa455d80c1146e179443a85d309121f641a985d30bb615bc2f0851b19ce33dc3bc8b1a8fb317842e9851b0bca21d4244806704d643d4673877923821f6255dc2e910ea1aa46884a3799321aa630986a8933b19ec2f84835804a2d7a411c6f52232208a25ec60909790d4e1a9845b18310ba64ce82e8841f03dc33f80830bc2176c2e9857309aa148c01282fd03a2083c004476b88c642b21ddc76b00010ba630480830be228dc55d83bb00d617842e9851b0dca21d42f28acf043a09ac24882e908562d9c86c883485d31b94610846305d12b3e0358875010617942ed85d3057e15c487f8491158709ac01081d0877717842e9851b10ea020c1dd85e509122b0c5b3802505fa03cc0e8813104d6469a561c5db0ba61b942b68759169e116c67191c90e622e5a55dc0c1191128de43a8cfa818303040418a178cf20de24fec08d0ebe1d6c5a286e917050306060899d81060e6e33f83798c1217c20b3c067019d03063048cc10d5227f443a81af07720e9c0b38285018207f6033821a818306bc43a83a7077227f43548167050a090c2e985db0ae2178428d820706f210ac22980c1018607f468d877907362acc07990d483fb27f435485d30bb615c42f0851b03fa26721bcc5d30bb615c42f0851b10ea2e8c4ce904716cd059e2e985db0ae2178428d88750eb20eec2f283af043a019c03580630922469c5d181671732267450b837893fb1d7c3ad8627040a174c2ed86a90ae2341c0fe85e10ba6146c43a8b9319f5272e06980ac9257074c0da489b8ab6130a442c0830be121d604187590ebe183c32a85e50ca6174c139848b0c1e4232435d10903711e4641e8790901313ec1e947ed8cf240c436446a98eb61d6433e880887372acc3f6839a8d0b156c2624259803a0022041c86b0bfe09642fc80830bda17ac3ad87590d0a1c2c38486a9065e15346538cfb04a62d72342c86b0772020c1d38259013e17e414185ff0ba6179424885fd0eb221d467d86851a06341c3988aee90eb21ac2fc808304b2329c1298cfa90d7020c59f4835804a00223b3c7670001206e22184268ed3006c0044083810617ac8488c690be61e5c67f470f898e0f12354c0830bda17ac3ad87590ad61c2220bc85310d505964298884810705942fd8d0304b205942ff85f7082e1c3c3b484ed013e0e9c1dc82850bf6020c1da86a906121fd60138b34882f020c2f58259013e05942ff83a7077217dc142821d0ed213b42fd85ed0eba1d6c44d8c8904ae340c35482b10fea1a6c6838cff0e62105a3b4c25902ca17fc2fb881b0e1e020c2f685eb0eb61d642ed85d30ed20f846448cfb1256117c66d842b106a21d2495c5fb1a0617dc67d85ff1912096404f83a707720a143ac892a8ed3096404f85ff074e0ee42fb82850bf61d6457f8c8919f61da4681481b903605942fd85d30bc2147c1f180831669206e40d8259013e05942ff83a7077217dc142875f0eb2226c4eb8af90c622bfa44dc89b02c9206e12c809f02ca17fc1d383b90bee0a142fd87591036226c6448d0304ae24ae57787698e621da4683489b8bee) (ReplayFast.packedGroup 6 0x2212299c2570369128600e83ea80870484041837900850926304823500c608620a2c75f0eb61f8440f84130822275c0ff8093843e0922046d1d71005013683287e48087023409080830be218148bb875d0eb2176c2e983b9076a0ebc1d3804322521b2467d8cdb194e340c6838c89028a1cc404982e72172413c2b68ceb0aae2c02021c08d0242020c2f8860522ee1d743ac82e30086013436382ff09da336c6538d0719d632240a285570ee9010e8bb8cfb05c6048404185f10c0a14cc25080431a0e21b45818b508a67336c3ae875b0bb6174c6818cff1a0e1a6434d87970e62135c158856d19d621fc2ab89d718f9010e3418d031a0e1cc402141bd99fe341c39889f908a206f2250cd031a0e1cc402186830d59048604680830ebe1d6c1dc83af0bde189431384a1005244a40e682e308a2048412081e10cf219fc17e8ceb1796340c85b8c48824302343ad875f0bde18942208083094200a40e691290c4e45dc2f285d307720ed411781f507fa0fa41f5848f0d7a14cc0908460894332243a784a10d0e093c2e4c5f30b9231a23a7c67319fd1a1e33e874f0eb61d7c2f7862508821d642ed85d30ce619fc2b68b0110261d743ac8b0700861a1c5628d07057221fa3a7c67d1a0e128433c87311a0518f64bc8111149517260258ca68a6717842e9867f0a3d12868bb8cfa87ef245c0ff408d957a023466d4251856206b2046d177011a33ea124c42d0c59023655e9177153617942f091770ba62af424483f710ba101c02480830ebe1d6c1dc83af0942023430286250c4e114412085f10cf619d428d87b50fa2093c31e80db83c22b82046c049194e17948bb85d3157a12242508acf0bc20fdc42e8407005a0124128824904a6036c02980550a6617240469079184117261d783a70c660d144fe40db81062b840a2408d8eba1d643a785db075e02345c3891f1316063425280db06321e641ce835702d22802299c24f04a600b43ac83b9075e2ad46188c990c6641e40f08c03048231d41108ab689431d742f291770ba62af42448aeb0eb62bb4024808309410fde55e85e522ee174c244804901061d743ad8cc108b60fdc5768aeb0943329c5608d070c0a462c8e743f79982116c2f291770ba62af4244804901062b3c653814504a6308401081cd07ee02345868b7087ef0124653824904a22eb4567875d0eb21d3c2f083b5094218cc40b8b8710c2218c42c885b0a661fe48eb917107ee17240168b0f229a051c55b898b06aa0c6451b4b719a0e023439887e91a052ad63af83b9075e32d45e98253049e30c464c907903c2300c1208c7504422ad2586c75d0ebe2e0402480830eb617842e986050c4a189c8c585f108a219ec33a91510a362c345b886870d4a3452581c9d70ebe1d743ac8b030c622c1a8bec60523152b8e303881b80ca206a570c01b039921763af875910ba275c570863115c545ee5e581d5191145de041875f0eb2180c32a516f8c06194a8b2c607084d458e19086e0a29f000c07680eb055601728a2c5d70b9e151429f9176a27f16342b9513580d20022894c02903a1448e140828300520a7c0e7511987260602884c0550652051a87fc3fb078943c656c83cea05b0b2c164832f05c640b286dc0cf018e436615080f0a1af0acc0d350d581e60b2a860c45b081d32f665e880aa17f04cc02e50b99892311c1de50b789f22daa850c66f1a11425629f81468ffb475c3fe5091a19208025bdc21f16f52c5658a8200a11b0eec3df8152a0f705fc067507586c20a741de50738bee0fa25f5cbeb17d20ef2838c66f0d2e1c42837d0c903fd41ae21687b0a0cf0ff40f94b678cfa0b5c5b34d1189f6344282bc5450285414e16781aaa09b105c3ea503585b606aa819d1710db140c659f885f085a20bc1e190371971408e27c82e70235406e27a83d0a02f12ac1f447fb8ff61cd268dc32303e5345e27c8d1185ce2daa686c4d70985342616d82c899ef14ec67b4b2387fa2c8a67bc5c10a3d33ce01480231c9530de61b882499df13ec5b54ce781ee0b32671c2e30591337e121820299a719ec26984d109fe3252667c46f1851332e388870b07221eda662c0f705952be622e8af8997b1f841004cb987de0f4257ccaf9079d32ce12181b8995f053c0574cab89ca0f1240ac54d09da32322e5c3f7102a172a64ec1ed00ad32562b085670bd1324627283c6991b19ec26a4c85801a0eea640c3ef078131f62098c79a23a130a62bc60b2315307660e840e98a713742604c4f8ab2124a626d11d082531163c887e4988320cc2604c3d85ce06e261bd0d103fd30b61fe83c498530fe41f44c1d983a2082612c25303fd307684984c09833129c1e143cd88b60f3260ac00f218d30462298c0d82d6033a603c41710892fde2299058905709340dc446788ce20ac2e54be1878a0f0c29c85950bd12f6e29e86de974f0fbc26b83c495bf0cbc56f4ba38022431a5ccc67d22652e4e12681fe9707425c8308b7d8ab21f625bdc1d303512de617181d3039d2dce22e9057081d2dae09a800d02321ea41dd4b69801a1dca5b3c33905952d9630585f923152d7e16e913496bb12cc0774b4f8bf209940ee81cc889f113c1e34b4d801a431a5a4c4f509f23a625a3c72f0cb92d16276845307d92d062ac83e907d6114c2768492967f156459dc85f223a104259cc2910d9d))) (q (ReplayFast.packedGroup 6 0x214620b8850a0a708d41dc504f887e0fec2f44d1580d618542ff8029028a341e0e68219070a340e18e8cda99ff087466d821883070e3c09185c1030533ee1438029071e1714143848f030617fc254812307d533ae22f8c0388261e3405749c98c1e09b42fc8ceb1392183c13685f919d6300c1c7818099d717142e3865c82df18540b74cdb854a0d6c1de4cd38aba1bd23d2c4c30f4a20da660c4b5080d32d60e681c90bd60e1410e4c9580423252619cc33176e329e0ca81930036329a264c18f03261322653c1e100ad328e0ca818f192932661a18570992b09ac0624c89831e064c81b902707a606dc0898115128131d60ca818f0326261445980a3129931c633f84d098db0d9430e86d7078d31a6313862906ca31262cd872c8c8b12ac32282a30cd531162ff83e8986f17ac618c62b1843189c60ec4b10cd5300e13685f9043a000c0e84bf38b8205f25f0c11b07a61eb44084bd38a722f2e2de85e8975b1c141664ba18ad610a25c3c67d05952e061c485bb02fd2dc616d82c696b71dbc0db4b5786ce46425a8c0690c2210a2589c53d0dc12c3e29c84c70a3d2c361b0835b198a147a583c0f50a2219dc2684b0386561b8a562c5bf15892c060668acf8b82048c1c7817e958b0e443618748958311048b24abd8a960cb40a34ab7855e03c255ac54b0a7e1b2a54dc53b0a9204b2525c67305b20b1a514c54b0285185e30b85f1025f190c335412b825600140974a278cea43f2500c451078527f60318219070e086a4fcc58f0b2a134a4f9c09b012e0a9c0774043808641d24f8c04317c1275e0218cd2934f010c64a477780861dda2c4c0430b111b5602186d49267010c8ba48078086201a2f4c0430bd10ef602183bc923f19ac151890384520862442c043043207340e88229063a0ef243fc54d08a610aa431c55b0de9174e2e98a8490c3052c4f8485d88f210aa42cc5b307064672425c5b30706201240bc9af021e24ea3fcc9a7022224ca3f4c67b22911e5e33a91488ebf2684514814d144d1d76263856e8eb7028c05087b48eb3037c02c46bd89f2313a354c33504051a1e2ae90b28ca713ec17380d68bcb287454b811112ad17861f783ce8ba72d5c0a48a128b93157419a90c489930bf409343b980c602621dac029039d0ebe0b58243019d0e9e3988b16837b3114057416f80d6086a0a2c06b043904861f7808f88ba43ea041c02907d5012e11681a88093006c0f0805c80872af466d8049028a020c242808f194e212c644804b07720ed40f68c690c06114c02182430ebe1d6c8df8627085a41b442c881d204e06d48bd801d16b5023e041860300920514229804304861d7c3ad91bf074e189a041c16f194e01240b786530fd201240a28453011e0fbc1e1842d081e2074426804304861ed40908083037a17c430284510d0e08845f94121811e0fbc0b783c30086012404181bd0be2186c329812107d605142f28abd0ba6123c05f875d0eb206a400481bb0d9217820dec08f07de05bc1e1842d00860124041812107d613b40a285e5157a174c24780bf08a6090c3af875b0bde189c10f87b5078a002426b84c9183a328a0b7c0490086048404186a90c1217c48d5842d03ee172467d8cff037a19b46814145811e0fbc02180830ff204841f44049828a05bc3fc8abd1536012214cc1e10351012602182430ebe1d6c02482990c4e18941d3c21f085a1ed214cc08f07de0a6430d83c2853318142f78049028a05bc3fc80430486020c3af875d0eb61d64316842d0f6a103c40e884d08a22fcc1108c6910ba06a2024c049194d05be55e85e50ba61224245860324090516024804304861d7c3ad83b9074e09fc30187f9237e189c229842d043e1ed4653408f957a1d743ad8cdb011e1e5c675816f194e0a642f786030c0a1a6467d8d0709ae155c0a2909e85332af466d816f194e023c3cb8ceb0086090c041875f0eb6480c312918b043e10b468381ff0aae43920b7c08f0106024e304874e811f010c3af875b19fe05bc04786091205023e67f816f157a336c3af875b07720ebc65380930ca60a6430187f9237e023c3138453085a0904430840e85332af466d8ca702de000c021824301060ee41d3828300c202fc5f983e907fa2f2c00587730ece20943f082030d7a0cbc14c8d068127329c55e8cdb1982205c049885b90160f3a0b7cabd19b605bc0248817194e024c40583cf198105be0b781f70b91216655e840f19b505be42c8453194e194c0b7885b10c3010c12180830ebe1d743ad8759103a209442690d103fe087c31381a90bde180c302885d837633ec68386c9157e340a42dcabd19b61d7c3ad840f085a18943028ba11a0d216602191b1194e020c1dc83a70ff20fb41f4828307fa17942e983b9074e002442c845101e2031c08f817e90b313b402182430ebe1d6c31683c7043e135c26481ff19d62c4c3f240938086090c3af875b0fc2207c0ff8093081d205e55e84530ff22a6a409c45315651fe6041875f0eb245ba3f3c1d320a51f4630185f08f6b30dc207408f8ebe1d6c04786268ca7010c041875f0eb20ee41d3827f04fa180c24286528bc317842e980f701e6147a3a7c6730be11af602182430ebe1d6c0ff8203043e27cc896862c8d5b05b4057468798da31c455f8c748bb71f9c101412187720e9c01180290509010e02186070242) (q (ReplayFast.packedGroup 6 0x6540c783a50cfa1c4c3a685f10c9a193c31f85f7019632fc60f89b307de28041e28bef09ae2c2e0088a3fa1121e7400049b39366108c3148cd7047a11745f7801121e126ce2168441011e335a35fc18f03221afc51f814d029e269434489b2947f063c0c88a110d1228fc0a489de9423063c0c88a108d7f1afc5aa868916151afe0c7819113de1a2451d814b13b91a8693e87390cea18142ea85e70be217ec35f86c10d42335c944844100d2124421146a1876e0eb41d283b3031e064c09590b9197e49f439c8cf90cea116c95a86a119d14ad627b8c4ea567019421452b18bfa17c2957c24301952ba633f85f0923b06540c78a6b123a028457452ad8bea1dfa87bc67721ed43f630190fca4cb11fc93251018c064402955c3b7074a09f42fc8282825f179c1db812e94bb1cc435846b58c0e0194223842882e7181c944417188be094c3da40d981b2129414d815f1009036614d817302e20e743cc80d886e3063c0c8837106ee292435a870c8d87178c1d986e08d6b178c1d986b50dc11a8607b82cd0d861a82375c18f0322053c0a686eb136927be0c7819114ba052c4f74861831e06444304945831e06440c989350296251206cc15b01b12846508814915052a160a4858b1509253e0c781910326253c0a4893c94bf063c0c886ed0dd2174a373c18f03221b9c430c86114bd4aa62ea85e700ce01ac24752a78c1617e487452a58886206c214921b12660f0a629c31b06111d9627a8c52879b116c1e283c707de10b43b283cca547488c2f4487f90fe130a950c3950c9e0a142fe874ca53f164c8c8529d8b262d5a94dc3370596001c10d52998f7a054a94bc325252b15140a3529384d6073232bc60f0cad18ee129863aa52317040bf51a78c2a469a947c3270d2a1b8a946c2a701e14a2e27384e90bd14a262208428a50f183c139821ca50b46dc83a90729807117c12b8c02a5070fac25483eca50305b408b527f86d20a74120527d8cea49ee3028712837b06f410151618d0a156c8b052798852129c21552778c0a19bc39187108c831904255866aa4eb08f487784510c5231b431544a187fa1282939c45f17cd49c62e38748a4df163c1e284af23d949b6137825f077949ae34c83270d3d49a6165831b0599499e22184249a070e140d68d0303551a1e22d868720492f4e253867b13f219ec6468bd309a54996306842aa4c70cfc17d8ce6a1db130c87686f2a4c317ac8d386510289497e56085b70851497627c83a6a4b70afc2f851bb8e7246ea92cc5f904da195a597c195031e0edc1d280cb018e008413f4a7b831e064c5978a7b021e264a598c18f03262cc453f810f1331495e2768128a4ab049c09580270a35494e00f80c6a4a313d427b8c508ee306540c78770a49f06540c98056a49b06540c7802308f2031a925c3ef00b149260ca81910129491e0ca819121c5414e0ca845120a549160ca8191012d1f2e0c7819301ea1f2a174c5f505d1490e1d983b703ea006c0f6471d86ae1c72920c673059148fe0508c08a47b06540c981d30066017c5d7523b8e061d2a91cc67d06721c2a91bc31f039d4676191831b039d1d762f581e9077a08ac8ce821a819b16342da875c8197032c00180cca46b015c02e84b70fe148ce46d810f116548c663f82e7187d48be22e8adaa45b0c6c0d5452580ba015c29d84b70bd1148629285cf0a4148ae29d851a907f127c2c0883ea32b0c748ca5229803204c20c1c0f70cfe060c1669125a24a0e240c0850b2451060e33f80f7071e060c0c092298b761352913c443078548962f785eb03a2073c16482cd070e0a7c19182d90779488e2a0853907d5488615d81aca43f17342ec848ea43b08ec11b83bca43311c424192190bd20fec1f546d786ca1b5a90dc06908f2109a90cc3d523d60f0c2ca83c4a02f471c80b866aa42f0a8c32291c718892cce01085f91665452e2fe914aa42b183423f8426a42714f436e5211804a0c0c0e8520f89ee1302906c2a70351482e2fc801b03c20a6406d8b4f035609dc9018042a41312dc07752078b6e1242902c447047a0262901c01b24060c940d5520380ae1c7c0245201872e171c0c051ff84d20ef28fbc22d23ed47ee1178628a3ef086410d89fd23a947d62dc87050e9147ce2a38543078947c630a838d070a05128f7c5c307221d228f6c5b50bd2468629d91a0a3d716242de83c50a7217a28f4c3c708520f0c2a085b70b1a12a42f451e78c2a469c55d83e907da41d62da9074a3cb12cc07851e1845e18aa8efc5c122314756116804b239a47540d64c7d8aae31f28ecc21b043206a40d691d306b247628eac35923a947763078218a3b30e1c8eac29f0779474e0d683230351473e0f481aaa39b08b4025832303594726002801f191a134c29c8522988b00a462251c7896a19aa8e2c365186d47060f091b8a37f00842fc827903a146e60d48361035546c628c812ca35700a41f64c318c1208ac1d581ad06ca30c28d3c06b084d46761ac81aca31b155c2625189894e123a8bdc363035945de36486d10a7a1b8a8bac5c30e9545c61948126a2df006c0f281c8a25317fc8945165826a0102249c5570925341e033826b0042183c2fc8d07041d45362b58c8ca1f708741ad8218a1cb097415682a9039a000c10c50b384da086284fc4b9055e092407650758a761dda836c45f0825) (ReplayFast.packedGroup 6 0x20cc26148858c1222124e3c24f2059212e3a8884a9387008c8e446178546185a42cc18710b126ce03292a49363078490149ad994e482a4d4c38723a926961fc904e930347a42134575894e15d2106c62f0419253e18e922c928b110492f493d8c16289a486c2691969237668a912891a718244d948c180424a4a0f8c67f0cc507be0f883b103dd21ee307925890f3182c8dd487381ea40ba430c06524cd21260329204907f19dc93147eb9a0e46fa3e5c5b5161d1dee3088ba08ec3019c65144c981e613223afc06719291d5633a90f88e3b19cc5b8471b803a1dea330c58b0cc115f630a857c860f0094183437581e60dd2147c38b051d1c362a1928e8df3019c94346ed804e1f2a375c06924991b9e2ff91aa8d9f0e5c93840838bfe020a361c54716051afe25c8ab68d4303dc638432d865a28a2349c38b23e9051630a81448d231524884464d8cfe339a322c67f198918c62a684ed09a9174e33982db16e20cbc58a45ab845e06b22d3c1cf03a2077c0ee91fe8b0f0ca40a1457f895a03b22bec06b085115de22087b08aeb12a41e1455588c6095c5594551866e49b2252c0f30591127e2bb85cd0ae910ce2fc802504ca07421bbc4fb07a10c1e2fe830703a10dd633c830105910dc6339869c869f1644396434b853a09f21a4c35f0df21cb2198ce731d12116c73e429b836204ec17587810f5d0a562f5843b078612a4213428f8e0a16e43a542258bc60ecc2f383b703e646ac203420d835e063c0c883b7074a027c12b82851345053633a914281b30cc40ae8371031e083452c81910c9a49dc219870d0706053435f819313020c6429b8195121a1d54340818501b22ac414a855481b30dc41068185031e29640ca890d0662064c4c0814d0d7e1d5418c81910c9a49dc219870d070614dc06c8b530b661a0430f86210ba62cf42c58721093e0232106c331029a0dc435f87550c9a49dc3408195031e06140c885e7076e253c0a4834d06322374219870d06ee083437582250ba6297c542871d1116225c3358899146e18bc1478735146a16bc3228a6a844b0dc40c2814d0d7e0cc41a6894f063206540c7814911ba0644326927708661c341bb820d0dd61d5430e861f14ca1d7c04e8077052a30043b083350fd60892106c755053612941064331829a0dc435f87550c9a49dc3408195031e06140c8819313d6232449e89b10a6e0c64219870d0b660cc41a5834f0692271c50989df0c461a5c4fb8a05206620fa198c331031e06441b889b10c9a49dc219870d0b6627ac1ba814d0d7e064c49e83190a6e065446487550d0206142be8295053615444e386eb0ba6188438d89f723ae127c2c388028afb1d540c285548663063c0c8864d24ee0dc4219870d13d626c41ba814d0d7e064c49e83190a6e1d5434081850662297c2a88555a0661b3a2a8c191032a23244f582950536271c30f86ea886717541d2855086e3193493b85d5031e06441d2837108661bb438685518e961d2421bc66d21f910ce32692771a090dc60a6864d0d0206540c8894513de14dc18c8371118210cc21b89e70db221cc43c91d723c62b744f6861d10c215f438c4437831e06444d485a7032a23044a283190a6e1d540c2849f0af61df443d86d88867063c0c883711352169c0ca88c1128a05344f785370eaa06142ae8551086e279c24f8803104e10ca21bc551031e06441b889a90b4e06544608945029a27bc29b87550c9a1a040c2843710e621ec8eb877d094a27b430e862110c2270c3904437928a05344f783190a6e193434086d886e325140a689ef063214dc3aa8195031e06140a5857f11a60dc443085ab0aba155421b8a530c3a296c252884915b910de24f80771006209c21b45ab831e0654469864d24ee1a040c886d910f2478c56e8a5b0c3a187c04e8a530ebe01e460045a58c3e31b40d64371928a05344f783190a6e19343408840829b19340c78371029a25142d2814b0b56063c34a80fb147516ae07e8a548b4b05344a292770d02063c0c886a10e1a1694348869313d203fc4ee45a5831e06444d483830b4e178c1d988610dce15f43188718829b49dc34085e30766063c0c8814d029e1a8438686ed0b4a0ddc2d589b5069e1c6c318c88b11321ccc35186e08b57063c0c98191125a1a4434989ad01fe26921b8c5e307661b8431886c30dd61d5c4a7864d24ee06540c781911502052446e829b0d421c341b88a7714bd0dc60c7819124ee0524350870d06e20d34351894f0d0206145aa85d3150a1c844458897113228dc399830d0b56292435d8a7896ab063c53bc69101fa29da540c64d0c6249dc682818f032249dc350870d129e297c3488693140a03fc4ef46c38d861932375c18f0322283c0a48a808d872d543614631831e064432692770d421c34361866d0dd62d5487e85f116a6181c304863096ab179c1db8a118cda43f433546319a0a33e466b8ca50c6618c42e446eb832626040c78a590d6e1ae45a5812b0222311a350c5d5074a1d2c3a486b30c061dfa326c5e307660eb42ee864d0e5a33f435085d30d061b8c35fca1116a9174e0c781910ba51a861d685dd0c9a1cb435086eb1a091a8667e83ad0bba193439685e30766218434186e313dd193667e83b30bc61a8436f85f30d7e0b3c3268c66a5130edc1d2821b042e019c14249b3845e085a326c6050baa))))) (q (q (q (ReplayFast.packedGroup 6 0x8c96a502d8bf240b252ac67714a9251630991ba8fd7181c4a247618fd600843b044c9804a13229cbc02322694e563b1902710554e4e01091c2a723006c0ed538f84da17e40e6538d8c22452a9c5c26107794e262e7856ea70f1c8c3844cff8f42041a17ac5fd004209ac3b082f519fd4e1623b91b6a707114c21151f780c647da976c06325d94e06304820e99ff2304135936f19fd0d26035822f043618a43138445069121d623c8874a593008c964515b8e46456a9bfc0f31d354df60798ec29797001c5e546bf8d7e03229bdc0f31d993ad60798eb4a6f31c8c31353778f464dc29bac45b176142a626090a907a14cd63379334a6e70b9c4155371859e42223d9c1ab035a074c10f87b303694dbe182827503a14db630486071ef14dae2ab845b19894da61f7902ea6cf036c6d1536590664aea8f1c61523c54d8e27a83a6a6c3181c7c44b47968e1bd2958c66d25614d7e2ad8fb2a6bb13d434245338fae14ca9adc7230c494d6639886eea69b13e49a647dd8fba068a9abc55908254d5616d81aca6a705b48b04bcb8d6a111c11e8bcb21dd4d4615580eea69f16fc3a2534d85ce4cc29a5c0f31da54d262f6872324ee1c2c61b83a30f6d4d1e39885daa68b0b6c877534384861aa2999c69b239e4cca9a0c54d21394cfe1cb874ca67b0aac0f6533b84a61aa299cc21f0c514cde3b7908aa2bf457c84e52f18e464bc493b53358e461a7a999c5430dc14cc62ab8a5d25961312997c13502314cb62a69276a65715bc06c5329845e06a2859c603045e42ca993c5dd0ae14c960b68156a3b317cc8004c798c12476252cc55918f22962991c007047a468c0298098a643094c10151d9800e08bc8ec531f8aae49ca98ed09311353d8e2ac8f62a63731a40d64ee181e63b8298cc74d0e114c5e0798ed8a62b0cd486753138b7e1d2a4cec60b133947fe00291fea62305b4986d30d07754c3e171812aa59b05b496683baa2eb45d4363530d8f52046a970c54d25c14c2e20b8a5ca61303cc74b53078b3227ca06dcca701b50c3e39b8175061e228a980c24f218e1f5c3f2930093d31bac23c89e924354bce0798ed5127a3b62976d2ed25e54c1617185d2a607093c980c1ff16f606d297fc22d03594bf6309821ca1e719f487952fb8c22429297cc67d2291036e8e080db03c20a640e781ab053a0e348ce83bca5ef0b9c0db52f5a33a010a979c60f23ed4bc638492ef87161d32976c22d24914a4616f81ac823f047c94852eb8d3e1a64589c3271625169e00282c1244208ac2d34a538c1a294a495c92b03514ba622f92daa5cf432481047978bf61e5a95ac0f725694b9607b8edea5c703dc76852e1885a15f208fc005090a09cc446811f02cd4b7e12b80ae82c30d740b052dd84860b8c89452db84a6206296cc50d07d94b5e3b785328907120c23885e8a5ab144c24183eca5a7170406352d18ab220dc412885f09da0fb42298412956f097455b52cf81a2056404b4ab784d22ada902d0c72409480e129906e960322342428279237e2ccc967920316014b3e446848504f246fc5998b0100a60fa2966c7bf02ad4b2e84b886ca59311e437591e6a58f0014003888d04f246fc2428acf019d4a460028007090a1be44468273019e0e2494851e3800a001c23f91e2a58b2e040b351758d9a0e448ba45038a060faa952c0f725494b0e26e84c2a58311745f352bf86421b8a95ec38902fd416622e9058a1a710b43f6482984e6434a232c80110521192869c005000e08740b3832f21a54aee27b885ea573117440c52b795b240ba95ac0f31db94a960798e9ca4bf05b492f529381e63ae2947c5c502fd28ae2298a2aa50f0b4451f5285a05e42a4907527982c20d741b3821aa4e3015c38f805ca4db1374907522d87de48b2055d0bd01551d662a085450eb1445e88b83cea4cf07cc0d3526388c6095c40c525f89f6046a92cc24321ea3cda926c46304a605b40de522d81a2016a905c7e5040148163f28b92a3c7478c2155203855647528ffc0df00ad47d60f08b32a16342c426042f585ea07428f4c1d300ad478e37c82731702033a8eac1cd03a20c740fa51c9880a0f028cfc0df000a467a8ddc343043546ae2ac89dca33f1d642c3c58700b546062a48056a2e30bfc561510985fe1b3287cc4f707a541fe127906ea09f0e4c0bf50338ab21dcc41b84bea05f13dc1e8502d84da07422a4c13f0286152402d459d812a02642ce91909a2b0ef48c085e30a39341e2db913e9a0b13b437348438856109c2da884296bb02545ae809a99fb0c9c3714ce786b21932662c4f7215932d621385b70ae1328e17f81ca9097061c4254c95871a1932638c2e106860c6c3264c6d871a010a5e5d19f01352e862ef852296e30e141de4b5796ae02625aac385070e44a25a9c6fd06be1cb259ec42b24f22f2a58ac02505e645c40e74b0f870e074255bc3bd05ea2ada56ec01b156f07940e74ab18b7605f2542c72d0c592a0618f814294ef0e543a54a65891616dc2de81f094bf08fc11c83bc94ab03dc52a4a5b8ab2130a52cc5590821295617f82c894a711dc2159285084d28ee17e84a4946b03dc1644a29866a4082513c32f0c89284e1a184bc940b16342ca842893ef0d0c32249ef8ad61dec5e9842a93db15340f849eb8ab241fa4f4d0750855279e2e7857093bf056410f809a93bb) (q (ReplayFast.packedGroup 6 0x409c83082b12116036463f854d20d9022e1d285d50c5e1d3491885e7013e123c1db827f0382087c2f183b3032a063c0c881930612022c4b388f913a228bc5778ac9021e30fc6258c51085a01dc353873117ae2bac62a891d21421b7a918c3b3075a0edc1d2949295a3063c0c983db07be03cc0944a8f8baa179c317809f091e0edc1d2827f07660eb464f8bbd2272117c12b8a8e838317541d98195031e06441d685e7076e0e940c98241291e2474500809700060184a3d946f0c0a17c495581c1062e07aca4a83db0bf617dc1eb81290cd61d34a118723291a33e4a49808b151e2f22045c3b3074a0c240ca818f08be022c670923115a152562f185e7080d5236a468c08a927094c12b9138951f06540c9896711f200cc54743178bc6179c8a38406838306540c8809700c251ec302891d28de17c49558003140217541d9818f0bce0edc0c983fd00ae122c0f685f9038250ac6528cd7183e33e4623825329220c5a48ec1950322001c04b48ff832a063c47f891ca923116c22f8c12809b01340ff5473a8e6104aa3dc5d50bba15cca3d548f876e0eb42288240a65717542ee8209265552362f98c26a917118c1e9548987660edc0f6924ea4a706540c79252a90f17542ee85f125f619fc2b8548598a6520e2fd90e8a90311fc13f547f849a06d2a3ec1f3206951ee06c83ad074a0d12a3cd0c9124d51de6418ca125ce33b2a3ac5d5032a063c2f38021018a031c13c8488a8e70804a38c54d065e0362625cc4b187205c4602546f8baa0eb42ee83a50cfa19fca36c56d068a0362a35c0c50196008c2444b7396e6330c609817119352dce1d9818f075a0edc1d2819328ce32a489c8c0f1872117c12b8b7312ce04445175467a8ce308c6059469849e116c3da546788ba05c43da824d191546c601391b0a8cb19e41645463854a07caa30d1f30d8633f40d55135802e44d2a2fc38b068951763398d08a8b71654275545983be0b4c0d554578bb2101aa2ac5bd0a3d514e8f986e0a8a317b40e082c8a1cf17f4873520da88207441c983bc86e30b6c1b841e783ce483402f544fa876050aa26c1ab19b606b2673c2ff19ce2952a25c5b903e1328e2fe8ca2a89307c49f685390b7a148aa23c5fd05fe5102a22d3c10396073417f80290a45510e0e8801b03e951060e7829f03a150fe3028cca8f6f1d343db85bf03e150f61928a34a87714fc2a284d0a87319e480c93e327fb14f467e4e65804a4ff272fc2ab01e1397672f8e6508b63972a1bc5390b2e17a2a1ac0650ae550ce1c6838707420e7c1708673059950c61c7812d02f950be1b2872ca7ab4f540bf8181003e04b286fc74b21be1d22a16c6f70e9150ae00c8126a8530ce45c3535fa8524d7c7d454298ab215747de542785421962a12c0650011508e2f58624a8430a9c120541f870a0c229e5c38d070a4f2aa0ec4b30c51506e25983c2a8330a8410c541789660f02a0ac063045a0852113c2272827079c0d453b78ce60b6c9db5299a53220c2a08c59909d5503e22483c2a81b13e4260540b8bfe036aa04d20f174e40baa03c4e327655016008876296e30c6c5b85403849e06d23d2c4dd0f4a4222636c31b128a31b487a54018e46181493b870b0b7216342b753ff84ee484208fc067023e00229feca3b05fa17b40e753fb81ee19fc5b58c8505c61e8416482cf02114fe673d855d1d0d4fde3098712a71709c49c550e58c1e17e48728654a2cf459c2ae855b1e4933ee1438cfb0b8a446489453f585ee0bf40bf53f3969213dc79052a3a54612429f8c025024d4fbe26a850b0a120c227bbc2f703913dae15681a89ec73ddc2ae8f609ebb3d8c7b5855d1eb93d8e2ad8f62a7db19fc9f5c0f709a52cf65028b3c8f7342743dc9088a3c318248f053e98b1e10542b953e780d6185410c4b0781ee2c1a9ecc6790a3217ec18086d0960f2c1c288830106ea4f4e914929702554f0e9e9849e962b0bb40798025162a4f649e153e5986e17c29f1c67905fe17f4368483581e620d2629c64d18a619129f0c81d27bf213455f5131a262046a4f3c58d13ce13aa9eec45315814f6e8bf8570a7b30bbc1928126a7af148428f853b07d14f56079817ea7a715c42c791a6a7a319145c3849ea79f1934166867d093d45561159154a77707749dd528f818a4a3c06453cd89ae296251ac67f14694f2e304821ca79300840e453c7897219aa9e2c679059905a62cf8168a78717b425248a38cf219f43a347f78fee228a9e0c02505fa07223f7c7ef11454efe33c910aa77b0cf41a18748a777089c0d453b9800a19cc16d82c9276f340c16553b58ce200149d084d0a76719c426946dd8a8e1b729d8c66f0d3e1a642a383270dc14ebe04b84ad016e27ca084c135001a04229d6c0270a0a051c09353ab8c5218949d4c369274f165c39653a58ce213942684b3d8a722cf29d1c58d0a7216d42f453a1a7420f12377c5570ddd41d618d83210d3510fe83a843f0b1210aa9d0c3c720ea134a9cfc5b70bd14e7612682531ecd4e6e2ad92cc9397095c4e55399a20e272a9b7c5fb1e792ade2fe8ab6a433008c90c475d83ce1d722d3c5ed0b4d2c062fb8b00938719ec4e14617896a185a42cc75110b1036e00d80da93d301a44f45165801a45924f7c61113dd26c61d889b0a4df49bc1e342f580ce0bd296ac5fd26dd45c62fe9170a377) (ReplayFast.packedGroup 6 0x64c33f8799025e31fc60b806117ca00440ad8ba30ece1f5c3c58085085a0fdc02b88f687ef074c0d28ce3036d04be09781c106a617d403d808b07ee0b8c46b8c8687ef04bc0e083530bea19fc03d80070006022c10f85e30baa06540c785e70326049c16482cd0a460fdc16781a5065e1a8426a806100ae135c2a68407078647a447fc42d0f11235e1d980070006063c1d28193061204a446b8cbe91f3178c1d981950322179c1db819303e6101c5df88c3126e00cc4dc48d789da178c0ca85e703261ed40d580570562101c38780d88f6b0ecc0ca83b70326074c0f9924b01ad1e6604f83f7838201ec11e806c86a701ec045821f06a50f661268ca886a7000c1ec8007031e064c1a981290f3213b463f8c77191631ec429923107ed0d4e0ca818f0baa179c24483b7074a09fc065800307b2235c3da835311f209341298c8a91f3000c0ca818f032607fc4b388f9145e1f7c81b83cf07a60fbc01a811100b22eda1a9c3b7074a09fc0c8819319860d4c4e8896701f2480a46bc813196e5244661481388ba118c66e47b5876e0e9413f85d50bce12240c781910326327c6548c9b1872117491889d112ce28bc07c811115b51e660c78193024e04a417184ed0ca232a42aa8c9a8ca32e4c325d02910550f660ca818f0baa179c24483b7074a09fc06583d918151786383947a87b3308c47f8c0e825f19fc8a1947a811f308c60789c7181501ee04585e30baa06540c78193011e01ec097801f086a494c325865101e6049c094830115d2146a188c5d50bba0e9418880d8869b00445f1412f8bc20f6403d8005069a023c2ea83b30bba0e94a3d856f0c1619ec2f885f506123294097832f279d04bea3d854d043e06540c78789040210b43f290610826114c065812f28461bf49e743d980f6005c045808f0382178c2ea83b30bce17741db947b0cfa182c2f885f503e6101c4e1903507b1178603d808f032a063c06280c70ca2192c852947a86e7090c409434d80f6023c0458195031e32dc63f834d06e6090c06580c508a6005c5e18c3f16d2204487c880919a233841cec60305d10dce03d8c7f193e41443ef87e5204e06d40e9819503262d345e1801700ad0d3664f821f032a063c21a92530486114c870834b831e064c81b902707a606e4276930e8623314c2b7407b80f6335a123c113022a250a03dcca5011617542f3848b074a0d2c0e08c1f043e06540c78191048e117463d8b93049a1f94830831111a222f403d814b082101ee10f842d248a2f8c03d9204862309340c78191032620f405189a301f24812123c21f11ae2bac2f090630f6a103c3ad834d06e60934123881d103e31ec81b831100e21d9a188c18f032620f41e78bab032a063c0c2819307de00d42518bbb01ba017c3cc81a5073a0c4451e45e195d6064c0c7883d043e10b4922807717ba2f8c5c9824d0fbe40dc81385e095d7063c0c889d1014226aa46bc21f032a063c0c888f911ae23141268c7b15d610b49228bdd00f60f0c1f790f095d705248314ac980320162047c08b0382087c2ea83b3032a06441d685e7076e0e940c9848904fe2cbc11e8ac9193e32a489c8c9b181e2f7ca48825713a223e40698077177a2bac925808e9593070411e85d50bce022c2448b2f076e0e9413f821f032a06445648b731a12330c6458c2317ea117412690a09a132dcc1db83a504fe06540c894911a12302c5ea824f2143274403b88f89a130edc1d2827f032a06440c9923103fe27444b388f90fbe01dc81b902717ba2f8c2f0c1b50bc248f2564c5d50bce12245648cdc96e7519c609817119852bae1db83a504fe17542f38489076606541d68193193e32a489c8c9b181e52445b98257011e00644b388f9006a2ef2564c191032632dc63f8c1708c6095c90289d101f2259a045d47b011619f48a185f719f123ce56488f3014628b248ec1f30355089631183c2811717541d685dd074a428433f808b0be218141a28c4a8117428433f821f011608945758007123a06540c783b7074a18bc13f80cb075a018468483b30bd617ec1f08641290a0c240f884d1065e0d1437e8a350a9a135c31282cf085a47a43c48cd6a3d31ee45ef50a1923a06540c783b7074a18bc13f80cb075a178c2ea85dd0ade03641a2867d0c0a17c42fd83d725e20f6283fc3b3075a0edc1d290b89a1317540c783ad0bba0e940c986ed0252049c2b783e101b20afc628d1430689247610f808b044a2472575c21f011608941db83a50c5e09fc0ca818f018a24766078c0b11ff093c0ff87df204e1f940ca8193169a500c8f48bb2844b00740118bb3181e302c006907e81170edc1d2862f04fe070410f85e30baa179c2ee809f091e022c2fd867918a2089448e80d911fe0cbc57582e30be21c0c3648c5507d20f140028d0909d531561d983b720ce40d4a3042258cf217ec0e0850d07ca0fb40f8801d0be20894380903528c21b1a628c08b0baa177436f850d0ae607c236fc3a50baa0eb42ee946c8117179c31783b70dbe19ac0454c4b8ae6036236fc5d50bce18bc04f848f076e0e9413f821f031e064c01386ed01e6049c17186df0ada0cbc48e88ff15d748c454781b90fa61f840fd8c9f0ab23282547cc7f0ab2320a48ec5d50bba15ba2b6c5d50bba03645c3856c8dbf0b8c91881c1043e06540c981a500ae2a3c0ff87df0fca))) (q (ReplayFast.packedGroup 6 0x307c0ca85e7117e326c5f1824d01a6235420388f491ab06541db83a504fa064c45483b3007207cc47048bf8666064c2f185d5031e03cc20682e324aa307c45f83d308c6440c67c48bf81e60b8c0c985e30baa063c92a8679059a0cbc1999247117e202c3f090cf17bd22fe408800b0ee51036264833301e6063c0c9840d060219e48d8942b059a0cbc45f8c0b181e440c611824f207522fe2f185e7080e0edc1d2827d078622fc20a85f511aa48c41ec8c8a91ab06540c788f2917f43a420c83c2900306540c78905158e0284520440d866606540c890e3076e0e94264827d0a9a200460d840d17a92006199860701e6178c2ea818f0326200445f81290012146ca43841b15a20f0a400c1930bc617540c780f324aa0ccc264854d08a61084004852f004e049440088d5156609348568ca091ab065447e8c9a9003320c8568c7a80f306540c7819100f223544008aaf00ea273a400c0a1014a298a199c5d50bba0ccc2b7440d802246f2199ccd70dda01ec07984c90a9a0ecc0ca818f075a179c1db83a503260ccc64d91391002299413e8c0f08ba2b2420688f1103a13b481b9027025604a41e782e3003206dc5de8037007222ba564c195032210b403c809d17bd20061d283b3075a13241db91390dda326c079818f0326007c094812709da131c171837300c22f7c0088431a03a223a199c3330dda32fa199c333031e064c0798431003e049c1718129098e13b42a6819510022fdc0654801848606e43eb880f203d0dce00f8195031e10d41b980c6866710c403d84c906662f740309248866713243768c7b175603cc218809f021a061419944318dda063c03d80f3099215342f383b7074a064c532827d0862200463d905909da04a4001801924922eec5ee800b25812006376854d032a06441268801159210442168079013a2f8a564c81d104a409c868882b219e26e6171832f0c9920062a6845d08260d2c40e443180f61bb460984c918162ea4079854d021a06540c781850322064c1998bd5013a10b4924841100062094094812716d213b4171842f81ae2eca199c54d02b600443b98767077620943de87a10822104c84e8153086210bc22c832f066605d49e887c5059e200484485310209268663d864b8c96433a47ecbe3177e093406988fc91ef23dc63f48f188ba214c82a840c919f06540c78193003250ac094805705c613b43da48bf80062b023b2c19503262b22329c65317651b7e22083c28ca7118c5e6420d98f6330c2ea81950322179c1db83a5182612441428257041a22f405189d08bc306540c880d302b622fa06bc1950326015c02c81d307de035a245c019025108960e9805e825f2f3c2888bc680fb063c0c9812e80f306540c7822500f20c5c03e88cf014e23ba18bc195031e064445e80a7117101e60c7819100f2028c03b89a0844b089403b8aea844b06540c888f100fa23120e0c70d0d8d01ee03d81c10bfa0534a3d41c1a8f6089403d848b00420704653821f0bc617540ca818f0bce19ec26480f7038640f429186a103e225ec8a1860509ae15342f08489062e06ac06583c3059e071c216864d065e47a43c48c3f1786338465b84fb27f508962ea85dd0ade51ec03d81c10cfa329c2ea83a512f618143a68317044a1c22245c07b0bc617542f384c9091617fc329851f0dce123c87986de8ca701ec24585ff00520edc1d2867f137219fc07b865300f6070465385e103e2134c27684d727f62f22329c07b091617fc01484c90382065c10f8c33187e30e4006865321921d9246bc45f04a62afa3b2c21f03fe0804121832f039a069432246538bc6175428f86e70ee6431c22988250fca51ca245c07b099207040cb8653091630cc6028c3f1876310c22e800d24a22b6a245c1c100f6132432985e30baa148c2f3848b194e064446b8a3d0eca2f0c5d98bc708ba31d44fd80fd21611d9651e8135169a32143f2909318ea2dac6078c2b18360b8c3b285d3184d28f627b84fb19e1235e5df8c13199232ec09a84f918e9194e2f1807b0992175429181c1194e07c42a68a3d177e32dc00686530bf2235a51ec1c10bc601ec26485d50a4607c42a68ca7147a2ba427d8ce1179e30ac22e800d17cd2ba603d84c920fd28f62f1807b0992175429181f10a9a28f46029059187d28f60e085e300f613242ea85230d4207c42f3848b0a9a135c65389c318ea416409a8bc293874fec5d949b9839a1f4414145e18cfe03dc03d81c1034a514432285e10be125ee2fc87d0926f30145b58bb28ca7304c9398cc28adb40dc60f83f790a6335a1a9c97b12ee1a944bf408b8f0a1d8a042c48904fe032a03dc0850382022c03d8003000e064c0ca83f700ae06942b6832f043e0d4c64d8c7b0f66080412687e51826431c030834c86a7022c03d8003000e02140e08193032a0fdc02b81a5126e01641f781d306a626e46218c830ca6440467849b987ee070403d81930006065402b80850116001c0d289370ada0cbc02c83ef043e26e44e18c390f66080412687e5180a431c030801117ad270e27b87b505c651bc16449b998ee30d465e902e926f178c2ea818f032604a41ba851a91ef117460543f78382022c04285e30bce17741fb84eb2199235e879947a8f330ecc1db81f287ef0ecc1db947c825f0c040934085838201ec00380030116087c2f181950bce) (q (ReplayFast.packedGroup 6 0x1a140dc910517a104be0798079031e064c35183010cf204aca1582cd09da0d0c3fa880d21262354097868517a123560c78b0700f21fd440883b3032a06441d683b7074a23543b9800b001e2fac8758c6491ab063c0c98301025613b403c80f30cf20b341a187f5101a424c40888d1832a064434287730016003c60090eb18e51fd60c78301032604ac27683d08f6b1dbc0da434b846a4922199c45f26ad09f6139848880f31ed419980f3031e064c26487f50006049c171827d00c201e464f8c6318fe305c00a939480f306540c8833300f609f404e842d0fea01840c780f30326000c09484ed09921ed403c8c59181600549178c7b0dda2cfc64140798f6a0d2c03c801518b501e63da87f501e601e406c818f0326000c093827d00c20d2c46882e3065e192a468c01518110d2e0ca8191066601ec13e809d085a1fd40308079031e03cc06c81930006049c171812909da13243da832f11aa1bb446880d711c20d2c60488bf176523869178c0e91ab235415f8ca091ab192c59f8c1a84fb09f43fa84c917ba0ccc079818f0326000c46a8be30dda0e941d683b707661ed45ec801517ca04a4276875a91ab0e941d683b7076609f43da8bd9002a063c0c980f30006049c171812909da035c5d788bf83aa2d6a3fac4c904fa0ccc03d80f300f2036419787f524922f8c5ee8be517be0d2c8228bd48eb72fa415fc559237909f613e84c9057e064c00f87b5076606541db8c9c857f1d6c15f824300f203641978ba320711d6e1db83a5057e090c0c7819301e609f400f812705c61ed41d983ad22722ef462d81d503662e8c3eb42bf831e064c079827d003e049c171812909da1ed403c80d907660eb41db83a505620afc3ad9139177a316c0ea800b16b51d6e0ca818f0196114c3ad8c591772002c4e38adb18d6121462f475b81b20cbc206c013081909f63da807901b20cbc478827d17663024607800b081b0884848427d91e21ed403c83b3032a063c0c883ad076e0e9426481eb04fa44e45de8c5b03aa034c47488bb0296233213ec3b70f6a0ecc47884c903d60e9413e88d5066601ec0ca875b18b22ee412680d3081a23823adc195031e064411088bf177609344778a25138201dc3ad48bf832a22fc1268c8691e31ed41d98195076e064c00c8057099207b246ac33319ad234664d89a11825083610688cf82b62f8a1a5c45d049a433c1a587de8f6b0ccc03d81ad035203cc03c80d9031e064c3da82b1024d1ed61d983b7004a4262199c333000601e40b94435881a321a217ccbf1a0213d4674433381e6132403c80d9031e064c09382b1166a01942208333085e0edc1d6824101b20e941a2861108464bec3208628885f0ecc1db891c866701e406c83a5075a0d1430884410846063c0c980f3024e0b8c09484ed09920ccc19781950eca015c1ea842f086a268464d44358f6a321a217cc0b119e304a210c1950326220220dca93153e029c51143d9a4620f62206c1d518cd0cce0ca818f076e0e9400f8069086a031c23f84c904fd01e60ca818f076e0e94264833300f2007c03484352902031a03cc33301e60eb41d2840d0cfe15ac1a282cd11fa01e40018019024a234203cc4c906661034376856b01e619fc1d283ad068a0b3417188f511fa23c42a68079181e30bc19a842f032a0644006908311a901e620680f311fa23c426483330dda15ac33f83a5075a0d1416682e311ea0edc13e89050012019420d84211216093441587d30fc223cc58c807892172ef45ef800b032a063c0c990c7111e2b6c3eb81b9036e20ac05380a5177a00e4453490591fa23c420684c906661bb42b580f30cfe0e941d68345059a0b8c06b88f491fb23c420684c9066615ac079867f074a0eb41a282cd0c8a0edc13e854d181631dc64b833511fa04944828bbb0a5e06540c980650836108402b8bdd22a201e2482c33500120194006908317b923f60ca818f15aa295c050890a91e31324199840d031e15ac07983a5075a0d14322854d032613b4350812909ae000c00c88d111e123d664d8c13199a0cd44d048d1874a0eb42b583450c8a1a8426b82cf032a06444688bbd21c62f7c0058a3e91a319fc1d283ad0ad60d1416682e30c8a0b3c2a681950322234461783350f7223568718bd491a315ac126882b0fae1f4c3f088d1219e23cc19a88d517a123ce2b586a9180123c60ca819118ee325c19a865321c62f72329c2cf0f71103607984c9031e064c20684ed025604a418080270ca6320c64984f518f5194e0c9818f01e6103427681290032009c095830105c613241998653248e23cc4788cb109ea326a479cc2b09ea304a478c193031e03cc27681290032009c095830105c623cc5e78bff11e220aa479c4f510562f8c5df88f18fae235600590c691a341449244653876e0e9413e81950322328460d8bc7049a20ac3e987e10406438c32948bf81a608844774653876606540c78191075a0edc1d28c1b17d6093406988bd02922342206c4c9066603cc2f185d5031e064c20682e302564954a158519248e194c5ee8bbb00162b6463d8c1f2206522c64546538666064c2f185d5031e03cc20682e324aa50ac0958519183e19e4166832f117e2ef45df88d507a6440c32948d590161f8486748bf89920ccc0c985e30baa063c079840d05c64954a15812b0a320edc1d2827d248e) (ReplayFast.packedGroup 6 0x1d7c30983b3249e035c0f6918b0692443a0c2c42100e104e617082c880e306540c7875f190e06540c7875f00e204e401180c50292061437580230baa17741a180d90ade03dc81e4185886a090c5f7800b0f6905261db83b303e64ca209cc07907660eb41db83a5217201c465f8195031e1d7c1d983b703e6321c09c932918ce003c3b18195031e409c64481b508a64aba09cc3b3076e07cc9948434811719f41a182cc80fb0d0c3264071832a063c3af8bbb00e20d0c87a80f701b201f42a6856b1786022c5df8195031e1d7c5dd824304e606e45e687d708b6419206bc5d5032a063c2f380c704fa0312045c195031e008c06380c508a6090c0dc9113082501c61498bc700f2184c2ea83b3075a17741db83a50ade1bac68a834300f22edc3758bbf09ee06540c7875f1776153410e824300e2114c06380050eea01f603c8bb705c60b9c9e28bce80e301e45db8195031e06440c98ab315b648cc40b8071248e2eba03cc07d07de1d945e4800d00fa132403c85d5032a063c0c885dd0326022c06b803700722294453814b0292056c45a88ad02722f7209bc5f3191d035e03e83b709920ecc01680d703d60614006808b032a0eb40ad8bdd03ae00d429a80fb026e03f447188e705c21a5434b868111d6210447641d780fa061403c85d5032a063c0c885dd032625040a5814912ba256409cc34321c615ca06bc4c900f20034045802d00fa06540c890eb17ba056c09c8184811703cc0c7819301161bb4013812705c6035c5ad4185832a06440c988bb006a24ba09cc4c90f31035e03e80790baa06540c781910bba064c01b8039114a229c0a58149116a3264456408b80fa01e42ea8195031e06442ee81930116035c01b81d90072075c45288a70296052445a88ad068615c458393bd116e16cc1c1813918be43ac46741398ea201f40c283f307e2057c0ae880481af00b426483b3076e07cc04580d7218e1f5c2ea85dd00f206540c788cd032222ec0a488e50686052c4748571032601f41f781b705c61c3c09540d780fa01e40ca818f0322064c01a892f128204e487588cf0f6a035c050815b17a904e662f87b501ae48fa045c07d03aa0edc26483b3005a065c0f580790baa06540c781910bba04e401a88bb119a431c0a4814b11ca022c474413980f217540c781910bba064c4978941218e05240a5895912ba022e1a185730c2a01ac04540d781e6063c0c98372811703cc03c85e30baa063c0c987cf0fae06dc0da82e30486086410f81a3059e0dd451a9254807f022c01f407d849603cc03c818f0326094406b86ed004e04a4276807d02722f5460d8b69001620dc8de86850a9a30bc149c34301b104e606b802701e6470c03c407d84a201e4125818f032603cc06b8027024e0b8c09484ed0dda13241d983ad076e0e94006807d17d62f743ad90c717ca46f43eb81b900d6156c12190f5180101f6125800d031e064c0798027024e04a403e86ed00f217540ca81910bba034c0ad88b9114a230c000813702720f543c19081118a00fc03f8081092a0a4c21691a70ade036446493bd056215ec46585e106a2212a06bc25101ae2f8c0ad84c9049600b406b88f884a3414c03c424b81ae092c07984c9032a063c0c9825118f62efc00c942b05c6015c0e98b5a84a3035c125825084ab056c5ee42518326063c0798027024e1bb403c85d50bba088c004856f265603641588255035a094212ac07901e6009c1118193031e04a427686ed178e0afc5e1424b8496095418b8251175e004c5dc431797c6004c62f425581e601e403180090a5e009c5df4251804e1324a44424b81e601e42ea8195031e06442ee819321d60d343768027024e088c004856f2656094406c40d781e601e40ca818f0322064c06b82e3285609541258015177243ac4684255801a092e0c7819301ae0b8c095812f89da223a06bc4c901ae321a092c01f2385035e06b842f01e601e42ea818f0bba064c09284ed025604a4001801f025e306c0f8800d0ec6409c0dc81b70486074c0ea90f5181215cc0d582b1028904be09280d7025e2da440883cf08ae16a40c9818f01e613b4094800300f217540ca8185074a003486387d7037206dc121824b04aa029c05281d921ea0c5c453874902be057429588df0ea22012092c3d110222da406bc42f025e0f2407984c90bc6063c2f381930696035c092812b285613b45dd83d11022430c0dc8243080e200206bc0f30992063c0c980d717662eec1b9c01f24ae0dca06bc193031e03cc00c812909da132403c846101ae302a1a5c0f30bc617540c781930a36122c5e3412581e6063c0c9812509da04a4001801909922eec1a58baf174600440ad87d721e206e40528243062d0d2e1a58078824b132403c85d5032a06442ee83d1101620443de90c30fea000c00c8125177607c42aa81b90a9a2f34121860f21ea08742b9832f213a438c5d747f581e601e4447800900c61fd4468c011175d1fd626480d700222f721b9c0f300f2063c0c9801f00ce0dcc1718126885f0f2409784bb085e1fd40c9818f01e6178c1e485d5025e12ec28d81290006495417184c900f20f4440688112126105c86188d10cfa184c1a190f5108a090c0dc8c928feb064c0c780f30bc60f242ea812f0976146c09480190006495417184c900f22eec5e784f52036203440890932186)))) (q (q (ReplayFast.packedGroup 6 0x23e2ea802b026e05342f380850c16122430980f70cf2230c0ca818f076e0e9451a8a5505c609fc20a90c701961f5c04783d90371084e09b93ed010a00ac06c8703029a184c03d85eb0cf206b4158870d0d9102160158137029a03dc46183b3075a179c1db8213127a19ac1f980d927da07c41a184e509da01ec12a82e1229606a420a81d3010a431c3b987d7104a06d431483d9085a305c61190c118250fce09b88c30056053407b83f30f321dcc41290c70fae19e42f183b3274a1b8c45d82e30a9a084c49e83ad085e0d0c94489f7045e31c2217c195031e0edc1d2827f019610540dc83d9182e308ca488412882b06540c783b7074a09fc06588d118150fce0158137029a13b426383c5078e0fbc216854d11861dcc412888f11bd09560158679026e084c49e80f7118607640ca818f076e0e9451a8a5513ee0b8c13f80cb2622023a109c14d0baa179c49e8488829b03dc2ea85e70ad618448a6893d0a1a11042118b51092104de01588c300f2178c2ea85dd026e05342b780d9127a0cbc1a18ca128ee17f417f82130a3a0954894414d80560534106c5fb25f5053609b802b0c2224f467681d911860edc1d28cbb22960fcc641827f28ee498c19788b5183504de015893d005604dc1db83a5029a4e341f9827f041a1bac20a420d805604dc0a6938d0a9a06440ca90e325f617ec46183bb2126076410684f7256e2e9c25f43f38c220edc1d28071068601ac142821c829b00ac09b80d906864bec06c832f118607640ca818f076e0e942fe85fb04fe33e40a68c77193613dc56d926308a6032c607414d91864b9c643413783b200ac2ea8195031e179c2ee83b7074a15bc06c832f068624f40a685fd0bf609fc24480cb026e305c64f8cdd249a32da12ac2430a69084e17f85e30766439c9f1870323161b8a09bc1d901b20cbc4618559259a01e41d983ad076e0e941418c0f18464b9c60582ff22523454a488c1309ee2dba015c67911860eb41d2802b07e20cbc1a293bf026e43a48878211042623543ad8c1b182e07064f58779235504de1d283ad00560fc41a293bf0bf60e941d683450baa17742b888c3197e1d8c1dd9037212604dc674414988b62e6a09bc1d921f213dc22986851576343c8128ce480bf0ecc1db90850356421c1e2402b8cf2230c2ea83b3032a06441d685e7074a03dc01580d927da07c41a284d709ca13b428693bf0e9604dc02f86c505920b3c17090eb02921184248820d15762b6c1dd88130f4242245ea4149874a0eb406c81490689017e06c93ed09ca04dc9df81f10a1a13b403c80f70cf243a4887820b0422084c46a81c1056206b489088c300be49241f7888f0419070633c86c90e1a0b2209bc2ff28722952015c0f70cf217541d685dd074a15cc01585fd05fe443c8e5402b8baa17742b980f70cf2230c2f183b3076e23840e0910f03e617eca4a802b048609541e284d709ca131c37188bb05c604dc1028645059e321c0dc87d70f46042a09bc1a907e61f5c0dc813709390fce46190c684ab090c33c8191032a438c07b88c3218e1f5c12a81b905c60b24166820507660eb449583c509ca0b82015d10f0bf601e420a802b0445070647083a50baa17742b991030e9606440ca90e311860eb41db834504fe1934171842f0382431c3eb841507e5070632286790bf614340e086a091cb1efc0aa442f874a0eb41a281d90322064c5ee8bbb02b610bc09a893491c317542ee8573220603dc46183ad074a44d447083450c9a0b8c86383bb0fae1efc47283f38372230c1f9882b049e308a472c191032a17542ee857321c615345ee815b085e0552471c4410c0e1892470c193032a220407b91350baa179c9df806b11c122d606c8415832a063c0658069116a1054a4a83c291c3124456048df882232da46ac5d5032a063c2f3946a8d771aec34c48d183b20ecc0c783ad076e0e9463f91391916117c466c16d04a628ba464c3b3076e17ec286906707d5230e0c881951186438c402c4511009230e0088bee917717541d282cd0d961c1486f405f832a064c02f924300b122de64287a1020922d60ca818f002e0312456c4ed15b522960ec84f708412106519810f12d505460ec83bb0f7e0542402c1950322027404b806300f52006973824f0ec60cbc48c47f592120b323ccc67527c60bfc5d640a9806602a23bdc243065e14d23bac1d9182e056c0a8c16d02a251c424547718dc61b1a3b2cc170aba30ba3adc1d90eb633443a48cf48eb70764966939b0ab233923a4c55d25991c3e27b91bc8ddb01a490a45e189f246f22bdc34507e114d686390388993180c888449d83723162245c16d211910be63b8335192d10862298ada87e7303c99b8ca887e303642ea932686e74e643b34351802a46f21a6c6070c550d2e26183cf09ae32021a4c22103fd0c5e27293b2857f08bc9aa429383524ca403d427d8baa06540c785e7010a1d7ca3d91430bfe06fc24480ca810b17541d98195031e179c1db83a5032607cc4408461010909461a2864484970eb42ee86fd0e5901c6033807083b301e4623418580e20edc1d290f5093a4be2038c195032601c400b8771030a07641eb805883b306540c78071002e031413985e7076e19ac3af86130766493c06b81ed045e110431441d788821dea0c2c185032a063c0388017018a09cc2f383b70cd6) (q (ReplayFast.packedGroup 6 0x1e42ea805f0a46230c6098c2b09f61d8c1dd8adb206e424c22980771836130426b81d909f6407a03bc611229a15ac003842a80e3201403c808500560ecc1d2807b00e2053403b830900f905364618bff1856056c0a8407780f601c4461808503b205343b1903700ee135c27d81eb194e0fdc4e141eb80f6021403b84e507660eb417089f680f7017c03c8085118607640a683bb0f421d8c81b83b30bc600ac03b84e50cf6135c2ea8523032a063c1d683b700f607ac0fc8809040a114ca3a80cb000e09e426a820705c21914125870727c9081e02f9475000e09f40d441f997fe07e4689420583b213ec2b641eb918602140ec814d0ec640dc86387d700ee13940158207040a344c6568c8f03d64dcc6134207805607645ef8bdd17fe4dcc0f58bd4840b00ac0a6807b00f2230c0ec83bb0f421d8c81b87670f7a431c3eb807709ae06540c981f909f60ddc40481eb07de23dc3ba82e725ee214c112893683f3230c943908915f631ba0f5c1d9032a063c40484530196090c61e8c86829b017c65f408580ee135c02f802b118607640428cc9197632dc27c9032810b00ac0ec8a3d0baa17742b780d9065e230c863876307761f9481b9093010a13044618195031e2b6c2298853183601c40658cdf194102162608cd080ef00ac2f180790baa017c2918085029a07640ca819103d6332465d8cb717c613e42ac8b3f124601dc50441eb83b200ac4618a3d0861061646181d9147a223a0a6c67b099902fe02f88c3119e0544609408580be00ac2f180790baa148c2ee86a10add017e2ea85dd017e017c2f8808501b206141e3841902990616015808501b20ecc1d28079017e0614184805f0be217542ee87cb0dce107c0a6d1430ae5021604280bf00be17c40c9819511020ecc1db81f9035207cc04280bf00be17c40fc81ad074a0ac41d6814d2251017e04285e30bba19cc33e867f09d60fc404782b905864214014805e817f02fc01580790bc617541d985e7076e0e942ff85f7061219ac0f583110c9a1bac28f8285040907ae04283b30326065444085ff076e07cc14980850766064c0ca88810bfe0edc0f981ab056e179c2fb866b074a00ac03c8309017e1bac14281eb04460f8c102c353048d07ae2ff85f700560fcc22083db078502fe0428193032a220401580790bc617541d983b705c602fc28f867f01ee19340f582050be207cc1f183db035200241e18209088201ea102c1eb0766178c015808505c6175403c80bf0a3e19340c9819511020edc0fc81f3035107e62f583ad074a082c1a292fb00f507ae17185d500f2178c01580bf0a3e193433f83ad074a17fc8949147029b084462840bf85c602141d683a5029a17fc01486e72252061405f8345040a08440d682b90be102fe1d2834317324bec891807b017e07e40d641858baa177406c864d0ade4bec1f8414d810a064c0ca888107660edc0f981ab030a2e640a682b90cfe0fc20a6c1850bee0ecc0c9819511020edc17181f30299061604283b30326065444083b705c607cc0d4802b0baa179c2ee83a50e9a19ac12a83d9048e18cc109827f050a081c0c282050dd6312a0a6c085206a06a42f185dd0be2186c1e384eb0c9a07c41d683a50e0e082c1a2408583260654440802b00f2178c2ea83b3076e021428f814d03d610bc21a841503b105360a685d500f2178c01580850a3e064c0ca88810766063c2f383b70ebe17fc01486e703ea47540e7826d091e4aa430a818524b60fc2217c5d500f2178c28f8193032a22041d983b7074a0c240f5842f086b10d45e4414d8baa01e42f1802b010a147c047814d17320fca217c1d9031e064c2f24415882a0454089913a882b07640c7819312b6043c51043f387660e9403c83090baa0edc3a6827f07e6091c1a983d904aa18cc1094353874a17543a681d906a62cc4566863319f10d4e2f183b30dc20e942ea874d031e0d4c5168a51149a18cc3528d0a86a7178c1d986e103b2064c08883531a01091e0ec818f0326091c31e8a7a87e7179c1db866a842707640c781930426210212ac1d904aa322a1ecc1d9031e064c59881150226255212ac2e71a15091e0ec818f032629ec08a811312a1084e0ec818f0326091a0a6c085011e04de33e81c2811f0eb41d2857a810b064c0ca8881005601e41d683b7074a021404785eb026e0d14a3d8c530dd61834014828323a904de04785eb010a064c0ca8881005601e42f185d507660eb42ee83b7074a18542b980d927da07c410884e505c228d40fa94450611023e04280f70cfe01e42ea83b3075a17741d2808f05c24e9427285f1228e521426983e1068a15cc0358ac0811f19fc015807907660e9451a91470611021633f802b00f20ecc1d683a5010a4fb427282e1146a070c184408581ee19fc01585e307660eb42b580850e0e1bec9e882e109ca1b8434c40858cfe00ac2f885e3076619fc3708079075a0e942ff948506121bf451a904b05c100ae2f183b3075a19e4015813701ee02142fd850d03e24e9404782e10c8a1c143b8408f8a1a03dc49e81f10f3217ec0a686790baa179c87492f90e0201ec36381a918aa23241f28023091d02160158137029a230c2ea83b3075a179c04286130c1601ec244808f04aa0b8410981a90e0e074c32682e305fe2d6c20a425581ee19e49d284e509a61c1c37d86bb0c99) (ReplayFast.packedGroup 6 0x275e88c8130939f038404b49c78ad6134a4e1c00b07751d6e0f8875b27d927060c18b0693670bf489447ef8542482239bc2ad063a089232ac2ad14222c0a2f3c7390c161952175c30b03620baa2d9c01b0bcd0c3e2d980a70c6e0c3a12dc7370fde096a2d8c33f0e260e44166437b86f616c40ba49a9873e0eac14149a789c20f1a4d2c62524fe18a24d0c4770c1a084c2fb84e109be088c12380030a0e4e124c0c35f044900ae015945c92bb41f420749598b5e125c3be408d8312162c046866092af0ab48e34937855e509a49ac5bb030124ce86a8308883b16c420e418589660612497c0610fda0d9c04b492b925624bc4ad811512ad24be0878111152d24ae510894102262872491c7571671164e1c5942c82c7164c0b1491d8cee142426a49199cc24e747a5439383a20e4c1cf9441233a242c1668673039e049c098853f05c207840a3490b86b20e1c1124909835a06ac162945108432c3c2104905805217fc0e683b5035606a43b2c38d0ec923f6560817304fa1b7a47cc4df048d23de85186eb10c123d613e842891e7183422183b691e3116c12790c491df0b9c27d81188e0f1394383476b89ea1daa476c6f504061cbc12184ee91d712a412348e98a260fb2473c4b7078511be237824691c311441e348df83aa003c3da48dd8442004c83748dba862060206ec4e901b923562cb83c691a31f943e0815481bb11341e34037806e0372467c62511930aa412047958f2a0abc446866a918717fc37392830b6e091a45dc5b70b1a137c241824704fa306245ac00700060fb42f684d0891700440ad848a811f04a40988545011d22962dd85c103e10e5e0dc90dd02350bd645285c7072e0bd43b0874c914b171c1cb88858c26183c3a5484188be4f8420948138e620cd412785da900f0cd42ed41e583c60794112459f8b3e0dac8c848058cee03dc17f82cc8f3316f41e184a7075d1de62688d0709a91dde33884e50ee1146e29c851a8ee31dc42684121878e0f142168120805700ac9db477580564ee23b8c02b27411d9601592f48ebf00ac9c5475d805650da3adc02b16791c1e01593b48df700ac63646eb80564e8a36ac02b16e11b4e015944c887f00ac21f46bb80564a8a31ec02b2419169e01585a68c3700ac63c45e9805647da2f3c02b156d120e01584828bcb00ac4f745e38056294a2eec02b14bd1756015928a8b1300ac4d94551805615422bdc02b243115b6015875c8a4b00ac90e449d8056149221ac02b24dd10c60158d02885f00ac912442b80562f4a210c02b19b5105601591ec87ef00ac4d443f3805647aa1f8c02b13490f6601591e6877b00ac46e43b7805626021d9c02b1109010e0158042875f00ac4f843ad8056275a1d2c02b134d0d4e0158776862300ac2c442b980561b4a149c02b0da909f6015893284ab00ac8d4424b8056201a123c02b0bd1089601583bc844700ac109842708560efc9d183e484270fe421d83c2841700ac011806907ce4e8c2154207805611d423b85e90b2e081a104c4410006001456091730785081e31282058c5607e615491c683d711e456041d98aae2cea0cacc3d223e13020c9d023075e30f20c8c3012789063e0349264830b02449464151846e3daa0a6c84f0fc2118c129863b03fe197c99c414b80d21faa07dc45d21e1036607687f12831035e094808f863e051a042c02b01ea0ff428783e707d617b402f83c510e627e425384df273d01ee2fe90e880f318148a5407188820f1a02fc3d7078500ae46181d900f2178c2ea85dd0056017c291807100f615cc0f8808519924d7c2f08cba810b17542ee807100f615cc01585e300f2017c29181f103b228f4042807b00be17542ee80710ae600ac2f180790a460e9406c81f1065e230c3ad81d9147a51ec1d98195031e06440c987650ebe0c2404780bf902e2782047c07b00be17542ee80710ae600ac2f180790a460e9406c81f1065e230c3ad876528f6019c06b8017032a063c3af8a8f07660c240ec8a3d0326052c0c28a47129a236c01a82e7179d021603885d50bba01ec2b980d90056178c03c805f0a4607640c781910326264453c8a09021e2cb415880fb162101ee038802b118606540c883ad074a438c03d8d1917fe1d9c3de8085068a32c406c8335268102160158191032a438c03d8bff010a056c02f814d11861d9c3de85e300f2175429183b3031e0e943af830903e219342a6832f02a90216015807b00be332403885d5118617742b88cf1011e229455d407b83220654871807b11861d9c3f08085017e01a403885d50bba11040b98c910ae1021602f807100f633341d685dd0e5a331c30384410c56087c4938c9b23c217cc62f407b83b2230c27d888f00ef0fbc36f407180e200ac2f180790baa017c29188c303b201dc03d808519e2332427b842100d22b02042c02b0bc601e42ea805f0a4601c403b807b00d207644618151147a02120a8c02b0bc601e42ea805f0a4601c403b807b00d2076465d84f91976230c8de854d02e501ee07b914c80ef01c40c8819521c601dc03d80bf03b2230c27d8085a7ba2b6a03dc191032a01c4871802b029901de0c8819500e2438c015814d00e206440ca90e3017e00ac2f180790baa017c291807100d6076403b816d032a230c0c783b7074a13ec56d885714664aac879828280ef0764038802b0bc6))) (q (ReplayFast.packedGroup 6 0x19bc39186990dca06c43fc8111048e1684251895512ea22ac4b9897d0ea2126c294808c894703f45e841118a4e151c08843558b1e16dc8b4430d957a152c19692290b76091a0d8c6a11816032c0958e411dbe3ae41298965159603f44e64111822204540898949128e24b40d8895282231fe418685ad022225544b8897312fa1d4424b808c861b290c5208a4f036316a424b8753011900de8ad86050e46189c258866f0d324cd41938c2b0b1e00dc52b83a5048e16e42dd85b50e16464c8be86e10d464ac449e8a110caa1ae414482a3055e032c37282b706860ae40a1818d036203f450689d513f627844d78381102e0c3a0d8c96b12ee256c03ac1b1123100de8ad86050e46189c258866f266a00dc1d583590cd61c2c31f85f0806f4cd433787230d3218143138c2b0be219bc39186990db614f42a3854b0a4e456c2c786050c4e4cd419386810dca1a4c3859193006e089432086d512160e2403a8b8b171a2ae45788b61131a280c5b68b2914ea0d5c145858b061901d66118075141628344fa893b138a27544fd89e1135e0d54145830d892e0c344254075831203f44c18999132e26143a8871912b2225201bc289055a0a8c157818d184600dc4cb80fd141500de3a987191126225c8fe8037127627144de89d503160d5418a8a370702283201bc0fd1306258c459895b00ea128c01b418d971606345c68ab915462bc44c68a030ea60d5418a83810ffa1982615c3270c0a19bc5d5927707160d6411286670be21acc37085cf25e1309e35985f08ff70c2c3fd4c238b0a160c50546938c0a1c8c31386930c7e4d2260fc5fb0a1a0f9260dc405078a151402c4511860214445d64ba994aa0bfc2fe8ba8975b28d433f81f10d421c345d645238b6a148c2eb8572983301f437d89f694c7009c1808679032217ec53185f0982f009c9414c138ab249ca607c2d505b20892605c5bb27a9302601185fb25b13016308856b0845300622091830dbd2ffe22f8caf20d92fde0028a5307d527c6990825327be1f7a468c67709a91aee493833511a10826964806b0412084c0b987eb158201c44f8858d0d752fd6500845121de08f48d183c700a6466404e4bef864a415a5e5ca0108a24c8a424c06523462f2c8ed884887ef12f41fb824897d70d041124be984e6019c10c818501912f96011907297c7005c03080df251d2f7e304932912ae47ea5eec18511ce397a5ecc29f071a06ec13f4bd7865204fa45bc00d026a22da5eac0290bfe07321c9c2fd28820e4c112485ba80640a4847414d88c6181c36f844107de053442d41f98e460f0c8ad81f90c492f4e063904f019125fe003877692ab25fc08a895497a304440898a449243510c0f648c78ae2108a0c6c18d0312231a483c73b0e7e1b841d8866a86ff0dfc18748d98a8e0f123fdc7510ff51d3631f874c9163248446c88b1120e0e04087830e979f07546b84bcd9eda2f260ea8d9c91ab23543964bc78362096a1c1c3830e652f0e07a80250cfe0bf45dfcba905912ef62e885df0a390c4618883c2886b131c21a4bbb88e2008c1fc83e6977310b485a4bb7802234925d9c43b048d2ebe2a1870d22c60b225d6c64d0d9a1b2c2fa828e975719bc302938697532dc4326414b829601a42ea846d15812dce36686c907164c4a5b8d44103a246744854b6f81ee143c013808f0d412d4626a84d3167b141c59cc4e1048d2cd604b929d01312cc62f6869c832b13e40ca48e98bf623a2597c4a9096e031a596c6750be217ec2034b1988da109a588c3eb28aa0fa2587c78b01012c1e1c486d291e701944794afb803e40f2237c48108dd1e66041879918890d8e1b1942895d706240c385592532217a260c4f5098107162f681cf035607340e281a895d3153482c4ad582da45b2568c5fd00424b54a208224959309d49084ac78b6a15ca55bc09d0b3e18aa1cbc2e7072d2ace07b802a91470e8c17b81f284cb228c55b839528b20994112835b121606b2451cac7114606fc0d448a3958e0e54451945915661d2c98987470b9e44249aa86e295672adc1ca8ab3158e2b4255bc39528b22adc4518ac715920b5c1128ad1853e06a2566c46325b52b2616382cb0376435a55bc39528b2099411282d7156e0e54a2c8265044a0b5c56481bb058a14949104ac9a8b209948dc8224958f0e54a2c8524956f0b1c0dd91b895670ce41a1822528b209fa557c2d300852a5e407906115f123de1f68c2911ed030e2dd8a970ae2127c03480c30b1e109a54bc5bb223102ae06980ab0ec5288633e8a20952705ac276813090bb01a442e4a8f8bf6143453dc4d514cb13441f692830b6e1634911824694c717bc2fd83ed0da2170c1c586472475297e1128525238a06b217ac2f52401240e30489028dab0d6436a4a578b6e129c1234a538b7a0eba526c4d7085a2962523c42d167d28fe28a847507cd28f681b9368945b098c0e44a25a89e1514540943c8bcf17d42f34a2186861d961658765059928760d681a9059e074c0848ba722c9282600381eb11f9245e0b684f722c11ad66128463122e0f3a223c6b515c616dc22386df0aea0f1c2a0917f048d27c62fb847707b11d9618d814502de47c402142b585620ad466541c5838a071c3b243b58bfe0ed24f7c609045e4ca410d8219035a474c14f890a924b110437646ff8ac61bfc12384b51249) (q (ReplayFast.packedGroup 6 0x9417e812c861f2f7c1e1430d8cfa16c498c40c7800a001c06780c70546506c86c430b84de0872175c3ef14010abe30a881a854700140038b2f21b50a6e002800704f2033a148cb69106d059e1398166823304d400287850f4e45945bc8118851b0a0415089fd05090a260fa81ef063a44a20d8c5b727d1062e2de85bf0cb906261d591908223044402c4187897250720bac53b096e091a09dc5f31f0104562f98fae8223091c29f80ed01d60aac24e410f855e4f1a07ec5f3201503562f98d9e814f135c01940a58806503a051c54d20b500de1d28c8c806700dc0198621078d02861ca83870e1502462df92ee811b1c442dc870a80730e1c02140338e4600cc9d883c480671c8c3028625266a00dc1b0866f0d320c9c36d80a50146089439e8bab00660d4c1e24033a66a19bc3918699064e00dc30292b10c4a1b6c05280a317fa0d84112873d0e16211c5d5858f14ae0e2448586d506de1a8c34086e50b4216d40198039014203f404680910a5206c40c4858501aa043c5468b09174a029c3ab84990839043e3a88733113e228441d87c90efa13f422b849902ea2a2206acb2517122bb439987f705d5023629482a3111622643e2878110721ccc087808d030e04540ba80d509fa0bac22b8aee811b1d4c4db8a8b011a29ca087c753164e27940468b3681fb0d84193822506de1a04196810d01fa0a8c44588990f8a1ccc5bb8a7f15fe029c0ba40fd95fa29f45ce837f16e902861b08327044a0dbc04880a1061603f43998a0715ea2e445c7835705d61fcc0c4892281fb227444f91d70fe60bac4e9866115e502865958a4515960dfc5904091821a0cb201cc09115462a5450f8115007102460488733113a22848eb87c905462a9c54c8a2308362a7c08a837a81232aa45568aa1155626fc2948753011b12640464033a66a19bc3918699006e0d8419386050c4a1b6c05280a3044a1cf45d5870b0b6a16842e892b117fa211c2c78a570712242c36a836f0d461a043728091006600e40508733155225845568aa1155614ac0c5830c814322748eb82a3036203f44af4039954a287c548837f153900ce35186e50142062c087802d007200cc59681851222243c48a89130936149a087c315021e044409d87af11321ccc528829b14710446295853114e9043e18a810f02220e0c44f8793027614ac2988b6c82230c545bb8aef164e14ac14d410f862a043c08880a702ea1f1c3c987f302760bac2958531165104464ed80fd15e9043e1c1837f113e1e4c09d852b0a622bc2050c0a1125a24c449c837f127d028614480a112d2263c1bf894a814306242c280a10222043c294899906fe25aa144c1891312262c4b38973130e0d5c319828d0ff5044624c899b06fe25b2087c0d510b2267a050c4a31299024699a866f0e461a6401b8361064e181431286db014a028c112873d1756159c38585b5051217ec2d085d11216179c423858f14ae0e2436a834106de4ac435186810dca02fc0c480a1012203b48a8809f1256043c0888291061e128e4a989511292126e24c849a852326644c9897712d626141488635178d0c3e08a852912e625f44bc830d89320352088c975131a04544a5410f81fa2f4453a810f165102865d5858f14ae4cd433787230d320c9c302870b121600dc1b082250712211c5d5854d0daa0d04095832f02220282052c43d088a091c2b4873b1755028e01b829d0bce0a9c11482390cde1c8c34c86db0c0a4ac43518625266a113422482470e761c2c5d5832f0a9a295c03a85bb108e0ac415b90e905720c342fd80a18196128c187837d0a96028407e80a50145128e06580bf0946136c72e815b1b7636d46d988f11b61128e251898522f22522251c4a301fa2db2050c37d0a9603f44d588c501422742051c9a3014622f226dc37d01fa152a052c37d0a96029c05280fd1171126e29480d48547160c38c40d58ea6160c06a4289864e19bc11286d507162eac36886e10bae4e220c6c2a90cd5044619f85dc81ab200c8eb871880eb163c2da8246806f456c03a8bab0b1e153499a87230c0a19bc385832f006e189c2588699064e1a04372917d02221b8452b82470d464ac449e8a110caa17ec35c86b70b4216ec2b4828905460abc06582b70686464c18682b9031a0c3c1be854b0316136426d80fd03621d4c38c888b1122225444c87930efa035445c83831195035606a849b02760c544dd454b8a4e152c53380a115c9152e05180a51461149e48d88b111f50df641e88af114e029c454430f9c7e391471c8e3d11e238ea0c6c18d09b2136c05f80fd06fa26644cb898511661d44187437d92aa1d441be811510b222ac24d897286fb229c4a98949061f126c04640bf817e1fe408a8113125906360c68bd1129604544ba41b193fe28644da89d913c60df418741118cde1c8c46c869880eb456c30287230c4e12c43378699266a04442c780748223456c30287230c4e12c4193866f24ee0d641c582250cce044461392f0806f181433780370be104462e7890680eb16e446c8246806f1814391866f0d3200dc388870b0d661a4a01bd33506b219bc39186990c0a189c01b84ed22b612c419386e51856163c38291930d420ac415b8343067e089433382ad05460abc1868c0b02560d5406581b11dba13b44958111022a044c3708943256201d20d8c4ed1816) (ReplayFast.packedGroup 6 0x166c648494d88960f0a4a5c4e1089d1eae43687ab265d251e1fc83c48b6b0c9c5ed443b8c22084c011806910ba11e490d89e9041616d440d843b185a03c24a1c403048d23ae22284e1180a23ac1e147ff849e1ffa21fc97f192210fc65540f197a603c486c83a320f50df66b78e691d7204d41be493f8a9a4e0a375c3350d5244bc99243d58c0e01c422082130dd6108c1ea86de927716d42de8422927301a458c4931934e091a496d21b0b1e217221dc02708f2149c21d892d07cd24be1fc83fb004e091c241851502f2031c094492d8a0a091a3e3c16d0f8e4a02495c4e50065248e22689a6923719ec12383a50a16135248ccc7100fa24561b282b49227180c3148525071a0e4432c48c790e6143c2f691ae8ac70cd42b1454b8bfe13442a584d490f317f487b850d0a9613423abc4f720b1178e86190d10bb5161626290a7265d158e2ad8b1689e70b341ac82c888ef15943ab4223888213cc11184770c1a109c2118003270a16d4463858d00e111162228bb289e7268403844b18b6a4f6a111c4770bc6161400185e5004e13cc2b185690c1a109c2588247044643fa3ffc2e7187a413435846ff85ce4c42258c5f70bbe12c425788790a3e0f922c2c4770c1a16143ff84770bee0fa49c2853b0c1a15a437f45e3800e00142f142238bee11dc306800304451b3e2fa86ce9223093c815908e921f07740ef8224885f03cc17e842e9217037c497490780d211046008173078e45fc0a584ea8e7719e400380030e75096e31b825a8e4b19bc392869a91ff0f14a2d83c28adb0c748ca829f071a2f640f6828500ce15b247dc80b1062502247bc0690dda063c23f858f114605e42b848f581e62882474c4f510a5236612f826f0086242c0fe48cb914a4af2462c33706c2085a461c25d11670cdc112454b8052152a422c2cb059a314c18d839f05c120ae19b8067120608923adc06b0eb506061d081808d57114c60f42a1981e0fd2059c00300ba015c05982a10e3d176e8678adf105510f60f18528872f2b148f783ec815f118c536932080b707dc02d8e2d087a0e5c70e84f5066a02ba21ec1f700b638b419a864a882f0034153439783ee016c71682e71b9603cc171824d0c9a19fc19780af09da1aac26a854d0bb50a9e27a829389ba31020fdc45d091902be6fc90cf0fbe40dc4298e130fca425c02d8e2d11861a1470e405b9bf2093402d80f701e638746e584f502da0e5a02dc0af1c2622cc02d40af9bf2093422e80af26e607ec6e5832f01e6431402d854d0ab213b40f88e1c815f11746fc824d0fae0a4c3c89061015e053c2094293a30a37e202dc1af1bf2016c19781fb0fae1f5440787ab212e105c42983d31c26114c308867d05960b34171831b108a497c70e8dcb09fa15ac8a68c0505f24fbc388843d0eb907ee12681b926e60b8c43b8dca80b737e402d824d03f61f7c10141fb849a409c0da853503a600540d48dde80b737e4126821f03f61f7c3f29037204e431c1e881b926e606d41f7803105c6372c0e98d2d231e21dc00c833f00b60a9c14948c39bf2027c126818301ee38b435483350fbe192c29a903705c60b9c6e5800d1a5a48a436f84ed197122e69d2831709da2ba2459c4ed09ea453470e48b18452085a457c32f059522ae0108b709153112c1e047338e660b22453c3871301228e00f80ce91430c741918a348a3b14ec28e48178746205a44fc06b031e1bb423f86f904e62e048ee8185019522760f28ae0912f09343da4895812a025c10f88fe883f117c12990c487eb50a48c782ed0449017e00280070886428c913841f07ea1ec402f922307f211e423a9307048d107e00285890bd6107c47b487f8bd6001c14a887f244e110c40d889111e921fe43f889389ae01c243fca091e361b7c1f788930bd6001c6ef80110ee643c441b887e912703dc7984891800e428c913881b111728142a0847d048d21660028503000e0fa447483f1048e45fc212484b866a27c2423c3fb09fe0faa41ec00d1aa120ee0068d5c827f1fec09f483988861bb223dc47b048d20a63c29164902f0aac947450387f6140a0becbf302fa17141f647fb865248da3fcc9a923a91fde22f8c4e8fe70e840fa47c980220eea3e3c0f902a50a6e229829a8f8b313496147af8ab24b0a3c9c26904490316002800701be2f8c1c480c48f0332143d081088efb001400383ed25a62f4a3abc55f048d1d4e34d869f0a86458a39dc2ff0e672dc41664719804e4eb409846db8006001c09646b98c06091c22486650c49152e2c692230a951ade165843128c91ace01485ff0d2712841fe866114a60fa2330c5751851096e1c0825a8cab500401946418c1e2fa2055c00b015518ce33f8a24841711e410545e785fe50e208fc023023d171e00193ae8b6304349f9432d865a06b22d6c0f314c5162e1d088a28b0b184488845838cfa16c22a5c029118514c60108b008a5747d44d64529804228b2293c027147d13f633d89c683d701a40f54085803a021226dc5f7199d128e12e90e4893b12145f2449b8b1e295a24cc59116a50646079819088af17e49ff441d8b8e4cfa20dc5fb23750e0e3b089c886ff183c414437b80224a1a1abc6cd0b7e1b221a9ca0108a208f48d190ef12ae454c1964053896e014c9a84341a42e2f52196c1a9078e0f0c36b862d0c56180c4ab431581e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x500c0cd908e911748140cd88968fab13e43ea4295852a222a552c611052a2a8e308888ba44e110c40d827d25650a5603292272146206c14a888a9543004c54fc22124092a7610f9152953317cc7f9447588ea15a455d4a958c22162221fc43f12c52a460038172927717cc7e348eb8ad607c49f685390c22110449d88ea8a67075460a8532951b17cc7fc4a8b8be63ee2235c4e108d52a26033827323b929f617782c894ef095c4204a7588a207e23eac2e7187a1f542f685eb2126301a536c0f7003a021461683fd09be18cc0f1871b11424cf2533c5eb183227dc4bf8c71118a0d94327923894cb03d457d491b81ea246a531c4e5185924ce276806714c64f2c1778551126607f4021821c94c7007c166812d094a0c942a84a5780ce411a2aac4f50aa9294e12b8abe9057019c2a8882b0c89028e9d280a3062d1c3660c89f712fe24622d9c6a101464fb2108c67905fe1c3400d81d1039e01ec18382690b66084452582c71606179c2e7874a8e1b0bfc33c84af000a511c0e78307065607d2257c2ff28ca286438683c5078e12bc2a384068d870bfc0e786c311fd29466228b110b7a177c24741cb83ea072a4ecc5570ead015602a89d8872f00a41cb902c949f1fec0fa48c18052230413580670d2647544d98816814713b405143cd88b642c426b83cc948b009407989e29487008481e4a4183b22b5c8554a3f801a1782518c45b160928b62ab8be687671824010826b00ce2b0c87d93cb076528ae5f389e12379289e17f8ba919ce193400d8345074226be1d1838703ea328a468c4ed0a9a234240acadb102a2f9a4d3c2ff0115208e079867d004a0bf44d78b1c8e73208c20946fb802a431a32ec6fb011516e681390370e72182c0db81b505c6090c3aa8a2b0cb9129e4a3850d0cee43dc26884df0b7244fa12ac9470a1a19dc42383eb25060fb436383a5094e269c12a45b98b721b1a512c0e703c5288e2518852943f114411a84bd013646941e3490198fa104c26b881d12020f1250cc67916e60b32508c4ed2319283641991ac8feb0cbc3fa4a0381ee280a505c22110b5281e22d848c940713949d2831712a22b1a4ffc7d718791a4e00e8692928f251c24d47ff8e621ffa4fec6730fa127ee031852e93eb2e143e944a38a9a128a4f4c2cf144d1bee1a186fb0595128e27681f0872f09b42fc80290d660e5c5ea84a3051120b609391df02591b36292931a8b5b0d4c3019274885f0094217451d85fe19e42fe8029076a511c359807b03ea0ea48ce832b0b5a0b1a1abc82d0f3a0422183c5fd0d921b341ab8a77060e2ef428e83ae93cb4c2c40647ab8f562972150d1590541278e33c82ff0e6527862298d0493b7019c4f745138bf60ff400e851293b304f447f47038bf60014289c3eb0cc2144c1d745ad86ae1c0a28cc5190b5915fe00c83fd185a1ec447f8505183615144b8808903ce04a405e857e93ab2e9c80d49d389ae42a24e8c4f905ce4cbc4e6d0dd25ed20ae46c821c8aa3154419e882a939331045d3888e846708cc10b49c783c2006c14c8039039123be383897f052d221609a88ee8e071b241c58703110a517a24dc70712c63244423849b07d9251e286850709fe13944a88947048d271607b867f0a1e009c5328872937f19fc5df49bd946a10c432248798cee21e24a1c561280d101620289428e0343a438086c693770fbc65549b793ee0d0c03e86130d2e44cc66540b3804240f421e81e50ed208949e48325016526d61f78376935f2dc41644587968a46f20f1c58700b1039e2a2854100b1015e073801b03c6015a267c50f01ea133a198c331135a3f7422e8fbe935b118c22f8faa935713fc2414911844224424d1c5c30e89236e46d8128871f0e3c49a49a184a614d24cfc0151e19266e27c8005000e40dc3d3902707a6114c0c94999845e07f24cbc411223a46b24c9c22120ed263e066858d227a04c238fcf0d1d2e21cc78440e981d21c7c2bf89708da308bc19646c78d8e4afc368498d992a2aba463c02701ea143c56983e7118e17b41fc85bb167213424c5c50f01ea009c06b4141828e050418f8984890312048db416986d605a2102c205284525b60328b3488f70e2c3a5446b8c1a108c235847a896b12d436f43698c0e238c0b983690c510c46032831112da239c59a431189c207c4188886084ab12a412a49898c0e4eaa4c3c3c3078e036c498c541080d2246448903c86d30da41a74445926211122a5c67f01ee152a4c2c0f5217514ee2a0853b0d41260e03288fc930317342e784ea92fb469c2be85b708d617524bcc4e108ee091c214893b000e13524b5c4df2391257e07a8027011e17142dd88c69263137c1fd83c0888b1114109895f08ea24c2222c4450bd617bc1e384df09c20f0c1fc896d048e135423a800507d913364b5921a81af035c09844a78cee17ec25390f7099a0efc5fb497781ea007c04748f98b2a23e24bac02307cd25ce33f80f70ec925c600e83e692db137c23b496992da16ec4b4496d90ba25ae2f5887492d3031c9cb49679d063a1c3988e8492cb056c35d496389ca19c426649618a722ce2222c50709fe11144ac850709fe111459e83c692bf084c23b842292b7019402f800907ba489a4acc3f90785255602f942492a705ac065417580d2008c5e9817507d1100e00b840301ca01624a8c67125d6) (ReplayFast.packedGroup 6 0x4b5c2a982e301162f3a4b5c019025e1d8c6c4902703aa51fc57f81b6923314cc6c447d989da4e920f6c5f31fbd04be00a812f01f607b410b808b05c6006499b8fdd14ce1fa212ac4fb05ce2f82097c01503da03ec00c812f042f117440a412f9f122a847098451014a28044b5803707de04ba0f6c0150fb207b410b42298bf609520f6c01d0c2603ec33d81af183227dc1a1808b00c60c6c114948318a60e8ca2781ed24e108a64fb86130cf614442878b9909a226dc48c421781f61f6460c806313ee0b3c04582e31c0e0d0c309867b07761e8410b8ec7262213b426884d72111085e3b1902705c60c6c17c81b90486231410b822904491f6600c87d916452ca65cc8ee4964f422c889906c964703ec33d90c70fea3df20a7c535029e2f9a023c23508a2280402383b88eab116c3aa843e949b0ff41e18a4d18592c862f98ffe960319f48a140fb802a03ea0d0c0191f11067e0d0819f20ed2abe2f98ed6951741943fa47d9803a0ff40048a0100d91e3e00e8b228eab41849ab454f906e20943ec428d87fa280207dc54f01f63a02130c28d077103ee1308a8b0032153c7e9845d07761d8c07d85530f52409c1f78f9316060d0c045800303220b8c76e81b702da045c0e990bf1631154e1268be70f1e053c29a42619516153c33e8763218e409c3fa8ff51f261bfc309834301163b7416582e306360be499b81b91fe2090c13088c50449153e3aa8b2088cb154c2a784970a5a11923aaca8b003219f43aa83430be623a432a8fde91d3156496047558cfa1dcc40890c7155e1fd47c48f9b245e23a427684f71f3e3aec180875495172a2c5808e8095172a2c5808a131f2619f4592d0c70fe92c065808b21803239f42f991ab014e3a2a581c67d0cb92c065458019160211441e384d723562c0a58bcb991fb92c067d584510f4a0f1a557c773104a431c1998b0095172abc7408aaf162e2a2a58cc1d51b252c5e70e8a990cfa19d4019872309ae2ebc3e4869b0f424dc2545c019151619f4702865506862a847bd4aaf80322abc6dc8773104a381c58b83331732389a58bd0c717322c0470a4aaf80322abc73e8b090cde00cc32a84d7065e15648af84c2961317cc7454afd806629344644aaf80322bf400c8773104a2c0c1998b99155e17cc80246758cea17ec8a14b03a18e2e647ee8b018cfa4cdc3fa8aff85c6022c7c44aaf8cfa2e6400c8655068601b4004801d155e2b0a57ecfab0ab20eec3df8aa90cfa1954197909c95eb0cbc579c66f0ca91e9626b91aa85a30b443d248c98cfa19548be872322b60d0c19c88c928452bc6171808a919f181493b8723119e456a130c605068608a4130821695230d0c5c348cf86720d0c467401980322a4400c867b0ad6184426a84d30a721104602897909521b7a548c56b152111162208444913f13d4854427d84fa489a320c89f003e19023c7c24d0f1d190623f86410dd92bbe41b834a95db17ec8874aa59e12088c7884aa3a6de3c6a4a2c0111bc1176e008800d1a4101de6eb800b1aa50066483801880b7002c6f140199546016c00c8f3080b7176c00c80771b5e004400c81af00b6393433e90c71556396449e8e57128a10fa03bc5db00ee2bb455249d3878e0fbc4e94aed80322ba60088dde954b431c3eb87e50cfa2a9203bc1af00b60064570801900ee3c4400c8aab127a3c4a555c773158901de570846300ee43c243fc87f0be1176e0d7805b1556006472a80190bb6004400685771a412b860088dd68bb7431c3eb87e515c219f450485da95c300647874aab803219f47278f091bb22e8c3eb87e5154b176c4a2c00711f922460088dd88feb1f5c3f285da8c9f3fd449e8ff083af093421f84630f221ab20c4c4530a9a42ba05bc9f3031203ba00cc01900ca1844221881b0aea4acc59a81d7016e22420ebcaa30033006403481d7120d13f63b9883710220d2e220817315821534229834a887f1f943eb824f0fea408200ccaad003110ee407909713a9016e03586110cfa4bec1a1894521ea2a9493086230c9e1c2a00cc0191cd636e421d805b0c223a042b580f709fa10fc26b837b1d15016e1108013218e1dcc3f2908f1d122b148818e8c803310ec00c8aab0cfa016c49e8e27002a2b82572c5f31c512b8686392630fae1f946e580f30bb5016e02d8e2a95572a8400ccdf9087600645554acb8be63e72555c8eb1f2500665558013127a2b0c3b190bd1f36498c231825725ae3aec87880ad03a60064916493f927e130a562c83710222752555c0130ee620dc4088f9f13ab275426046ff89f61bfa2dcc5f50b7125f627a91bc851b0a3410c443b92fa0fc4556843a925b00744aa443b88762a544be443b92fa2aac1f8c61110ba15a449684792436008c21d83f107cd2aae555897d04462b145578ac78026003c6964aafa18e1f5c3f28aaf112e500c7444ac592fa088c5558ac2955f07545e48aaf1a592b0e6b88e6b0a663e6a555c57712fb25f48be8aa98be63f02552c67d155525f6552897d153f004c703497d95522a7c2f98fc11f7e11044be8032953f2a9456180691c0e3df454f8e7295872aa447e89251f7d2aa655485f31f822ae60a58032955f08848474aa9954a2aa4556c06b11f92aae03586110686251487a829d050a0e7c1d091f101420b1c39182e095533df412788dd1c0d2a9e86387d70fca)) (q (ReplayFast.packedGroup 6 0x20568808f128f9b0b8c8ab477b85c64cda32acd5900163772327c6db208d09560b682548b7311445008549878e0fbc26b889e88e311c4614431f81e63a9210bc3c7232e025a0d0c005166d03ee5c28b6c812b019c97e404d802a013201dc1350075013610b804d119e025486387d701ee19f4002810d034203ec70e85b903a62c648ff80df0a920c7c19283a1058e1dec5f145b9a8064bdc3274217809a006404a8001210203dc0d0806f044217cc8218ff3085a232204ac019009a068407b867d1f260d0c2f986551fe5013600a88cf042e006407d804d012a2ca440a845300021e0c86387d7021a17cc2dc81d511be06dc12182e322ae04d4465803b01a2032a2dcc5b9208223bc6cf45b9925638a2205c53b080d025600c804d01f62c5c2058b28809b03ec0d0804d0026003c70e90411b2501365bb81a1009a387433e80fb0df620043b187d71fe21f3410f809516324bdc2dc8ff4812b018406f8094809b068400c8b7704423f4c0268ff10f9b182c33e86fb0fca17cc1008ff30e4600cc19784e9011a139c35c4217919e085c00a80fb162e19f440087cd15fa40f4011870715511f3686387e500021f3433e8801021a088410085f3065e191432682cf0636068ca2781d314ce1c6c81f897f1f81085e07d81a110323e4c33e80151002085a467c1a1256a233c4a080fb00322b947698b791b9640f43838b7096f320642058eba95cb250446780fb00322c5c594840b15f624ac572495380c2411a205c2210026056c0008767102a237484087bd08a6090c821807f081603444a98152965317cc4958fde962f03ec40c85f312563e72467c1a11dba03ec0d088cf034203ec40c8f930cfa006411085f31fe619545d1832f2415233e57d8e1c809b068407d88191f26093c22d806f044251a4026842d0a9a233c54c494183424ad458b8b7917022ca45c0867b01f6143c4a084d0970b2bec6934b8192562aa25bccb170342085a5bbc0fb034220647c949418cf621cc2b0850f177625025bacda1208238aa58bc0fb03422c5c40c8b770cfa2dd25bbcf931d763df433d801f0a1e21cc2a6801517ce114c1f3853b177600da58bc1a100322cac07d867d10323e2458b8b75802a20025b7c01526c92d8627c92f7223e217a0d0cb2d034129d620182469337181453a41a1834212ec07d8019133607b44eac34315e5266e0798ed3002a3e243b98763102220dc4ea84f7133640bc9368fe107de3f7c49e83c51fba135c97384bf065e4cb24eacaa7162d119601191c2834303ec40c8015003206840e0867d08ca1d8c1dd8801206e424c7ee910113aa3f82232c67d10022c5a0d0c46503422d849b28f7c96c315642f086751f3d299e0ea8a6717912bf670384c91c4d119607d881916c2119407d8b6f16ea19f407d80190ab21d5457e8dcb1dca41046a581d5001e25f43b185b91dd12bf657d8afc96eb004c0e04b6f9d762bec2ac8df9002625f43b38f9f103e24f45508f9a88cb2d8407d809f00323e247698afb1c26004c66c8cd50cfa1dcc4008811106e3f7449e8fe109ea25f480d84c108ca0f4a5b0cb61103203ea5b0c01516c12db66e290411a892d865b0867500322dbc7d585191da52d865b08b6d16de03ec011903d00322dd457ec5f309762bf47144b7581f61564011903d05a212ec00c8b9915fa2a9c8024b718be63b9a5b7cec701f6006457d85f309762bf47e04b6d9efa03ec011903d1bf203ec2ac8023207a0b4425d801915fa3e725b0c1a101f62d8400c8023207a19f470982210be62c5c7ef908f00661c8c3f284d7175e4ddc34d4b6180323eaa5a9cfad20d238525a2cfb120d2386258bcb171f552ce64079061165d2cde3ac919e965f116c5dc90c0965b00540e0419389f2217c627882f08a61e9c8138192965703cc9714b2389ee2722578c8011b292b0e2f98e2e887f17cc705436388b610fc4079061204a18c420940918e1202443884095812a0d8c2ce491989ee40c240cc06716051f6e71d81911cd918ee302915b26f210b432f87da83df197c31d40fb81f603dc07d8019123207bc00a88191d021dcc4128559154225f4744893d1d192066003845d0aa623a495a92b9048643d47c941ef802a006407d891903de070474041ef803203ec48c881903de085e7da8b991fe107be07d8019123220642ac8ac3021a17840f7893d17323f0a0f7c0fb000a06bc7df90070cfa17ec289914902fa2f340f78216958720640798b291d8d20663b988250666117c12b88192569246600a89191cfa1dcc408883715863f74079893d15e21bfc7f04af1a5e627547684ac3a4c64d2a48cc0151cfa1d8c3d38919158605b47ee8b99127a3ea48118fb0958703cc9be8b991da9246699b89191f5603cc76982e707fa1c0c7f04aa188b64d5a4ffd0c713fd286e88a86ac881f1dcc4129356825f117c20740fb81f604bc4dbc5f312563a2a4b5c67b014a248c3b8894189be246a49ac45b1029023e33d802710e6143c2b384d111b6023c94a83a112691dbe3b792f6825f00540974217835e2b0c7728281049a05b450d412f92d603ec10b812f035e07bc07d89b7128207543b19027218e19ec5cc87f5036e2bc47be49418a66075433d81831f7e2dbc772816d026a2504a1d8140936f25ac09789b71542367257fc5f713392a860978a67973235f24dbc45f266e) (q (ReplayFast.packedGroup 6 0x2142ff8029052e018c2d6867f01ee1ccc17682f70ff20b84128408f81ee023c2868a4521ee1a8400185c2811f023c07b867f0ef607c435085670ac2137c43c82468ef713fc3bd88a996a221e61fc894c8ef71f2c1d283f911511d760b6855d1805021607b8085185a18cc04445c38ace158426f824707f2112c60f84ad1669129e56385da89372fcc5588c8c828319dc28685fb0936129c002850325060fb42f885c30d8d027604e81408e3f00440068d1c8e03003400a8d368ca300340088d1e8c9700340088d328c5b0034084c0111a5902a60068d6080eb18b420481410212390c20480a90c96191c0868075035e0f8e31683e28c97042431680f70cfe01d40548771137a1b5c1878e89100239aa1b5c7d70fca4c0a084c0a902120dac323c50d0bf619ec07b81f10d4200ac26f870086d70dac08480a900ea06bc204808f07c717141efc67b228603dc1a9877100da137c14b83e307be503c01b45c581ee27dc045834305a60c241c688d28b230ad43a945538356518c0d6436b95fe0426204875d00ea02a431680f70cfe10240a087710c66022433f80f70ee226f436b8109061e3ba47728eeb06d63aea187c609045e0c3c9948627055a3072084c9bd059e19fc07b85910ee2135c26f8773077620943d085530212369a2c8c2e7218e4cdc3eb87f525ee074c9948f9a8aa749cc097854d085a25645a84089803a0ff43d88881001212cc044914e89ab1944325821f065e06a4166858b18a5050601380f50a1e02140a085ed09aa191c3b8409d8bee027208bd20516f6225a054c0750b22013472a887900ea164402680a9022e023c7504117815216440c18075009a19ec25d83c908be154c08b8e970e3e26142a682e3164d06ce889908a822f03dc3bd808a815301d42c880f710f201340b690c70ece1d8c3eb91070f4e236c2e2850d175a29141718003003a045c5818d5d1e22093405481b28b8b01d42c8816d0ece441c46d8879009a17147a048db88be4b7a43ccaff0b2303dc2c885fb0812129a3aec5fb01ee129a2c8c4090b2239542f98a031d1516462048a030b2203f607e8f3c8b2301d42c8862d0eba3ce4787836b1e7d1d762f98acb201a0dac802462d8cfe13222c8c1af14da19fc20485e910ce164474f85c585ce4cdc79c45918be6367c299900483032dc474f41418a1e305c569848f0b9e1714042898a813b143c0138481004e03d42878085108e236c0a08181028d01d604e85ff128e01d2255c90f120901d603a809d0cfe070a1cdc2ed05ee0fd448a822480eb0274014867f0bfe03dc39982f7081201d41bc839b00da0a5a1cdd1a321de0a2616b890e80eb254404e85ff08120e6c34980290cfe17fc07b873305ee152c28384ff138a21e41448c450eba30a45a88a85048e164403a844f0c5a2c3458c8240873702742ff839a8513123c8c4921f09560a223fcc3ab0ff1254604e80290a9613fc07b867f09b61aae5a88a8500ea0f1a04ec09d12a203dc87b854d0a1a1a8426f803717ce0fe43554951813a023c59b895116523ab259bc951013a03dc30989f701160ad4391809d0c260d0c07b808b18a60e344fb8951056a0d944698c709653398c7b692e91e9925462fb90f3013922ee22483c0813b10242f4809c90e7094c67545e98a1e1a8433f8873227e02144a8409d813a398c7b98ead0e923d3204ec39b0bd602742f48e631ee63ab46f4855d0915191e45d84df118e035a2e1c5c30c8e123a58bc45311d92a3e11785ab2652346c30482ad18d127b6216830e811f03d4042808e86d70dac12984ed13da21024c6c4d709da4fea4bcc4531735242626f8978872703cc1c945afa8b2242212dc5af04b5257e220898892a3143c4af485989ca25421b4c44106d1205e14f88168d6f17ec42c45cd8cf21ada2c8c5cd0b2125ae07a896a90571824415456d931a19120ddc1bb0ad9230e13488c2950b137c59e4795a38e1b7a1fad15907e918ce07b8632897312e43ca4a458cee2a3a4f1c5fd13c526663048998869b11041a6473b8bfa1cea3adc6150eb5140e2fd850293f318149bc49f18bfa2912026c1970099081e2548206872700941c941f98c0a07e24dfcb091ca922765728f0090a315745f3409d813a19fc4288f4d1cc63dcc2ae92731eda219e2fb910c90a317fc33f894706f217765658f0e87ff1574939409d81ee02747808e631ee62c5c33f84ed0a1a3dc41b584c91ed90dae22f8851137227c204ec0f70bfe00a45e1854b137e13b4171809d1d3e4c4472a409d8bfe027433f87d0813b102407b854b0a0e21e40fb83ff188a123c90f9189095a12ac50185ff01ee00a44df82f705da152c28384ff10f22f0c33f88670bba0964316806d0e5a0dac04e48678bfe03dc01489bf05ee0a2614489a905060a74542428997aa0a241d582a515090ffe07b88790812280c3ae85ff01ee00a44df82f705da152c28384ff10f22f0c33f81f710ce0ffc12385dd13f2164431648678bfe03dc01489bf05c6152c27688791786219a3aec9570681177658685dd04820a7444e45918b221d749f6485194ba214446b486796522cdc5b68a5d10ce17cc42788d71d152db67758b6b1b452cde7748b6b1b412ca67728b6b1b392c66152829d03992c5e9d28ae58be63dba533c45f13e11d2619a874892832d3442a48cf8bee4b42464c6012285) (ReplayFast.packedGroup 6 0x118c42546e388c6294a27ec3c9081213f40eb44af8bfa12ba355d0cb1bc5175e99d8e5889fb175c27e4435800e10d22ebc5d71e623ce4787814d1caa01a40c444fd8bae1aac3718f471e6a19f43088745000e17c414a84fd1bc51d16308844101fa456c15082a926b51aae2eb86ab0dc719e42fe86070be11b1e3f088fa8d571b947a08f130c0e141c034814d1cb119c632f871511c5191e1978b1a8bd31e5415483ab069e0d3227ec01109f9175e2eb88eb1e7d175e33f86e5144e181c27f82970bae0b8c17e8f391e7a356c74f84fb0f55175e07b867f0b0f1dec326456589be00da153c011054d141e22081730fd615c450283c683af3c6c0eb8f270a0e440c79e85498882152436f418982e606245604561802227222a5cf471bc6143c2ad90ca8a8f156c4be450f866a3d1a286c2f10ac9141e7988f010a0e249472a45078c1a03dc33f85f1052a377c5d187f51e1e25cc3ad832f0a9a432a27fc0f70ee2110405289088977478c89a41d79e4e075c78080191e363ce479f855b09763c3c271c24f1452133e19a85350fca1f0484b81550206226a25dc01909763ce2266c46321e112ee30a806b1e7e156c25d84cd0a5e3a7c8558cc507de114c2318abb278639542e7913510fe19cc47f44cd80d6156c6ad84cd208e3a7c27b8cc50d0a114c84982af1386377a266c06b0ab63954231876b198a42b479e8e9f09da03cc0c88301067a1fac1f58b1e8967224c44d4435920e23f2212c00b1001075e79381d71e350c4622183112145075e0eb8f33120e394c47e806b029a3c320a5c44102960f1a0ebc1d71e010a5e2208c9083af3ce414b867f00323cfc72a846303ae3a7c4e086011e7a212c8878f0e83af095c23180f70cfe075a1fcc6010be10a5e14b800311fa005c1f5c003158230048b586de83af0fac0eb8f0e87d725cc3ad832f0a9a1eea1f4ce5b0e62396214bc069052d0f868d683ad8aae135c89683c6874f161c5f3438584a6237213fc5570e620e9c4f087388453117c5cd41e38f1a02b20cac24f0329061e1fe801d09ce078c25980ed07620aac82b871a82230ff400e807309420fa42de8b110bbe04420bac557145504e62ab8840822314fc2eb8110817b0134798409da5a21f0c9924073813a03d42878073004602f423c8875099a0f9c2f683bf09a102f60398023013a03d42128139001202742878073017a231c26f88b48273027407a850f00e6008c094898b12ee4514267409d80e6008c09c85fb0a1a0fac4468c09083619dc0ba91750a8e251c04e417580e6008c114409d8d8e0274371413980e6008c27f867f01ee04e43b881750bee26f426f807309c2120c011818716a22a141d283e70dae0efca11818d0659061e1fc940e82eb01cc011830f150a29ea09cc0f700e6008c81e867f0a960e140ba85f70a0e1f2c465833f067204e41d8824104fe061c2b3856107c2091c26f83ac87c301cc21a8bba830f17ac03993ed03e22a141f0818682eb05d42714187830e032a283c0f700e6008c4bf84e512864e941d689ab0a0e0f6ca0b8bd2870b03dc33f80730046211c4a3830f0f962d441d283848a9703dc03980230cfe17fc2a58847061e1aaa2e2c55d0b370cd486545738aba0cd484e456585aa0b2227fc067052d13be5b58eda89c703dc33f83850f9513560118263102e2f52255d3ab078d11c671485f31bbd11be19a877311120f8a222d34f13460fb2200c72f09dd05d60398a63128e05d4200442580e60ff461687b109c2137c2248483150a25c2200c4ab19560f5c1ed8c9112c6113422885730b760a8a1eec21f143905d61ee817487c71cc466943dd8bd601cc011806908f22174213856517a612cc23b84ff07ce100457180f082eb19c4039806908f221d428381750abe138c212859b25d50c3e01184708283090c2e44073888a01ca04ec3a10e9501ce0398e7d00e60274769846f013a01cc33f80f7137a1dc41678bef09ae022418781410f02363a0a0c46f0c8e0502187c46f01ee19fc3b889bd07c61b5c1ee8867061d0f7623780f7013a19fc3b889bd17de022416b83dd00e61a8c07b867f1ebe3e2417384d487c71a8c23780f7013a19fc4de82d707ba0f8a237c44500e63c9c22280f708de01340a0807303da12ae4a384e5274a216427f850707b622ec123446f80e61114793844500e63d7c03985ff128e07b21f2d34f28961d12128c3351e5d023e19a92e6810b0cd429a4075a8820ed43f9912280e719fc2648075010a03dc33f8409011e02743b889bd0c660b5c044871f0ca209440a0864b07ba0c2417383df08be422c12b87d70fa61e44830884f015a04bc55f800d00e634d21efc00d002234ba1eec5ff00521ccc48282f7121d094604789bd05ae102404e80f70c8e09442e2840907be023a184c0111bd109468ac84aa811f01d404284a70d6629b2042c0f70cfe02142fb894b0ee2137c2378879150a0f92042c08f0b5a021209cc30902710216042840904a219fc477808f028203dc2f483dd03e21a842c6913f0ba21f2c8c9838500c611444f943858ef60e1418483a906891f2e07b867f10890f9635081f10b1a021407b867f14f60f9400183bf016e2cd2227c0151d4d0f7622783dd1401113e28384ff081219fc04781410bd203dc14b88a90f96113ca1a477b859213cc2e1c2e107420d12128c8ef011e)))) (q (q (ReplayFast.packedGroup 6 0x116c0bb86371d4a128c6b0476d8ed6116c582817710a23a9a3b5c7ab005e04ac39cc0f727250abe035876923a20aba2afc0630abd15f60068d408abf252c2288235097a464c04d44ad801a355a157c06b094e110c157857d12da12b42af80b68c6f2b6c4688be68c6348bc3188be68b8f04ac017806b0792155614b898485eb03d445441b387620bbc45a412b9e7204ac003802f0792155421a81b3050e258c2e38f251ca6212c0b686ad11b6090c77f90f522ce127c82c8a6b09da13ec17a93e31e69171e4b184f721f20f34405880d1ca2441c84986ad0d0a090c87a8f2e836710d42aa80f3000e00bc2e38f2508b62ce43eb86371dfe1ce479a81b322ce184c3f741b388262f9c40e8011001a40dc6ee8d59079e0fbc0d9473983c6496461e46379e4a09ac8b890f51e6a459c27d905a8b8f10d42aa80f3000e00bc1e484f70b8e0f340eb45c789ee0f24135917121ea25742909167093e2bdc85786370183114c5cb82f50181155607992a5086a3a6c22d8aa1103a40dc20783cf00220fbc5008dbe836706841e2412b9e6204ac0178819011628844b182e3036613dc1e68be102da39420d9ca2101160b8c40c85c70aaa0c0474d8e371d2a06cc550455592c615545d88aa11e0a06cc72c45559ca23bf42aa8f2c8b8f28841a189a7163a2562095c12b1e61078e27d82e713ca20220bbca57005d04ae09584f7079a1eac4bb812b005e05dc8b8898e82ef04ac4bb802f272625748b3876a825725dc0958ea71d36116c2ab8900825705dc01789770b8e0f241808191065e459c095800300ce258c0eb83cd15261db2095c30103220cbc1ba909b208e258c3d58aa10eda207482d816b206e13b41e7812b07de4a5c1e241778b8e25dc01788fd1286426c0bb89ab12c6092439c8f2d1e8e3c1472c8de30aae095c06981e320d91ce64b184f50e720f4c48a880b1e0e379488389ca935700bc823894380ce250a48ac4f5140e24522e3c977005e0f242e385fd0421171e47e80250012019c03191670ed6171c4d1c0111bc5263e4b191671989262e0058dda91e302f477f47ef817a23c2124c451140208d412487ef077125de4bb802e930b2b043f58369096a1242118c231284925de03586150a0d258e22d84631ca125767a3936b1e59171e2e384f510824dd472849599d4a4dd474d495188b6103a3b5c76b0e71171e72c88e91e5908c622182af046215f494f85c69287250c7a38f2d1cb2116c4a6cc7d128f135c090494389ea1ce49ba8f2f122b1d2c77e48fd9d3a3a947538a071d351ce639c8e5091f7116c51648f1a2963bfa2f1c5e315162044511405b8e62157402d40ad85fa20d432684ed0159233688d909c9197009417e8183106a2c5409388c78a02051a45dc01b13c522d660792409083118c56d43158c0e1dfa0bbcd591082358a099c4ed003e0bf441a831502ee04cc02081d31cca14a40e783250bda13cc11248a980d2411243fc00d038100be0178f388eaf15643ab44fd89ee155c5204425801607021b1d04115c100c647785dc805f3c3c01880f700621094017867f06c6015e477889c805f00c401787bb00362ea43b4842508b623bc27e83c90b6618cc4548287030601b402b887f1d4a3964129924d02da143c5179159050521fe0c1845b10fe45641418e55119a3a7a454c5b30c66137c4779041080622a401b84ed204a40dca028dde915321fc7a3850f0aba1aaa43fc87f09f6060243fc6871e7d1eee477867f14760bf427982e107420ec48b780b3050502b619780ae805f00c427e867f1e4e116c1b1802f1aa200345f389350aba3c1a017c45b0b66028c3dd887f09da07c42a68413103a209481b90bd079e1dcc2538a430e02094c05686ad005e350243fd0251016441c40f8ad9094e290c380825317fe02ba3ddc67f1476009417e92970c9a13cc096832f05c213b445090252782202c12187e104051d5622d8413103a409c47889b90f75128e9fd84a317cd10be2848246806310940188f3108b62a8440e903721f204f60798e9e8063109427e8031027a3cc220fc16b09da20d209ec45b027a2a842ac881d104240dc3df90f9085e19e43aa8e9503220cbc20f8e4b15f642746ea442f88b62ec42ac8f050eaa23c433e850e827b116c00d813d15422ec440e903721f2278c752413d85fa006c4f18aa1103a40dc22d8bb10ab2416c1e784ed07de20d418a83c3078a05ac09e898f0eda516c197850f085e41c49204739940e396a018c0311e61016e19a87388063109422d887f00b62a842ac840f103a416c81b902709ee0f3c6a080311d29016e22d8aa10ab22ec4207881d20b640dc81384ed079e016c454867903221d54197841f1c9522a67828d61006300c4a01405b803e2bec02d8301032204c4197816b0ed9016e02d8d6090ff109443f855920b613dc74f487f88b627c443f8aa10ab22ec44108e5921263434090487f93e2116c57d8559176235844228de290b30a44936442589fa3c9a128c24f0016109429a867d04a1213e22d884686e7002c1b9421788a2018406f890b042d212e88390bd1016207457c484792ba2b5c878484580162f9a420cd57140e3582419c3c515ce2cc240bc83311351fd600589c88fe741046b147bb849e06e23bdc77b05991eae1e481d68f1b1e346b047919ab21e3600680848e97118c12b8b948e8b) (q (ReplayFast.packedGroup 6 0x19c47a342f1835e019c01180f30a32426c1788d6316d24b448de85eb0bda24ca271c11922ce019c79784e31d3618e479686718bf6285a31cc2e70b8313e442a868489c7008c0798afb0a32426c2538ddb1e5a355c0ad8b69106e22243e491bd11364b0c9ac87bf09da135c795871502a619cc34c816b157a04a2259c82b018e1dac780411982ee1e9a063c1191e1a3cdc4158335018e394c129933b0fbe1f8c85e884d02ca12cc79a85fb0a323a743c8878f0d5912ce129873114ce1bc431c86711e49031e08c8f0d1e6e20ac0638eff049e28a43f290610f2205dc792906b1251031e0118f371e1a0cd42ff851d088a3cd439880c7093e459c359934716b2090c5aa834507564752063c5ff004611e49cb817712aa21d462280c7041703cc67b41199056046410584e31e2a393477c855b0b8212cc78545c18eba29dc74b85191e2512ce25984af125a2b82271c119041620ac2e08f3f0ab6138a2e0cf071c960cd42ad8253268e1bac78285191d29082e08c882b041617042ebca4d10fe354a2e0c40922ce008c2e08f3f0bae17ec5a092d107fa4344514883d0ee5175e42188928b83008c79f85c10bf614649688e9521a228a22e0c33510863a5478280f315f62ed44668dd484170464415820b03d63c2a105c82b0bae04342e0820b0bf6106c187878d1dfa023c00686931aad1e3601187fe8417224c127820b1e5a05dc3c648939e0a204e2ad82c48baf20ac01185d70bf6106c18785191d361ffe23c806902ee255407845d7905617042eb88a90ffe204c0798afb02ee224a409c8131e5922a6752855b1025224e253808e8fff07ac8b345d783d63bf22e0c1eb1e5d09fe2f08f04841713e43ff4119905617fc014820b081204648b3827f25a21dcc52684ae84ff00a42ff827f0a3a4b4486885c10bae3d1a2e0c2c509f21fdc72d44b188be13e4249413984a604e208cc20b081220ac8b381191e2a12c4984851d0d663c4c25785e0896300a42ff89e31e261774339873305c60bf499884f91d2d04662049167105609fc08684b1000e135408c851d005217fc7a392d10d6643449a191d4823300a42ff84f9058a2d0442f83ef105e1acc08c8d62896310248b380290bfe278c96887c30962143c84e90691bc512c627c885f21260b1464286b31ac50b1619a925c84ff0b140798ea70a3a0cd413f831e858b00a44f182c51d4e3a9419a827e858b00a42ff92d121a22d0417e89b3076a1ccc12189570bde19cc10181ff065e087c63482c4841720ac2e0820b1ca23cbc785916704a60cd440386eb268e1cbc74d93d91e59082e4158a090b8220ac01485ff13c622a4222817d04163c547268f131d2e1cc427c855b02da29fc2588a86841720ac2e088a90052278c05180290bfe2554088820b118a152c27c8893188123167538e37066a2682454c5ff05fa26cc8918b5528660b1242ec0290bfe0bf403a89b28b8320ac42e85c11e5e3c2c8b3937f066a147492e8f2c8b8303cc01485ff10ea11e428e93d70b8221ae23c817712aa031a42ec02913c64e5c7978f0b1e5a459c19a8731100e497412189b31d3521569658a5c89972bcc0198723065e135c5d784cb0f71212e00d94249087155c271482b81463c6a060c0c10925202622081f887ab0f5479347efa30e0f1a1a0c0290bfe0d0415690168f9718441eac0290bfe0f5422080710dce020c911820688d301ac1ec84690bfe0ff45fb876889671dcc41b84b28f8f1b8c72d8c131e5d0206006815b01a6427497080808f4f019c30a847910ba486c42193c312ea0efc85189688edb427488d8bb48ed717fc460470d9a824d346b04637805217fc72d8f2f1ac625541de83d91bca16ce121845306e512be0068d52855f155c1d3420b841600a40f1417787fa1a4c616821302ed082e253895503c700346aa41778bd6082a089c07d160627dc4bf8c711032184c1cf83ab118a0d9414289a70569028e79c8047855e078c09580f7005e028c023861300fa27dc31b870d18e20bec1d582851189011e0bb812b055e03dc05183c903c6102414385b308b600bc3b58633095e060c08981490aba1a1c40e882109da40dc3d390270f7e05941e783ef089e1db45d682e30f961f1c3ae81b703a6004402e80471b5d1f1e3e38e4a8f9738dc8458e948edb15743e5832f176a3964752875d1e09113e380883d0eba15f2089c45b1cb6113c783816d04ae236c4a4886b220e044c4059024895f1dac0bb812b055e03dc05183c9005e12bc3b68687030213ec07e476d8dc600449c88de48ed704ac0f1867f005e0f2428884a30c020de22e3c701107a29dc05442f18dc600444fd8de4855f0f240eb812b02ee03dc01782af1e4d078e0bb812b005e171c22d80f7272611840339047103220f42be86e303c61a1c27680a9175a0bc441546e3801a358a2e3c02f025603dc23084ad0622129a0d9c3a1036505de09580f702ee24d42e34637805e04ac03e89f7063603dc581897f0c26269c1cd83ab05c1171e09580f7005e05dc1e481d7103228844b18343134e2c743714177909e0f240eb812b079205dc257c0f7117612ba0bbc1770c6e171c4b186e39e5a2c1474d4637825614440bb84a30b8e3cbc77e8e511e5a1b8c8638854894703dc33f8a3b05fa19342799125162a23bc17041778eda1dac095802f00ce03dc81f85b309ae) (ReplayFast.packedGroup 6 0x4b74277424b809e14c42ff8021008e3c447a193971e52155c19a92d10f8642748348de0832b08843ee8348809f013c0ca8f7c84373ec47618e03216e2f8c6bc4195a3a2013c78d819526be04745218e06832b3f14027c02113c6013a064ca431b8d013e0278f9323a2013c0648fd3043606547fb90410aba047470e4195a37e06542ae83350bf200548638be70fca221c58b419585c6065417e8ee28437086c7fb855d208208c409f811d1c4508c608e8e1e84373fdc2ae821b1ff6366422d800f17cd086e2ae813f023a290c70f413f88b6016a099d0c70fca290c49382211c2103268e891671e6e0cd4010800900c2432c6ee404fa3a2013c0648f8904963e7a064c04f23a204ac78591bf05fa3a5c9b28363095d013e8e8849f043604cc13c85f9237e0bf417b852101922f8c094804f027e156400a811d26ca374209fcb6f1ded013e8df82f705fa2ccc13c8bb104a2114c540804f0b9e4fd4065412993fa07b2064d1bf05fa2ccc17b85f904f2008409f82310ab214840e982e304a204a413084f7002a047406480611ba10986627856308a61002094cdab02523bda128c55905c618bc27a8bb115d6217c57b899108a61164417883110ca1f8435886af0be61cbc3a883810a6e0c6432c86d90e6e21c443e8347113228dc39a828b124d08c600a85f91fc6156c0a2c70f028904ce8e8821b026608c42ac8251201e098408e90411c61098619a855908b605249b58493104213b43df81571dd205ac17e922884a313d45d8885f08a6116c41887e120121aa44938243044241e4713423184623fbc2ad811d20823862118cfe30ab60cd49b18fdc826708c41258da10ab2003c207876326ca46f422d83cb0f0a04cc777424b8ab213d41a84231802a08c47f7855b023a290c70c42318a8e3f8a10dd1d1004204ac8b382790bf246fc17182fd05ee082410d8be304624aec27e90930f923792118c9fd0301086e81e84a712fa152a104cf2f1d360cd40948d5721962f8c6ed41c389f62c14608930c832b400c6778d9a81932f9c1a88453079613d40648d4f02fb034401f414593fa2aba094c4f70b09047611089648233181c28340eb8bb2177c27540e789ee44c2066c5250c51031e2b880690ba211f486d4091a32e4fb2023c62f0122011c058c0731e3502a607b8c8d131a4fb204bc32303ea092c17082ad13f1025603981d681233cc4317882b012229340588f26812318bc4158091015202c406380950cfa3c9c2ac8097094e1c040318c030cba05b4079857c812b184c33e8343043602543cb824322923cf43ea8e9e818f0244054862f105602c40738a4d018e18bc04880a90162184c33e882b019a451c41e40cd8ab249cc06640e79dfa03662ff92f8819b392c72885ff0a3a208c2ac8e590bc238da063c62f012202a405886130cfa0d0c415821b041e3a543cb8efd0ab2293441e827e816318bc04880a90cfa0d0c41592fb144211d447a801907e205140b78005053a4a84259854d27ed02a6063862f0162459c0548119105629340d78f3f012e171c28c844e818f3c9c058c09100d6185431781191056084c058801d07fa255429780d9144a0f12058c62f105628243178091015206bc08c80c7094e02c2063c06b0c2a08c2058c62f10560244058867915d902c631781190ece1ef43c590c7110e20ac04886150b1208242f68765065e02c46ef909d0102156c6b140b19cb60fa443140a98c5e05f44158a4d0c5e05f4204811910561f1c05880f3038220f4380857d0a3a117c24984f9015102c6317817d081204648b38091105602c441e84a70052076a058ca2b1826392a048cf310c5e20ac0488a4d0161024679880910162025c0068d5a816303ac79340978ee620941998e54812318bc41580910cea031a048cf3101d618bc4158097038602441288c2d09ae293477e8e9b032a3cb204bcf311e1e18bc41582610bd6031c0588a011336018422883fb07b60f1c27585990e4e025c25c8624816318bc02380eb038609845518091094e070477e8e9b049e27fa053c5d10bbe147c5dd40919e6218bc41580f3018e03ac33e82610bd6029c81f83fd0f6230b42ca80b111fe120c4b88515019a175404884030d2e04748c740b1804645040738505016204a2053c62f105603ac01180f3207a070c05382518bae3c2a053c62f018e03ac07984a704a219f440091ab014e2272128cefd1aae09446ed42618c5e2c0406341c38c5e031c33e81c3105503ae317882b018e0fc41098a950032098477c82811baa056c2bb8675141237540088e4b04a618bc33e8d5101d6034c4d088bd065e167ca1f82cc84c318bc41587cb018d05f608c80c710560bbc130849f22ce394477e85ff0052147479684450e620bc474d817d02da2a1a178c0290bfe03cc17e87330bde0f52130c82b018e0464177861500d60bc42ad84b3000a00a400e8469046308c422182608967255423485ff041111a67258dd509163a52178c0c71056009c07989550ab608242f685ff0eca375419790ca85df3c1c79785ff005211a431b4119896620ac063811922ce127c27182f105de19c4526887f0e190bbe01182f100ce03cc57d851921361a642f585ed24f2086c197833d0e8e1aac3988a1502b6377a10dc0f300ce087410d82cd059609bc17780428d33129c1d342f180ce008c1788ea70326))) (q (ReplayFast.packedGroup 6 0xd1e3b18767206e207c57c434188ba28b205bc0b716ae27ca191c97b1fc90c662fc860d0be10c1e4dd84cc852b17ac14a427d84fa5092178cfd51ffa0bb622e8b9a85a3157484e42c58be63a2c4958e80855f1dcc4088853055d0af60e8882d0ff6051c2e7853f13ad0ad62318372855f21047f342ad9e520abc7a1405380a62ada151c0290bfe0a8a0f7c5ff068207ba151c3bd0b660f620f7c607088201c4471868f131105c6302845f04a618ec10f8c2502e21f7c216884d03de4d6a069cb65155100fe069803e80eb00a42ff807522510a86023883a84fb001c40d844304fa10a2140c98b1aad09ae2ac82d084c3005449a423f80e63df2118c073170108662f9892b2009083e2f9900c830b157413040978bf22672027c04f026e025a0b4c0471e7103260238f28812f013c064809682772aa478d41198026003c69340c984d6019c87a4097823204ec0648169012e2a6402780790c0a19f42f88af300661c8c19c82b70d36150c37083b1186e266c1204097827603240278097153105a602780690c0a10d455c844102e624e404287290dfa455c5c382ed05c1058e00a8a3082c305a40b081630e2104ee027813b030a083c89580791f86086427c8907155207e42168b3f1f5508660798ec6841f013c89581850276013c04b8aa8830b061409d804f00f203cc0c683071dd1063627a801513910616027912b0276013c0c2802113c6025c07e809709ea17cc0f683cd2009025e302802113c6456433e82a100661c8c1d58baf0d360ad421e80970a51061601089e3009e2ae407e84f50be6290c89a8e290fea367a09dc04f0276011c8958f1c82af011c78e413b814604662fc8b01009d039e09d8f0881c3181433780330e4602342ea4085869a0634471404f810a1dac042804f01e609ac0038021076617ac107821921f60cf415e928f279207940c28bdd07860f1c0708930810b02147c98085009e046407385310d6617fc003802101e6147426a91d5048609d41058ff7066a1aa43f287c120c208c42ae85c9125205540ab8453085a05640b58c450dce0f1c15183fb0a3e260404d8673181e451c30c823f0ea6196a118cc151b0d082e0238f328233013c19180850232082c7cc8f7b1f2a3e1c4cf8149a0fa0522105c08501920464027820b04623edc7d4935f002a0474702845108de3eec2fe8679050108c60798021046217f417f81d1048609e635486fb0fc908c600a82791faa4b947fd855d0ee613ec118881105d60f4213cc015066a09e437d87730fca20444128b63029238447ec89b5140109e6595813f1dc1082e7de8fdb01823ff2099c55d125210b415640c1802a213a042c0c10bfe230402780c101ce1acc29885ff000e008410580f30a3a13548ea82430266021496890d10d520bbc6b84085802a02147c441338ab6011c0998f108417013c06080e70a621acc7f1814505de368a0a2c0471e85039e2ff830f004211e443a886b188a1adc10540c18232013c24f80f3000e039c3b0826b22e214840a2935f1f8a3b1c13c8fbf1f8613e439880c084f307dc7d68fb124ba0cbc9b6821c828b013c08c80e70ec220ac8b880f30632051427e917101e609e45038ee884f31d847724145828a086e27b82098ab60d420a2c55b0ec23b5476c82f126c5039e02783230232039c0a2935f0042082410d82790bfa0bfc0e882431efa1aa440387e50e5e425c50893e284f33efc7be82c51f85086e027882b26be03cc75a811d1b8a0d1c08e8dc5066a3b249bd8bb5110e222422887c121a20ab2104c0e71f890516027811901ce4d7c0798f171f663de408e814504f246fc17182f705fe086a0a2c11901ce3c5c027935f1f663de408e8e0326fa3eb416283471f61039e18c8145165a155c08c804f093e03cc41591bf05c60af417f852101ce4c24752833516922d2a0a2c3190232013c079855b04120d242fc801502890d2618c855b041200543878319009e04642ad820901e63adc76a8335023a4d8c6e38ed9068f17f433c845105010826027811901e63c2c4158279237e0b8c17b820886330d1c0278119063203cc00a93651dd50d1e027882b064717e48df82c10fa10c660798f2f1db60c1e00a8b2285e30cbc9c0429ba1a61042073c4f70926039c0b5829a85df003c0e042ad800e0cd449389df02a90a06010944705fe0c1c0e7832b15a2242c0fa427f913646d44934119809e001c08c426192f223b2099c6a9100e4344968813284970cd420641339e5a1cc479440c982563c62027d39301923e4c027853101923fc40278531272e0324023849f002a00842ff89e3088a04cc125855d023a09845218e2284c3157419a873100b64d1c2298635048631145cf895717a9092e1258ee314861acc7128d9b0442056c2f98b4d116e40043f282cf0ce622bc100424b8bfe26cc17e8ac904c622d48ec4133a72e04cc7ed40c9809e4e5c01085ff0a62092c06482610042156400a85ff074d09864f18f8b1f1e3e442f98f8d0ce61ccc17182fd0b823ada064c015004214c42ff80c904a315641d340c98042278c1e482510ab6047413080c9168a0b145a94261866a156c01089e30bfe26cc17e8ac90486098c45a86a90fc617cc0b28feb176a3f92128c02113c63fbc1308edb09f2290c359825084c317fc4d982fd1592098c45a85f31fd9094670d8d9111ba) (q (ReplayFast.packedGroup 6 0x3dc039845f058a004c007836315aa0cbc32682ff1c1a4e446c1436381ee01cc7e888bb1b090b1607b807307fe49cc7e8854d14aa17f417f8a1903e20c5c9fe4231815606f4039811508120a1c0c1816d0d460f9411880731f7d08c622f8a730e6201cc7e241bd846202aa0a7c25308be053c33f845f04a621cc0de854d065e49ea08ac2c5022a02ac0398fab01560d8c05580731d8e0e5607b87bb11950b1608a80ab01ee060c1ca86a314aa0b1439d85e4872b03dc039834111d63b0c08cc7bb05fa20d458a88c727e1045605580f700e604541ca81191f6229546738ba90bfa0bfc1c1ca1907031c1c19382e0823302ac07b8073070208fc1c1801307d622ec188811887d701cc1888e0c870303dc039875b12e601ac2a6832f07010e560558115072a0e6e0398faa872b0d8c35183e500e6060c1cd801302da0fac20f8335072a094c3988a3914c226a4893441f80e60c4470743eb80e60c446f9439b847e0e0e03990c70fca0e0c1109203124e3f2a1c1c07307060e561888e088707431c3f292db2676114c5718e0e86c701ac1b14381a59a004c00787690622349a1b1c0730aa9045607b807311d61ddc08a434181ee01f43f483430c260e6c0e388b0866f17f497c431993e2269c9538ebc858b0b142ff80291046278c76c42c59d8627c47d842bd8ce6443a108c3350925079633c85fd221d02ae00a80aa825319cc54c40d38bf227f40b840ab815604a405580d303ca084474082bd058a3e4c7f88acd1dba08ce1298463163a0cbc0de841f015d08460558e81015607940698ff1029a3e4a0f2c0ab01a60f241088aad03ca3a0c11989671d0e39ec741845b1d0a0f24143849f27f21a1c5bf84ed09f6107441a8e4083cb0f241088aad03ca0af67f88fd307fe3fda0f2c343163a079476e42339cf6116c1e48343163a08447208b051d0907be17e802501e60af20f2c4a109f63fd2055c0d3015617e44bd89fd0cf22aac07e4195803640b49c7826d0c1e0bdc0f28337046502ae055801b01a607bc18c83410d4617f433c89f105fe511c56e81d1039e090c14181d3072a0e1c80c9177058e0b3c34a83c7078a0fbc22892b70fb606546d6434186320dcc1e483311d1a2ec473e431980360c642fe82ff288e0744141839527c613b44e4431986e62aac4748fe083df034c1e48211155a07bc18c83631d190c661a184b083df1dcc4748380815702ac0f7867912f507be055834101a602ac18c85f913fa03f44bd867d0bf227f40f681fb03dd0d062fc8174863305ac1e4912b02e311041e383c3180233044af416b8ce60c62055c0ab01a605c40b5834113e2390c27b84cc868305ac4f883c900f20cc45a18ed306823baa0b5c5fd271a05aa0b8c0ab01a60e0c1f58e8d1f3e03f48038fe102e20d0480743eb89ea13321c1c37301a505ae1f58607088202142f887f90ce62352055c0d30792084406983c9015644ac23b84130a4205ac23b912b0ee620dc26a8685201d05ae23b912b0bf205d427a826d070648bc4be8adb0ab6114c76d887b02da427c24140ab81a62ab425984b91d1a09246d083c9094213b426a883502d638ac80389ad0155135627b8ee88973034c25c836386c639f2266c3c906622b6a25cc4f5094112ce1a18b1d09660f247748331168512ce1a184f5094212c65798b08894321049178fdc892713e49a942118bfa4efc97c82108907215c519439793fa367a088c51d22560e5a069c01501a60444739441380d6104a088c0d3022217fc0bac9fd161104e674781751cf90446069851d027211d40888e8108ea390c03a82e30a3a3a3485b8d3e822300a42ff811107fa12844aa8a50827317fc0498b0881a7034c09c85f908fb27f45544477804a0bf481644138c1e141a069c13901a604a62fc89fd1531034e06981750251092e4fe85dc825304e42fc82230251034e09c85f901a607be4fe820e827304e4069824b0bfa07bc1088fb513e2104c7d583311459104e7c28fcb1f664ba4767424b83de04e40698aa91f8a3ed47e18fbf1f560cc43398557082617844108ec702ca0f8c079864683df04e40698aad1f8a3df44c1824b1c0d04e628e81ef01a611dc09c8ff502721acc7e98ff71fe2364c7c9894111ad04e609c8fe1200e4c7c807413988ea1acc03a82e302723f74772900908f3155c2f0413988d23b4c77581391d7511de23b85ff01262a6223bc5ff08ee024c07e447784ba07bc2ff80d3012617cc0f6820f030212c4802425d805217fc4d980f305fa097441683b50d66293a0f7c0d303dd11d62ff869310b911be01485ff01e611ae17e82bc81a711ac5cc80d288d711ac09b846f08ea3eac0b88fbe88eb04dc554446f955227547be446ba25620243e58aa888d313e4988408591c612d4042445989ca0482227c45d129910f67858f151e1a276474b4401802237921f8c0111bb50f6e22e83da87d33d1c75284f709250f6e27a894721610f6627b8684877b02941de43d5904a24a21e5c4f709ea3b621dec3cb07790f463bb8b088797300422083c708ee11aa1dec8eb052e110404283c70b2e1cb44af83ab0f290c1e0f683071fb90ece03182350c12247c31443738ee620dc36f860706e50e063048aad1fa607b456292b11fc10dce22083ef078e43c426b893e86c73a3c7408a071d110d4622e86308693386470a893d1c35) (ReplayFast.packedGroup 6 0x1d4095815680eb01dc02a85fd277e092c055807700aa19e495382ff0bfa01d40029447039e07448749103048609dc32491670d924f8c29e832b09da1b0c1128c0f14960cbc1af82030d3e1f9426b87c1212e4c9425f92a480ef02ac03980c1105501d617f867909e60b349df92a70bfa0d141d083a304ee248465140558156395402a80ab1e610156055807700aa3c8403a85f901063cb422e912b1e8e0fa401282fd08ee07440a08f128107015405580771e4201d4306912b1e8e104c789850f122e3a94012827d0a95015603b80750bf202ac041912b013a006c05780ad01e60bf422b8433039e074445a8054815f006c2fc816b030203cc17e81cf03a2015602a882c813b02ac03a8077010644ac2fc809d015a03cc01282fd0866073c0e881f5065220b2056ce991d4e07ec74d408380ee01d4055810d010602b40ca80d3015e1d5c21e82111e5d034e0558549015f3c241088f22815b020c03b810d0a4202ac2d880750bf202b48b3849f02da29e40bd83a107460bdc05740ad810601dc04ec0d300e9020e895807480ef02ac79880770d6601d401485f90156020c752831f08d5020e0558075044601dc796855902223c4c2fc80290106143c04e4083973201d203bc0750d6602ac11180290bf211bc03b8e9b0afa094203bc11100ee12bc1088b990dc501de11185e12256459a03ac0ab00ea011c72b4075815620ac359807703ee02ac23a807505c602b402382a1010502b6023820b1d4213e47a04083a6223a8203bc0ab014601dc359815680ef02ac0518157010602ac03b80ad0dce114c67d883501b23c347858f130d7a3a5a06cc5ff06f102b605584ed015a3c3478887f71e1502b601485ff01560364023820b05420ab203bc0290bfe020c055895503de02b478680771e2601d474b82e308d102b62ff910e810702ac05180830d663c6a041c6730cfa02ac05180ad22ce020c78c8f211e3a3c8c78f8f1720da117c3988c7d10421a2c0b286ee8107044c33e80ad093e02ac8b386730bda00a422286e7010633ec36e8835030205b45438a8301fa1a9453c41138156028c78d8673242619f49a784ed015a127c0559167022644a403a91df04ba03f408a816d030104565438a490d4e2a0a089c0290ce617b417182fd0582060408981db0bb9044e988816d0caa0a0408d87ad25a102b605580a31e3617b405580ad03de0b8c023820b1aba3a8485b8f40815b02ac014895500ea011c6f082a31ab902ae08980ad015617f40ba40ab822617f417f80ab0cfe193408a8b7314aa339c1c08ba8822702ac0608183022a0fac0b1811303ee02b405583951c8e391471f813f1c91058e05680ab07d6060c73e85f311de3a4c0b18e90822b02ac05689b6822702b41f58e6b015a02ac07b84a30226045458441138cfe25ec07b8112830702ac056811980e639ca08ac073046502b605680ab018319fc4bd40af84ee072a056c0c1022a02ac05689c105fe0a1c32684ed065e04640578ee4823302ac05682ff14aa03dc2fe8ba919ce2704060811503ca04641c1414f870e230c1a2411981ee0c6419b8260815b02ac0c180c1022a03dc08c828f029e02b42518ed50be622e477640ad815a03dc03985f3043208ce18b85232749086677a87451de5053e08a828f023202ac060821901ee45643db82330be6005407b814f10821f6476b428f823202ac08a82c50cfe03dc8ac856b0c2245343db871309da0cbc0578218823302ac0c180c1022a03dc1f58119051e128c7788ed50aba416427685f3274a3bb2147c0ab022a030425180f7002a210427693a50301046614780f70682046475e428f81ee0d0408c826184c23ada060c0150156045414780c1050e13b425082ff0c9a295439d80f7117617f467381f70bca28641a28327135d0a3e1f580c1022a02ac14784ed09f607c42a682af1fce005496042af82da118c1298873222e23741758e18851f04541f580c101560054147867f245e223c1f78cab0be60c8a147c46304a6286ca45428785fe19340f8828f27c503060558287018203dc45d82ff022a19fc5d684ed055e0ffc7c58d73001e0d42157c50905fe193407b8a55134e11ec3bb85e6850f02ac06081e594aa17f417f80f70e76179450c832703ca193445d8ce7135e0d12060c0ab00e60fac1438307022a060c1578fa501823e3a157c341055e13b435081f10a9a00541f2816d0ee64b34412832f0c8a1b5c20f82ed1fce118c53986e914e1107e7f7927320250abe00a82ae860f0454055807309f60c1c204845d10a60a1c40687a9083e0f9427d810d00e6060c0b6925f14e629a417186a70a4628d453793ed0d2a16d220fc073050e13ec08680f722b2126c3db816d24be29cc53482e30d4e28d45898a6e860f02ac1f58115002a0c1a1ffc01510810fae055836391d60b1633f8231852e06f63038441078e262425a8908822b02ac08a85f900e611f208ac0ab037a08c408a80f700e6128c1f58ecc822b02ac0398fbf022a1024055845f037a1a8c1f2823100e60a1c07b84a31d9e1cc42ae8b7f0a4617cc9d28eca8463045405581bd04620b1407b807306c63f2c7e48f7f11761d240078d7e86c705b4039845f07fe003c1b1855d15aa21cc19788051f050ffe22f92db07fe3e12162c0f700e60b147e483eb94aa2ea42fe82ff14321c1c9fe8bac858b))))) (q (q (q (ReplayFast.packedGroup 6 0x440e043ff83ea38aa1f8c3f11c410f5603e83d51c390fce7f791011fd10d5e26e835724d9057e008815e830b0cd43f0881f110606121f8c5c520010f5600887670f7a15cc7fb437980220eec6c987a106df04d40ad810486d73bb48808ef28627070481883df09ea440432542ed9c22386c70b8d290ab6034a172c55701a50abe6958d111c4506f623983fe80fb0abc03e89bd059e19fc07b877109ae01cc5858e0682bb157419a87b880fb26f416982d70cfe05740de8343037601f20dec15d137a0b3c33f80f70ee2135c03981af228609143008b0b037909164de82d305ae19fc07b877109be138441f82250a4a05448a9844905d906f60ae82af11d606f46fc8db900ea384a0dec605137a0b4c16b867f01ee1dc426f84e1037a19942248473019a244c1f841bd81ee091c1d288a5090e1cfc2c183ff0449057e0068d2882bb19fc55981bd02ba26f416982d7156619fc117860906f21b446348151183a190c112833d11a505764de82cf0cfe03dc3b884d715660abc1b58413055e0dac559867f01ee1dc426b89bd059e10bc2ae86d705a60b5c26f84e100e62c2c6fe8bfb17f20cd403a824b1b7a38bc3e891011c660f54052824707e6229420f842d077e0c1c4948313043e20744108825044a06a481387bf02ca43441b781d302aa1bcc35481b702be0574390824505ca1ff220fc01707860cb4a1183ef043e149430b892701961f7c02890370f360ddc6e743d59a62107c5b4842d07a910be5858e1686d70dac4de82cf0cfe03dc3b884d716160abc716436b86d626f4167867f01ee1dc426b8b0b055e384c157867f01ee1dc426f84e1014a091c0168df9049601d445285a1137a19fc07b8771055e2fc45f68db91c4e44045ba842f05ce372c28582e327a510be19a842f218643440db8b7b124d10be2ae882510de22245cd89290de61154341871708721abc41384f110050dae4de82cf0cfe03dc3b884d7055e0dac5858e2c883f0f0c660942286d70abc4de82cf0cfe03dc3b884d71616384c5858df91a5a0cd40068b692122209410f836b1251104e5858e3487e71dc427083f30ef106ee1bc932911a61d7c0dd41f1844a1494a09410b8f92223c3d084ed020f056c35081f109ae153408589e921950416083868d02090ffe133893701950abe5fa82ae855b0ab42d643f1867e0b32191c34507520d1416b832281234a7c04842af855e16b213dc27b090e1d0c32c43eb941a20941d643e9802237da1c0c3e500223844712824b07010f960088e048757149c2ea4399802237ca1a4c6e500220d221cac0111c050e0e00883819c4624f470f437d802238221b5c42d06590d7e2208c010dbe0f1ca2b84ea86bb1dcc41288111f023e347d3893d165e3e8a1a0c55725850cde39f86b8864f181c22083b686470eac1ad9266863f0cf4459431998d20c5e3358c1d0bb250bc8f0430f88620b2a183c3350aba1e22176c42f006d0ba63eb8cb2858b14940d442c1a1864344981403f87de00fa157c1af055b114411e91a323a6454c0a881f28547018422589ce824304849ab84d71042424c52d428f836e06d4171824307310a1e0ea8d7c850350347e8427d8836008c2fd8503061e091a130d0692082101a12ec2c9283e0b2a12ac4fd1f41092e59c836a84673e246b884251bf108660d781d6840f002c59141f589ea40c20f7c4bb0c8107964bd93e4839701cc3d34195802a0fc201fc00b007d029e03980a68307181c27f417b809e3d9201dc00d007505b600a894482d700545704163953e22420abc07328910506336850c8257005c3ac411b9362015208aceff009f013c02a410d81960df2055c541040d020e1fe892e80ef395404180771e61020e05580550106043477d80471e06182c2fb918b1139043602a808301563bec78380471e06088c77e85f70d2620f4089408381563c6c0b4810d0222020a089c773104a20dc1f041118ce6219a086c5f70106315c1118077021a3cbc785824d22ce133c98a410d80ee088c8b385f7021a1a4c37184af049a4c5437590d10afa009c968410d8ee6153a041c0ab01063c6a06cd2f90bee05a2041c1691732020a069cb69106e4b0a041cf3f02d2020c08680d301b2177422883c709ae46b441887e12629043679f80ab0106034c0868111015b182405641118aae044479c869314ee2a8a088cf3908e2356c22f8844821b183c056808301a603662fb86930bb60702069c0ab1e35020e79380830183088c038895f0f2a02141d593a68163247c1b440ab80ee01540558eff017a3bfc1e481d71e6e117420480a3152e02c478693bf22ce3cd412a92c11d3a00440068ddd13f63562058c7e5262902ae05880ab07b63cf2057c011068d02ae03b80ab016202bc051860b255a02aa057c0af08ba1024060845d129a3d1a060d167215d02c61e48082815f10dc05140ab815601dc02a88f100aa02ac3d5845d014624f45d880fc815b018c22884bd046a0f1c04d862b0b320d7439640ab8156440405140ab80aa0f2403b81d701fa3cc40fd8f3e80ef01dc058409d8c1a0ba203bc077081201cc041c05503ad01de02a8077012a116433f80f70abe11c4008835080ef015403b809500ea03dc45c85dc80ef3bf407b88b9113901d622e80f70cfe178a02ac075015601dc02a86790a3a393c4bd80a280eb01dc02a851d0156) (q (ReplayFast.packedGroup 6 0x130c2ac8eb685f7031c17d85cd05a614945b3822502a2454c216807d0cea44041a9839905823e4c35183cf06ba1dcc26e8825083243047c442c1818e0e6488083530cea0e041af82c106464c043b98fc71f5a20dc3d74323872a003419142c181e6031c33a910107320b0498083b70ee620dc3d7900485830d4c1ef82c107ba19421afc0c716ce0bec2e682d3044a054429281a903a61814313867d06be0e641c091010cea10544008b5b05c6455c37b86cb09da27247df4415818e2d9c17d85cd05a608940a8852522a610b40d481d322020d4c33e914307be0b041279403104a1f4c3f08203065e455c360927d0a9a10440af439982060294219839905ae0d7c15982b703e21cf493e86cb22fe10521ccc1ad07321492219c10316ce0bec0f84381818e44041a9807d0cea1a8c372838126023fc220ccdfb1efe00443b98b0b102220dc167940906ea3af21e7c00d176d08ae16b822b25350ede6c58fe51daa21647d642fb867e0bec8ab43998cfa0cfc17d82c685f30cfc17c8876825721e4095432387aa004441b87af1a610c5e7c388011fa90aae0878d6f26023652137c767103e24a2063c26f05b616ac063427189ba205a137c0c704de089e304822f044e040c0d682d718d207c418b833d04e2234a137c0c7035e2a3a0a1c5df028503be0319155045a4bfc8e6804b0b3a0aac112833d282a09bc5ae80ef0bb2466a183c57509110abe8a0814681f348ac28d83c481db0abc6e440c7864603e408b80f911e603e4076807d018e440c111860d0dbe11041f783c709ae279c21184531efa227c87880111bfd07a60f4843b0732431a0f4cba31bfd03b61f980c781da4d1406340ed81f2031c03e829501da1a4c18340ed80ca110c03e90a3244e1504a0883b7079e218487191870bb22604479905d0921031e19180f900fa07a407680c687ff0f1c19684d7054b087c13f40c781f2031c08bc441010a0f1c9d4832c818f03e415280c722061b7c22083ef078e045c26b8fcf113e405208bcfc5201e0a9c71640c7818e0ffc20c811726023a2220cc011083236f4705814d1c5d106600884dd1c4e0b0441b889a87ff01f448340c780fa440c48380c7022e1dcc7398ac51d19031e00880c71b7a382c719824d08761f9435440c7802213747038e2b0dbe0fbc44f40c38c1a063c37688f70b1e030c06343dd902220dca0443d585820f7a1e7c41922fe0df63f783c286bf47cc67e4341886a00aa152c2a5064703e401582ed800e0c9a152c0f905da0a94424807d060f0194851821312b60a542219227230e21d498342ed81f201f40f482a501db007410983fd02ee30b447f8c1b0a8a079c07642a580fa3fdc07c807d0c0e1b7c22083ef078e0cb47da89e7043e108c22983cf10161f8449341e981f2030403e835f01f1043e00680111a55042671191011c3d040e16991ce81f3040c7c4810901f229342d68109020608ca07cc10301f23df2084c3f3020703e403e81af060e04240158673206a0b6c0d6821f054a07a408184330d36188c3d8810e82073ecc9af947904fe040c35d41e985b606b433983d507ba16b481a83d503d20b6c0d6821f03a600ac07982ed1d9e216c5b08fcb086e3f42176c2db035a149410f82ed28a60dc426b827e85db0b6c21b82fb0e3a0cbc84887b3049e0df2087c2db0646154a084c0f900fa043c079810905da14bc2bf8faa85db042418385ad1fc601f41ff82ec8213043c18380f9021216b403e80f30a5e15fc7e284311c0d092e3de87bf106220845be4109821e0c1c07c85ad0496112c0138153021234c42b988430f86233c6d2424b8b5a092c6c28fcf0ab2034a125c1531a4e36041a088310f7a15ca095c01d0d260ff461685f711fe26040958539091e0f9a087c5ad08720c1c03e843d0496007434983fd0f6230b42f585f711fe135c8a08c1b0e36079c08781e90d9a0e7c6248c37043e115613f8fe2849710f47f1815f1da6362419a824a887b10e41838a4d087a112e43f8da2888b20dc4128b7c887b054c0848d310022044a084c4dd0212283221cc5ad01f23eac07c8307083e381a219c32b20ce1c0ca2943dd8a261ec4616862326650f5681a82db035a0a940d781f306470e844a783230e390c1e2d6807d07aa3f4a125cc850ec642440dbc7a10f0a0f7207cc5ad01f1054e0068b6907d5040669e8afb1a9103e603e824b00561dd481a80f303a603e408081531f2237d475b855b00221c3a0a9c07d049600ac3ba903503a603e408080f302a6004403e824b00561dd481a81d301f2070408041539c0213f46e14101800e37dc7cc83e91f0e4a4c0ad87c90f6a157424588510f7e090c7348453181a054a07cc24b005603cc16d81ad043e03e481a81d3020206dc70d8dc70d8e249a080c07d036e384207cc24b00fa127c07c82db035a087c81a81d3005603cc0db89191ba6249c5c187e481f30b6c0d6821f206a074c03e81b71c4a157418394790d7610b407c810107861a444b741b78022501486390270fca4c140db424b84963e2403e824b1f2610be20f8df887e701f47c9424b80fa092c7e983f31c2e3fb41ffc15b0f92156c19a88e487e713747098011054e1f24980931d07e5092e1ea824b07fe10bc33c90fd1c5e4044218c5590b3510be20f81f51c650ffe1ff867921fa1ebc41b87730022389a1ffc3ff083f) (ReplayFast.packedGroup 6 0x44042f440518cf200d405b810500a22bec82080e521fa28041f7804d0cf2058c00a88011f5a3f2c0a98d7e82c7013433c8015256e200476a8ef102a63532072c67921fa28041f780150cf22bc40ea88010ec620a476f4051809a050433c81f700b2058c1ba83010322007c16c945f068a50cc3cd8389156a0ae40a3851700a2032c21b830680a3039402883ae82c7013433c805902da058c21b88011c123eb404e8fca82db013433c816d002a1dcc41b84371002066c76a83d91fd1066e5918ef1013a37320b6c04d0cf21a8c0fb80150ece1ef421b8801062e04242b98ffc8217103456f8b5a820f0164415893d020e042c59180591d363a9c0a98d4082171b8c2be84fd0959041e02c8f30820b016421b882a816f00d405b40d5801a356205bc1f700b2035402680b706ea06441ac85c2816f19e48808015016d035602c9101105502de4008a8d127601342f98eed202213f47f2403581ee1ddc01a4095939a221203fc2e7218e0ba40e1403580b200d400b904100fe013404a80b7020a03546ef410580b2013478d40d58cfe2d6c08581d307de1dc44b5863300b902de02c804d2082005c33f82e3146a13cc16782e111420c94201805d07de14ec1d2803727da13b426b8b0b111e376204ac059009a4104574407f80b219fc0fb816d05c6025403f409d8aba047204ac67f002a17cc3b884d70ece2d6c3f0819b033a249c209407f812a0164574403580b2027406a804d016e07bc53284a71e760164026882b0ece0eec3c58ddf1e361e84491810702b6042c2858501020a091c01a84490cca2a7403f41f180b23cf205bc04d016d035602c867f03ee05b417180d503e2299425388bf00b2129c04ac059035e0eec3df80951bbe15cc79f41f183de07540078b5a83df01640f740d581aa02da0f7cf1b00b23a7c02c8d1101f902de02c8d5a813b027405b418380b2102410c409d852e19dc0c1809d062207ba0b6c0f70b0d02de05b804d00b224f441540b791de0e7405b816d01ee19dc400806101ee40fc50083ef14ca016441586a30be636941b581d5236505b602c8015105502de0f78059105619dc07b85110ee202dc284891d175a1534171816d03e2244402c882b044217cca3c901083e305b407b880100b22b0c415416d80b2058c0ca875502d907be33b80f700b2129c41585f3100240120c3c015080102de31984e109be29d2032c0650886428c10984e9016d03fe10987b1185a0ff40bb83ab030d010607f804083d301ac19341e78652069a0dcc2f503dd057e21686d080a7468c11e85ad08a228043028052818f468c11e82ad0b5a114450086050fda014a03ec00d0022349a02cc1af00fa031c33e860501da01641a1822b045e186c4cc88d322ae06a41c6831d053e1d7c14240ed868219f416d87230d362bcc19f81ab06561b4a05cc0f3017103361128667019903a608180f305f22d9c0f840b985a629f202cc0c70c0a19f403e8059088210d41be82c922fe1c9c2c185250699016603e805901720d4c7c9842f1f1102e605c80590582031c302867d00fa13241338bcb02c20bec19f87410e261c2c8bf856f06fa16dc311861d035219640e98243036a1ed43eb81e907d102e60d780b9055a016411940bf83823e2205cc3f300b30b04063867d2286181403e81af01da057c08180a503720d4c30087b1185a0ff400e844d1302516c2a283af03ce0f9c52f8355073e0cfc17c91910e260e441fe81e7003a016407483e70172293476980bf02b6384a0dcc0c70cfa181403e862f0992099c5e5816105f60cfc3a087130e1615348bf856f130216dc1e3842d0c4618740d4865903a6090c0da87d721864184863841106922b141ca415f837203b40af930104f707047ee415f835e0ab40dc80ed02be0f5422241b9835e0ab407682c1018e19f426481b90c5a0a3c079862d0ee620dc3b190370c5e2aaca0483131db106e6063867d01da0b0416480c70cfa132413d81b9051f07047d541b984f6431c3eb8aab018e2d9c33e86051fc2211c229828f22ae0b8c5ad81b903a6090c0d485250e821c2c30f8658851f1814197833f0a6a0894292824302a2189c37b865884f706bc156862c81db0b04063867d2286181403e81af01da0d4c13d81030c021ec461683fd003a10b422684d71302516c2a2805903ce034452f833f0ade1c4431181ad059e3874844801102b62c3c3cf427b80fa03b41a9810f04f603cc155930100023fe470f92e50f3a0dba13dc0ed06a6031c03e810f0cfa20047f840ed818e19f4302807d0c5e132407682671796058417d833f0e821c4c385854d22fe15bc2e789810b7616dc47f83c707de10b4311861d035209ec32c81d304860a3c73883e5112d0a3e14787b50fae0e0c407906106ee104459542fb820607c4292833905ae1ca41b64267820619f43028b6703e20cfc3a0858322ae1c2c8bf838d0ade26042db83c70c3a1962076c0c70cfa1324160807d04ce03cc0768fb484cf01f4063867d09923ed4063867d05920b0403e8fd300fa06bc15680c70cfa043c4238b2501da114c17c82671d010b26169894f0591099e0638b670c0a0894292815104ce06a4313865903a61bdc3e68b5a81db01f40d782ad01da3fcc1bc8edc8583031c03e86a30cea44041a9839905823e4c7be82fb01e60f3c3b1835d0ee640dc26e88372812))) (q (ReplayFast.packedGroup 6 0x3cc42fb809500a23e4a04ac04d0bee02547fb8fb51fa615743b392c10f7a3a0454486f9046a0cbc1688e1c812b01642fb809500a2267a04ac059012a005403b80d504e61be42308011018a377204ac05901e6049404a410980b23c240268f84820f3d7c73191351acd040613986f90202190423f818f11ee005c96241058bda0c3c25241018dda11fc0c7827315121c14310865881f710a4903842681bf32d421440bd846a114450083b3096e0ee205bd07d025d023e10980c100ff1fac2ea807080cb037c030855d066a02da020c08f006a01fc020828d017a03ec445804d161234fc747806502a639f207dc059033e1c0205ec023207a254c4aa80bd07fa068461640bd802a17cc05e8aa704f502f62fb849d090a02f43be83ef03aa05f2020c07f011e00d402080fb185a135c0808013044209fc026888b1d1d0406082819f1b7103ee0268177185a135c07d8221149a115207dca4d1c25010602c84a7008203ec0ea8101020a282c4c98e88820b222c6dc410181f6010402c84a702020754505804d201207ac5b483eb1fb9040602c84a7154e389a07dc059094e03ec4458d3e81f734b40268da303d602746c440418be6016425385f7017a075402080fb132605d207dc62f079203ea020c1d50c5e0f2424e888d07de13b407d8221218e501462087cf0f0a01040d140fb8be638a43398afc817b17dc1cb407f806a023c05e808f009a00d400a807300fd02f62f985f700e627f47f9408f806a023c02c81eb00ed023e01a808f017a01640238f2901cb293415081c0818701640a240bd806a17dc04789fd00b23c9c06185f721e6016403b849d2202016403b83fd017a03f44a98d5f1a2e3a8a061c0591e4e2e6402c8077093a0ff425380bd02263d1205ec0591ab60b9479f408f806a01640398f3080ff3fc40478ff680eb016403b807f1a22005c6ad406980ee1fcc6f2403580a200d40348e7300ea02f402c80771d12111c12788dd1b7102f602c809522063a045558e8c812b005403b407580b201dc14b8b0880a3016401a8077009a014407b8075017a02547378fb3049a09e204ac059165a01da03ac0f301ee016403b804d00ea030c73f8e7b043638fa03ac05900ee01d454b845d0fae1f94423947f03322e4a03ac0f301ee016403b804d012a005486387670fca1ef440f80e500ea4d9472440e582663a1a04ac05900ee00543b3881f01ee013404a80751d1d0256743809d1b6d014601a80511ce601a602c80c300ed014601a805100b201dc04a80c300d1025602c8077012a030e0cf888a812b016403b80151d021dcc4128e7d00eb0eb4506406980b201dc0268e8e80a3016403b805100ea1ddc0f6405180b20f4403b403580d2014401a8435009a02549af80bd165a4df47d98015011e17847d691011f6102f6026935f1f523ef400a811d0ee6431c3b38e05104a1f943de8132812b03cc04a80bd165a00545918aa71da902f6596801515562c8c8809316812b03cc0268005000e025405e80150ee6431c3b38aa7104a1f943de8edf1ffa171403f8133021102f60268fd51fb60054047409581e6001400380951da2005403f91011fb102560268095002a1dcc8638767104a1f943de81331fed0256079804d000a001c00a85f31dba05b421b807f1fe901a6028803500b220ac0798005000e060c0348f191e2e3a640c991011e4101a60c18059105603cc00381af00d202543d5893d206216c474f4095800e03cc0c1806900b206bc0eb8059105603cc8188b492202070a034c0591e4a01a48b380e51e6e0cd404a80df016f22540ac81550d761efc10f88210535025608380b680d3016405e4051806a01440828069012a111c8208afb00de0134061801501f6075408089d11d86054c76741019fa2054c7d840fb9af203ec6c184791b09030e061800f009a16e408083cb08a2274c500410182a62c8c77b40c3809a16e46a78d8f09fa36aa04ad04115f6027c04a80151f7635ec76281d50edd025606181d51fea025476e40c3802a366408084fb05d6223a034c19b226a042c03480c300b2129c4928aa70be607bc3398fc6818701340d78e0d1a4e07542f989d11c163714339860701860fe2034c129226a01642538069280a1dcc81b8aee825344d403489250252093c0c48d3303aa06d43eb880f212e0d2a094c1891c61042e89a8069021638146bd81d5141606747db410ba26a07c40948059094e2a9c0268195018636540ea810a83e301a40268e231c4a34ac0ea844115821bb42298e1f049e27d4a01419b833607c40268e071f5602747e241f1809a00543b98ac503e20884a3c81c11fdd07c60e08e1883df0a1c085419b809a387420683351fed06566c98ff51a223b720b6c3f11fad0416028803500b2041457d9041016e07c42dc8d551a2e3a62082c05900a200d40d7819b0ce6060c0b6810503ae15640ca84cb1bb1065602c81f50ab22bd4355410580b2459c0828dd91e2e10c4791410580b2065408241c39e5a3a9427e8f468337016441589250335067623f8ac08187007c061419b80a200d402c81af02da075c78d855900b2066c4be80fc833701640cd419580b206540cdc1f5134505b602c80bd01c9058e2ac897c820b25f40e08f2c81cb01647928ddd0b8a3cda05bc0591e6a3c6474e8d111ab10146028814b00d2016400c817306d2) (q (ReplayFast.packedGroup 6 0x474c0f941b381e606ca0d0c6590d9e195a095c5f302dd03be393837c808b011444e404b8aae265a022c1e9008a3d64039804b025603ba025cded008a3d640398f6903d2107c7af4045834219fc07b89bd0ee20b3c26b8045161637b2022c9bd05ae03dc031822d009603bc0ed80450b3906867b489db1cc6068400883f71bd906860f488e91ebd06260c48f5308be3d5a0c4c46308ba3d820b7c0a31df504ce02c82591ac90466a2c85fd0cf20bfca3281ab058e001421081ac81c30b5c16d86790bce079c166408585b617f42f3826503a101ee00d81e1038a516407982fd1cca271c166407980aa01ec0428e8b026608240b78119036a038403c8e7905b606b410f947882df046410480851d1601ec02a81b51cea399c5af83f70c1206240b781a11b6639e49af832f0eda4ac473b4209810a3a2c02a8145040f2d540fdc2f70e3906d60da80851d1601540a283050bfa07ec00281d1070e1c720fdc0851d1600ac02a41b580aa014c03d8055010a3a2c5af81330ce600ac16d877501e606b40d382f70e3a0e1c0e8810d0682514c0fd88330d36135c31183c307de4a147228651109d04ce0428e8b00aa078481a408583de015404283c90d0201ec03c81171cfa015403d8085079201e40da80531d023a241e48e8f0266281c4f88e8c83f736d469d8e7b040e38fa0dac05500a6054e8fc8299023608dc0b08525003601540f081c505ee21a40a140859ce6015409b807b0d02045c02980552816021209cc63d0e31021638f808481c334e402a800b00a636ca03dc0e11ce6180c03d8e8d027207bc740413980aa17e406d8d3f09ea054c0da8e8a826739cc69f8db91d02081c72140e180aa04cc745822300e644ac2fc80db1d023a3c69f82e51cf9021603981391d0101e673980791d023a347448055010a3a2c0a2833f01c1021634093751cfa0214393844106f907c61129075116907be08c8e6300b223bc4df41d9921e0b1208cc055137a0b3c07b867f0ee2135c08c85ad03b100e64de945902860a640f093c1007215b20a1d45903c2006c0a1829883cf09941c5890f194507665858db8823304640f38e8903b201540f780531b72004442741ef91d639f20f3c09703b3398c0e1c059009a01da0c4d3bb031206820bad45902ea0b120dfd45903424eec18f41b5801a0a4a0d3c1ab035a08ec48741a1a77606844698c310f25068e02889fc821304247a440f581ea246c280814e834309b44694131809e17e45e14127824e04c484a832503cd067e0128b4f08ae089417985f908ae243c0e740e183f21124070419d80a243ca0cdc453115a1de20b7d3bb00d642cc11793e702de066c45381df034e0b7418c419b845e30848f0419980ce154410e88d90595065607b86f900a20b0c2f8418f809e1ce402a401980b200620c6c0471e05062e1de890683130cec5f541839832014497c417d874a134a0a1d181246a050c3f84179844605c20bac1dd0a4a243c3948c3682db253c181852482cf5164292829882c31b544e3414f8cf61594268410d96be0b6c81a810d22ba243c36987250e3a0bfca29410d82a60b6c0d6821f23f240d45eb867316be053ca2983710d360d4c0a285ab09ce1864311810f17ba162c8a385f107861c740df8407065e2c1c2ba90910219053e3ba82ff0bfa053a0a9c5f913f9053e38e81d106b6053a0a2cb5f0a4a06a40d682df121d04ce06e8b5f0c0617e43cc802909b60fec5a782470902062c13b852525220892092c7d11f29042e0288c5680ff01fc02080bd1f4101fe7478059030e01fc0398773104a3fdc80483331fc501fe061820f0186111c07f810b201238b45058fa100d601fa085c1d51b4501fe109807e80a3042c040805900a217dc2fa85f90266075c092803503ea3c4a092c08100b204cc03b86f90bf217dc0eb8183021601442fa834322ce04947a384fd14ae3a92092c05900ee13d4857897d10be114c41887bd024a16e4253413382660204028810b0bea01345968fe11fc613d4104413380a2042c00a83728217014408580810bee01047be8101155904a60208f7c8217042c2fb8015051d042e04080590bee3c6a040c5f901023c0404085f9113a04a408585f9006613a439184e70d720cdc5d585691ebd04a62fc8081113a042c02880150f4a00ca092c37f08c1042e2fb85f91eaa020402885f50bf2042c22086ed00ee063414a8def00260dca085c08100a217e408581251ace0bbc78041258bea17e47b8805109ea042c04085f91e023dcc0fd848d1cc6114c44e801701ba085c6f484fd03b23ab421683c3080a02740bc81671e99042e2fc8f5e81db1a1419a915e81d313aca2d917f0845020604085f91ebe17e44798de901d201442fa85f91ee2004455540e98bf217dc7aa40c5865e0382040c5f90bee3d5404085f90bea01447b88d67001a2aaa040c5f70bf23d542fc85f500a2020406282bf044d03167b98f4d1ee213d48c681d9106210b43f0832d043e249a040c5f9018e020402884f50bda17ac076816105f60cfc3a087130a9a45fc59d842d06f902062fc85f500a2031c6f78011164603a475840518bf23d9402880150101014602c8051124a01da04ac0411f3102062f685f500a20a547fa85f71f6a38740208f9300d6040474087c90dfe00043df8edd256a420484d87651b260cbc040405180b2) (ReplayFast.packedGroup 6 0x3dc0038183277e014430781950be201dc1618015043a070412189ff1fde09c47f54049942602b2002c03d01ee0014003804f277651642d39155044a0cf417b8269121a0b1c0d28214807b03dc01e804f000a021402480f31dd203dc01e804f28b2019404c82b305ae03ba04cc06501ee00f40d3804e80cb00f417b83a30142031407b804f000a026421a809b057602040328f7703a206942f58c370b4a4c6a032c0f7007a013c0798049014216b4032824304ea050c32890c70fca1aa4775409b81da00f417b809b0092019400280f7009e03cc0d682c7043e17b40e8824303fe03743f240ed807a026c024806501ee013c079832f056e06b410f82010fca10d406ecb831da503160248065007a03dc02780f3024a0b6c0fd91f9035a4d14197821f0ca24242050c0f7007a013c06e80a103f60492050c0c501ee03cc024819d013602847768ecb26ea10d476b40a1818a19f407b803d009e516400280ed05660b5c07781350352073c0e485eb03e6028209ac04901ee00f4027809b01e6078476384171a9503be002890f044a06a414e81c881db00f407b804f22ba069a06ec0f7009e516415b833f0da5031609b803c8093019407b803d009e012448281d30f320fbc086809b018a502c2ff800516024d9c40982111b3a4b1c03c40c5807a01243cc83ef01ee013c48281d3281617fc0028085013610d47f092d10f0e45946d04049818a001401e80f7009e021404d8049103a20bc06e80ed241e2df421a84dd1fd503b6002803d01ee013c0428fc281bb0124417881d01ee026ca068b7d01ba10d47d540dd89ae026c27c80c511c2158407b809b086a137470b4049807a03dc0279459013603cc81b80dd09f203b4077837728122c8c1f7829107860f1421684d720ae29640248011086a280469440ef81ee067433e809b086a450c7d58a4701dd03b604d80dd018a019401e80f7009e04d407685ad1c0d03b627c814509ba3f3c2ad80ec828b004427c8c40826b026c07b803d009e5164079837728122aac1f7829107860f1421684d720ae29640248011086a16b469440dd800a00f407b804f010a3f0c0628005007a03dc027808528b2026c079902f07de0f1482b8049201621646d040c5800a00f407b804f010a5164a298065013619cc09282db018a0dc434d82f722ba06b426b86230ba6087c13f83c30fbe1f941f79037212e40bc140406581ee019421a8f88818b03dc01e80c5009d0196032809b0ab2001401e80f7009e021406e8f7d1f3e502c51f8d7081bb03cc75d40c5840e0492032c005007a03dc0278085013603cc03280c51d824dd475e40c58ab213dc9b2905b00220d4c6fd4065807a026c079912b04aa3aea01ec09b013203cc07b803d00ca3aa47a484f705da3d7c1e68f4f033a13f47a840658136026407980f7028a01940ce815505da3d7c06281351d5e116c3e2899b1edd0316032814501320bb47af815501ee067404d80f301ba37047578aa108b620843e282090f7e3dbc062909c81bb026c9b2801101b9055607b809b013215640784065813203dc03284351eb9019607b843502aa051404d809901e63d7c0ad8159032601946e04193813602647af84fd028905660a2809901e605620aac1450136026407980f7086a3d7c0aa8159826a3aca0aac335049605520a2c099007a3d52032c14517ea019474a801511d238e20a2c87f1a8504d604d84f701323d7c2ac8b3b10be10b44178a3d078503c621a8f5e81bb026c27b809901ee13f41e68df1033a37aa02fc0510c0100f602f809b013203dc21a8f5f0ab200f40798005000e04d40a285fb0a26106c13e866101e2037422987c51edd051604c809b007a03dc21a8f5f00be107c2ac8def0612178209ac09b013203dc21a8f5f0ab2398c2458de880bf03cc04c8eac807b0a3404c805f1ebe026c04c80f31ace3ab4003800d026a1d8c4f58785085a0f0c1e383ef09ae00f496781da81a303dc0bd409b8132026c07b8f64813703dc002804f010a3fd4068809a824b03dc0a2804e81a303dc02780d102b2064c0e981e10249064e07b804f28b200140d481ab043e0acc0e781c900a2010c13a80790d6a3fc20acc15901ee3ed20acc0d101ee013ca05890503a604966c980f301ee3b74086c00d2365034600280f7009e0214a2c945301e604341f783c50f32135c82b89810a36012407980f71f6a3b747f98d9309f604d43c086891329021608c82ff0109026e07b8f92813303dc02c80410132013404d92931f32267c1768f8704de0004216878307860fbc0688f9502923dec3d88d6f179e4592068c0f70082026c04c862f00a217cc7cb8673024902fe028837b13fa3e5a04dc2ed0136010405f409b802a0266020805901ee00140038077008e4c247868f11033a3c542ad809910723c2c0c988148133011c0b581c11e161c3c552403b8132026c068815900761f9c45b41b7801a32143b181b7240508862ae876c810302043e8421b83823d7a10cc8ef15c9084e36b834f27d905b614181c88273008402a402980e6013c11d86b30bfe00a40b683b503be04e2057c1c3015d06d60a88621036908262ec844906fa042c0fc40ef8c0a07e41e180ef040903ae075898683e71c9c311837c815f23bc44e8053015e23ac7af40af9cc602bc6f441e79ebe01047bc41db826a33fc64241b58352)))) (q (q (ReplayFast.packedGroup 6 0x543b940ef8be601d206ec0dd01bf000402c807301b1037606f88ef0cee442c03a85f301ba0004026808f200a052410740df81ba000403a85f300e623bc8058aa90dfe34440f781311b3d037600a807580020164039882b00020164039807501b323bc09d40758002016403b80ed0002016403b806703c6129c33f88ef011e10240fd839d01fa066c00f80750301007e13980671146007c35f81a0811f023c556808f0163037400c408f800201640d7807303ae23bc0f6408b8c12066200cc08b000201ac30a8019158211b40a580b08117022c47780de8117018c000801900d62612031c06b0002006404740458ce61824045401d85ee03ea000c01d037e000201ec2f7031100760c78001807a07a47af80451ee6155c00080b70039000673181e91ebe00f40228f73089e0002022c01d007a00041e481e91ebe03440fd824f1cc60b6c474801502dd00f601e817b0056007601e8f6500020f24572801d02de276c00e81e900020f240778e6302423d7a00ecae5003a01dc544807700ce078c6a881e91ebe08d42128dd4803b00040f48f5f045e2a24731801388ba0482000cf5500c6008c00e800101b20924009804503d2086a009c00f0026348a031c063008a07a47af8f55007a043c028801504a1043e031801503d23d7c022810f1cc6304c7b6410f842a3d5205bc6090ce606641d083b10752030c16a820503e20cbc19087150d3a135c87640638002095c03b4045800200f40bd40019eaa0fdc000810f00c607a410a80450112398c0878f5f025637a400880b71ad1022661680890206415a022c001021e00f4031812b00760114691403b804e00ec004412b821e27b2031c1e91ebe00344f689ea807700ac0e54001807a00046f3801103d23d7c0878f67042a398c3b9882513da04ba000c10f007a3d9c0f48f5f00c608b409981ff00120034731802700023aac3c180b7085a00ea087c12b007a01449768693021e06cc7b9815f03d209bc7af41b38cfa219a095d2ed0612219c0f48f5f022619f47b94045802207a44f58f5e807b026401e804511de2a247b785f3045e3c02022c8ef007a3dbc44e81bb008a089a045c1b3033100a622d8be700522b6a01ec03d00e604ac33f808b03771a043048a8f045e02bc1a181fc81171a0411386130456093c045834305a606ea12bc067001100a6276854d0cc50016002802884ab001412e4127800a049a099c0050265038600280e083e300140f8419b800a066a0ccc005033105f6002817c849f0014548424d800a1dea0a7c005029d041e002810680d300140344105800a0412123c005059108f60028432846700141304215800a1192108c00506a1081e002884a840b001445a4141800a0502100c00514850226002808883ff001482f41fb800a20620fcc00522ad078e002903e8167001405941cf800a2c0a0e5c0050afd06e600284f281af001406b4037800a00da0d2c00507e9067e002830c832b00142c14193800a44da0c4c0050b5d061e0028770830700143b44177800a50a20b4c00520d10566002825882ab00148e84145800a10aa0a1c005153504f6002918e826f00145b34135800a3232098c00508c104b60029158824b0014096410b800a40f2004c005001103ee00282cc81ef0af402880df800a19cc0358b030c2a023c220817301be17642c6872b01f649ac0cc40f380be450a066c603019903c606881f881df062472e40ed80ce287a03fc1c300fd035600a80d481cb00540f140dd8372040206cc0bd19e50346477810a8193067c09840c580b23d7a061c00524d1022e002808a817b027c03b40ad8cde1642055c6070155029e2f582048057001401540a191de35d204cc0731ea9025e03b882b02023c22042c40711fd011604b80ae807b23bc7b74005808a00f400280f301ee00540e084351da5011607980f7000a3b7201ec085000a04f2003c2e709f62972002c0f7086a00f430d8007000a0342003c00501ee01141058007002a03dc0028fd3009a001407b80991f7a213c7fe4099800a03dc7da800501ee05247f8400781ee0014022820b002a03dc00280450416013424f809901423f4c86387d7009a001401e80f301ee001c30480bd014e3fc47fa8ff724f2387448f8c3d0aba21440ad8635141d02862fd80a08133001407b80990bf600f407b8005142e0262050ca170079026686387d7009a026461e8e8104ae3fc204cd0031ff63f643ae8e84808b001401e80f7000e4efc3078099032a19cc1618077043a090c00a90c70fae30f4590400585da00f4002804501ee2752002c0a1000a021401e80f7000e030c06284351ebe4d940568f5a8187028400280f701e2028400280ad09fa3d52056c045014219cc04c8005010a06341778a4d1acd02860228673013200f402c80a1015a20ac06c80c2815b013417680a100b200f400380ad018a070450f8e1a818b287c0c340ad8026013417680a103823f8a050c059008a19cc04c803d0dca02844158077015a03240bb81ca815b039441540a1808a00f404980f7086a17ac2ad80450ce6026400a81c11fba18e47f094830e1e3eaa04dc0bd1c25026601e80f700cb0144886404580ca001401e804501ee001c21a89ef00923d7c780826b1bd1021630d803c80cb01640328085002a05a2042c1c100ca0bb402c81ed019101961768059007a) (q (ReplayFast.packedGroup 6 0x17403a807d00ce078c03a805d00fa019c0e780591aaa36142ab85f3016e360203ec04100fa085c2dc8d6c80fb010402c81af006201f4372804d0212058c785407d808200c40d7807d03ce151c7c8407d808200c40b18f7c80eb010402e8075042e078c0338f8f0062070203ac04100b201746bb8d8f006a36ac2ab8d610be602dc6d4407389ea203c84b901b07a61304262852d092e168c2bc85ca80bb017400f818b1ae2040400c406180023d3202ec409013e01040aa810680ab007c02789050f3200e60e983ef021900de00f804f05fe038408c403583f6070a018c05902d500be06580cf00c2397a014c2530569007e4778031008200d40508f6f0be6007c01a80a10062010401b85ad073a063200fc035073a00a401a80a1006201047b7805d003e17cc0174029806a0284018804106c63d7c02e867f073a00e40148dea807300d41ce8363006e00c402080a11ee600e47b1859a807300d4050803100820d8c7af805d0cfe00a60478028806b19fc01b801f006a00e417e8025147606e4326807d05a6271c1a282af0f3500e601b805d00620d8c02a867f006a25ec03984d7011a00e403a82cf0122048404c8dcb1dd6057476940998f0213ec6c48d9d0d0e368a048c03500aa023401c862c811b00d41b1867f12f6017400f802f006200dc09581ed01fa04fc107407d8cfe00dc00f824c80e719fc0c340358cfe00d44de818709ae00c402082cf06c63d7c01b8f7302ba015401880411bd1015601b85ad00aa00d2018c05d0cfe00dc00f808d006225ec01785ad00e600e60b3803903c2006c13a8f7680e700dc046805d003e19fc018897b005e16b41e782311f1200a47cd4031803e3d3400f805900610176477805d00b201cc00f804101cd015602a81390215017602e80370b5a026409c80550216017604c805d012201d43228037065e01cc050867f11de25ec415807d087e2d8c3f185f302ca3f1c7e783e31f9901f600f80731f0a37cc7c182211efd01d63228037003e28d417b834506b606b202ec07300ba0b6416b813a80bb026447780a1006e007c10980a922a2017402a94210482029413183a305524f0403a9423019606c40ab405d843e01cc33f94590a4a0bdc00e832f138e01f4848805c815300dc1098073003e19fc054897b053201f405781a9121e0bdc00e832f115601e47be89a11f7d02be2f58c3702a2189a054c0af0bf202a2057c139233a0b82054c037042630dc1d882e0814b04e402a81cd233a0372050cba905fe2954070813881230d8c1cd408d91de065c00f85dc80bb007c11f405782f2045a01bc0370cf6450c302807300ae452c2fa80b280af19ec8a188ef006e029404680a900ae0ec40d288ef006b007c03985dd006a227202bc67b228623bc01b80a5011a02a4061832f076202444918605003e0b3c19280af019a015c03b80a101ea017406c8a010482129c31384990dee4fac0ab84d70cb2090c58585351bad017633d914311de00dc052808d015222841d88605003e085c00b818700ba09041df86288143112415182410c51015e01b80a1009a015a06cc07308150336050803700e602ce06f882a814302bc33d914311de00dc052808d01520c6c16780c3065e22841d888eb1246181400f807312f60154071882b040202cc12189a50482129c22481e501ea12649f584d70bba01cc2f980a101b2382a057c03700e602bc41585f30199038e09c81c8819b03340398037015e20ac026865f0cf6450c47780a5011a02a418d82cf01860cbc45083b111d6007c7b780550272072460e91c70402090c1e084d71f3a080c3ef884d01b238bc8248e1681b3080c3f287a321110336039803701b102be33d8665029e04cc4778037014a199433d91430bf2033416786050dca007c03985cf0ace1c2430e80af021200d47aa40af8cf6450c2fc8037015e0f0c119867b02fa135c06f8b0b1bbd037e0268218819b18fc3db408d8c0a05dc19c872903720d84046870b0c4e1b043a640a991de00dc05288eb0cf6450c03982e1044a191451a832f01be1b1456780cd12f6015409c8a3b038e20ac0858123026a173c2b385bd02fa032c26b80e3094e02a42f980a1803e03bc206815b0142076c75f40a991de01cc2f98ecb0152360209ac073024604ce4b08186824717445d040df8cf6450c4778135029e1264224866928450336477803705c228d432280a5044a248c302867b04aa03d42e884490cd2189424c8593026a4fac09184d70c0a11243348629047200dc33d914311de01cc30081bd00ee070c7b7837b1bd1029633d839f074204b417c883f05c2095201bc9230c0a19ec0c380df09be00dc17d80a5074a065201bc245026619ec1238137030e137c8a180730c02051401b84490cca0f0c06684a9067e244c0fc41458cf6450c0998073048a18041238137030e181426381950a4a033411281a9089223e40da8145053e16fc32c41338cf6450c4bd812f825a05d2095c5f311de4012090cfe10052401a077ce17005238ba06fd19106ce45ea029c20100a5037613182750449023e063830880eb22940bf401f91de03bc00080df01ba01d4026808f002a007c0908ef502923bb2090c12114ae07ba00fc075002a04840f7867f01de000406f80dd009a023c204819b00ce078c7738953003d0486047867f01be01d400a8210821f) (ReplayFast.packedGroup 6 0x44400780490071003e089800e8033001c0068063000e003400c8111000e00040068019023e016403b801f1531006610a801f0002016410580151d02007c04f807f1fe2007c3b9882504523f4a006c01f000e000401a805900ba003403b80190ce601f401f8015007a043c4128055009a3f4c0a48ff680ab007c73d8e8302923a1a026c01f05e100f6000805900ee00f473e800100b201dc00a8331081d00f600a805d11d2005402e87730ece20dc3de803d0ab60f649ae8fe11da60644197909d013500f600080351fc50066003800d00ba0134000805900ee07b400c910300790136003800100b2003403b805d006a17cc4df8015003e117420792c10aba400201ec06b0be6000402c801f02e62b042a6845301fa42bc7f9400f80b207b403b400d80ba001c01e804d0c12007c00080b1006a0164006800f1e4a3cac8b380d2801f02c40f6800d8162015402b8001001e019c2ae814911be090c10e85f3065e003486580ed1c5d015e00f80010162015401a80590146459c37c8273065e003600f8051001a2da45f3888908a62d1a02ac01f000200d402c80551e8a459c0698f3680ab000401a820e809b19cc01f8609009a0174000805901460754007806700aa097c4814055840a0b8c5ad404d80ce0cf4185403f803e019201ec03d0262001a01ec05d007a001c0588045003e19e402e90fd1b12364c4a88d9c807b001c098803d0002016405880151aad00f600f8007000204c401c806f006a016406a8953002a01a427e857c807301642534007803e001c7c940318c0e1dfc02b401d80563dba003c0071e1e0164030803d1d76007402e85ff0f32241401c8030803b0154026803f1cd600740038f0f00b2018401b802b025a3e7c1ed80571f1100761d180071e1e0164030801b03c247e40b081c50039015602680071e1e0164030805503ba0b1202ac04d007a3aec0038f0f00b2018411291c11ae2017c02a805c80bf001c787805900c2013411291c1007a3aec02983cf1645013601e8ebb007e001c787805900c22d7c0ef8f9d03562414167805d06ae014c08d8d70807b00fc0038f0f00b20184012803d07420ec41d481df05e603240b6403d800e3c3c02c8061004a01341cf805f1f3e00ac01e807b1f3a0e4c6b884170bfe017202fc0071e1e016401b8060809b001c787805900c2012e29281a7051206a201fc0071e1e01640308201004205546fc8f890ab200fc02e85ff0062002c1d3403f800e3c3c02c806102aa3e241008df9007e10946b8403f800e3c3c02c80610a56036c7cd93750bfa3e7a018c6931ae1001e00f8197009e00cc0458081006201340498fa11f36001c02e88fb06e63e22003c01f000e065c2ee808b009e00cc04080310bf601cc18a8f88800f007c0cb85dd0ce6024c7cd80811bf2022c02780330062001c6b88bcf009601cc7c481eb0dbe00fc735404b803e3e7c0cb804f006601347d0808b00ba017c50393610be1001e00f8f9f01263e6c0cb804f006601347d0808b005a012c02e800709ea1d2c735404b803e065c2ee804f006601347d0808b01021ec461680ff085a135c0258f888127065c2ee801f0345022e00f8f928103007c0cb804f0066013422388e109ae00547c48f93141a3e82039c01f032e013c019804d02263e82019c01f006601740398015011617cc7b786731ebe02044a88f6c811700cc039801506e60172019c0331bd2111c5728f5f006637a4039845111c203c426b8015141a3dca019c0610066088c7b681eb070a398a019c01f00e6024c2f98f6f0ce6132404a8f730c0a00cc579808b09ae0cbc329813c812b047403040938ab23d7a045c723290602b2039c01f032e05ea02ec01f011601740278f5480bb01740498e0680bb01647aa8073003e3ed404a805d049615cc7e24017802e054a04ad459025a04dc0ec407380e63eaa043d181010e0a62049c05300b23d52048c2d7031101ce2048073011b007c30384410dbe300420385d10aea08249ed84228117010402ec05d1ef901ce02e81291f56007c7aa804f0316081c0a9405d803e01cc000805903ee00d402e8077017a317463080971e2e3c8c02380670aae078c07289eb235646f42078581092a13642d4846680bb000402c81af00ba0054039800100b219e49df801902763eac7df81410116304c739407d803e03da039c01f1f69017600f805f012604ea022c07d002e007c0398045000201747af805f1e9a3d547b8855926ea13d42628f6d106243cc0c28f7280fb01146b3807300ba35f403e8d891b3a46fc17e912b1a9613f46d1407d9b424dd46c44073803e011402e80731b25005e00f8017009d01ce00f80730cfa01f40ce8017119101f600f80730cfa013c0794073842e023403940178206005c03e408d8206005c03a807d83c247040b380dd1eed01d600f8f6480e7007c000804f022a3d7c7a58de7013a3dca022c01f00ba01640208007008a3dec6b78f0d1f0e085c0268031012a37dc1378149085a3e541e384d7017d0116003805d003e011401a8059026235640398d9500a2183c2f9874f1b2d01ce00f80591ab200546cd81491af5011600f806703c6361a003c05d00ea01f4046806703c635e45e28bc10122362c03980351b2201646ab886d000e17cc6a380451b19024600f80591aae014430785f30e9e3632046c07503ea))) (q (ReplayFast.packedGroup 5 0x17400183c3078e0fec0108009003e2e644c084eb22fe165c302819e8043007c02c80051ec90026000800500b20ffc7b94007854a0cb2001c059000a005c02e80c5085a000c00480270049000e00b805d0006001402c80c5085a114c03a844d1ee2001c2648f6d00423dcc8a183d7279a0f12010c05b0001001e0038005018e17b42bd806c8007005c02e8003085a016400280c5004217b401483ec804310b402c8005018a0084014c4ed167e01d2010c01700ba000c1f383fb07da46dc0028059004200a4731802d000201640028f6d1ace06dc756402d800a17ac001810501ae02e416b841d028e1b6c3cd82b1071e089438981b5046e31a2014c00307ce0fec216802102d2091c0a38029089a020a014c00500b20314012c0751ee23ab427c8b3e8043007c3d88c2d07fa056401d802b0206415ca2d80891102468405a8974802f005c02c800500ea0164002802b1ee201640028f6f054e031c6f4401b8082000200bc3c900ee005c0168044802f00040028041002e20f40008041000a023a00bc001003e0104002800f002e006c5558d6b1eea031c6f780291cc6241c4a88f5e8037007c00080051aca3d9c0638de70052398c483884f1ebd005e00b8019803e000400280411ec9005e00f8001000a010402890f31ee600ac1e487670ee6207c41b83e102e20312007c00100820014780400d818e001600f804f0056005c00f8007001a013c029800500f218b4007805d03260064060806c801f0f24007808d068e007c7e9400f96460dcc1a38ed2801b007c027800d0042003c02e83b503be44a400d80dc801f007c027800f003e0f2400691bf009e05541008021004a0c1ca2c80370072006c07c81dd006a037432781d10bda03ec95e80cb005e47944734039803e0034027818928b206a40e481c500860e1c07d40358d224a541e24025803e17442e780848037007c048804e800b007c0278025001a006c002823b019200d401c8449089a00f41e28143080d00f600f8025001a26048c384eb075e15140924039803e013c1e183c7014e03aa01ac01f03e61864311861f0955006e00f804f035a474c00d836501920e4c0978c490659006e00f8007009e06a40ee8025001a049c004834d00da46fc05d8c3703a1006600381930f9601b200bc01f001e013a006c01f009e0bdc00640158016211a007c07b28b2006c0f08017010e060a006d4590095001e0fb8001801a001c00c800f042a00d4000806300b201dc00a81c11cfa36242998fdc806b000402c813100ee01fc00a855b185a135c4ee400f803e00340288693000e003400c800100b2047c03b8111006a083c0008063023e) (q (ReplayFast.packedGroup 3 0x72006c00f047a000a004c00d001d00060008019001e001400380c51706221c3f2855900b2000c3518927066a1aa437a86f30516096c3458c7c800f003c0018007041a144c2fd8030800f000402e8009001e0164002808d0316398c0a68017000e37ac0088372800f000400b8441001e0f1c26b8059000a000c49e80071ee5005e010800e8013003c5fa808c800700040018005008e00240208f028013007c00080030012005c02e80770046042c00280510446034400d81151baa3d7c78392d10f8615ca004c0010082000c002889c8007007c00b805d000600ac060861108821b7c6008071015603a2001c02b002e) (ReplayFast.packedGroup 2 0x3600140198001001e01640018513000a359c0048de90016006400381c101890006004800f000a001c062805900ba0004006845b1ace00546f4400d80ba003400080090032003c0028007018a01646b484251bd500368808002800300640078005000e0314009800f000a01640068f730002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40107 : (runProg 6 (evenMask 217) (s40107,get4 s40107 0) p40107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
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
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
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
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h10 h13 h50 h52 h66 h74 h77 h89 h98 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u13 (R u10 (R u1 Z411 1) 10) 13)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s40107 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3617,Z7831,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5171,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1853,Z6098,Z1853,Z1853⟩,⟨(R Z2626 u116 116),Z6981,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R Z269 u5 5),Z3868,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1197,Z5303,Z1197,Z1197⟩,⟨Z2020,Z6420,Z2020,Z2020⟩,⟨Z2946,(R (R Z7152 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u10 Z476 10),Z4822,(R u10 Z476 10),(R u10 Z476 10)⟩,⟨(R u89 Z1402 89),Z5580,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2219,(R (R Z6666 u52 52) u116 116),Z2219,Z2219⟩,⟨Z3145,(R (R Z7495 u52 52) u116 116),Z3145,Z3145⟩⟩,⟨⟨(R Z774 u77 77),Z5007,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u32 Z1581 32),Z5832,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2359 48),Z6853,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3341,Z7657,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3666,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1101,Z5202,Z1101,Z1101⟩,⟨Z1912,(R (R Z6148 u52 52) u116 116),Z1912,Z1912⟩,⟨(R u118 Z2776 118),Z7019,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z308,Z3885,Z308,Z308⟩,⟨(R u96 Z1235 96),Z5396,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),Z6466,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2998 u114 114),Z7316,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z554,Z4888,Z554,Z554⟩,⟨(R u96 Z1446 96),Z5680,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2239,Z6717,Z2239,Z2239⟩,⟨(R Z3184 u54 54),Z7537,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u50 Z902 50),Z5058,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u96 Z1644 96),Z5868,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2401,(R (R Z6872 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3417,(R (R Z7677 u52 52) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3759,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1142,Z5248,Z1142,Z1142⟩,⟨(R u118 (R u98 Z1956 98) 118),Z6264,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨Z2819,Z7061,Z2819,Z2819⟩⟩,⟨⟨Z345,Z4757,Z345,Z345⟩,⟨(R u89 Z1296 89),Z5508,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6580 u52 52) u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3043,Z7341,Z3043,Z3043⟩⟩,⟨⟨(R Z613 u74 74),Z4921,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1507,Z5726,Z1507,Z1507⟩,⟨(R u112 Z2279 112),Z6765,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3252,Z7562,Z3252,Z3252⟩⟩,⟨⟨Z971,Z5088,Z971,Z971⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5997,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2434 112),Z6919,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3447,(R (R Z7784 u52 52) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3831,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1178,Z5267,Z1178,Z1178⟩,⟨Z1994,Z6367,Z1994,Z1994⟩,⟨(R Z2865 u52 52),Z7100,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z383,Z4785,Z383,Z383⟩,⟨(R Z1359 u74 74),Z5547,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u98 Z2167 98),Z6622,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3103 u116 116),Z7381,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4951,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1556 96),Z5768,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2327,Z6804,Z2327,Z2327⟩,⟨Z3317,Z7608,Z3317,Z3317⟩⟩,⟨⟨Z1018,Z5132,Z1018,Z1018⟩,⟨Z1808,Z6056,Z1808,Z1808⟩,⟨(R u112 Z2482 112),Z6955,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3521,(R (R Z7806 u52 52) u116 116),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3644,(R (R Z7839 u52 52) u116 116),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1076,Z5178,Z1076,Z1076⟩,⟨Z1871,Z6114,Z1871,Z1871⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7005,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z277,Z3872,Z277,Z277⟩,⟨Z1201,Z5308,Z1201,Z1201⟩,⟨Z2024,(R (R Z6428 u52 52) u116 116),Z2024,Z2024⟩,⟨(R u50 Z2961 50),(R (R Z7159 u52 52) u116 116),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R u10 (R Z483 u9 9) 10),Z4851,(R u10 (R Z483 u9 9) 10),(R u10 (R Z483 u9 9) 10)⟩,⟨Z1411,Z5586,Z1411,Z1411⟩,⟨Z2227,Z6692,Z2227,Z2227⟩,⟨Z3152,Z7503,Z3152,Z3152⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5034,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1601 96),Z5837,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),(R (R Z6857 u52 52) u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3372,(R (R Z7661 u52 52) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u118 Z1125 118),Z5217,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z1922 u97 97),Z6160,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u118 (R Z2783 u114 114) 118),(R (R Z7024 u52 52) u116 116),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4737,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1242 96),Z5407,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),Z6478,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3009,Z7320,Z3009,Z3009⟩⟩,⟨⟨Z560,Z4902,Z560,Z560⟩,⟨(R u96 Z1456 96),Z5687,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),Z6723,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u118 Z3193 118),Z7542,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5062,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1648 96),Z5883,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),Z6881,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3427,Z7769,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z175,Z3763,Z175,Z175⟩,⟨Z1152,Z5253,Z1152,Z1152⟩,⟨(R u118 (R u98 Z1962 98) 118),(R (R Z6272 u52 52) u116 116),(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨Z2828,Z7067,Z2828,Z2828⟩⟩,⟨⟨Z349,Z4763,Z349,Z349⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5524,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2113,Z6594,Z2113,Z2113⟩,⟨Z3047,Z7366,Z3047,Z3047⟩⟩,⟨⟨(R u13 Z621 13),Z4929,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u32 Z1520 32),Z5731,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),Z6772,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3260,Z7569,Z3260,Z3260⟩⟩,⟨⟨(R Z983 u81 81),Z5100,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1765,(R (R Z6006 u52 52) u116 116),Z1765,Z1765⟩,⟨(R u48 Z2461 48),Z6925,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3465,Z7792,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1185,Z5286,Z1185,Z1185⟩,⟨Z2004,(R (R Z6380 u52 52) u116 116),Z2004,Z2004⟩,⟨(R u118 Z2882 118),Z7111,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z400,Z4794,Z400,Z400⟩,⟨(R Z1381 u25 25),Z5561,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u98 Z2179 98),(R (R Z6630 u52 52) u116 116),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3109,(R (R Z7386 u52 52) u116 116),Z3109,Z3109⟩⟩,⟨⟨(R Z723 u74 74),Z4972,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1560 96),Z5815,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2335,Z6814,Z2335,Z2335⟩,⟨Z3322,Z7615,Z3322,Z3322⟩⟩,⟨⟨Z1029,Z5141,Z1029,Z1029⟩,⟨(R Z1814 u97 97),Z6074,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2487 112),(R (R Z6965 u52 52) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3528,Z7814,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3651,Z7850,(R u10 (R u1 Z40 1) 10)⟩,⟨Z1083,Z5184,Z1083,Z1083⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6124,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2724 113),Z7009,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z289,Z3876,Z289,Z289⟩,⟨(R u32 Z1210 32),Z5333,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2028,Z6440,Z2028,Z2028⟩,⟨Z2984,Z7167,Z2984,Z2984⟩⟩,⟨⟨Z519,Z4862,Z519,Z519⟩,⟨(R u32 Z1425 32),Z5638,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2231,Z6700,Z2231,Z2231⟩,⟨Z3156,Z7508,Z3156,Z3156⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5042,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1605 96),Z5852,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2377 112),Z6862,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3388,Z7666,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z157,Z3701,Z157,Z157⟩,⟨Z1129,Z5228,Z1129,Z1129⟩,⟨Z1933,Z6168,Z1933,Z1933⟩,⟨Z2795,Z7032,Z2795,Z2795⟩⟩,⟨⟨Z328,Z4744,Z328,Z328⟩,⟨(R u89 Z1281 89),Z5459,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2070 112),Z6486,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7330,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z564,Z4907,Z564,Z564⟩,⟨(R u13 Z1476 13),Z5697,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨(R u48 Z2255 48),Z6728,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3222,(R (R Z7546 u52 52) u116 116),Z3222,Z3222⟩⟩,⟨⟨Z941,Z5068,Z941,Z941⟩,⟨(R u96 Z1652 96),Z5956,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),Z6889,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3434,Z7774,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z185,Z3822,Z185,Z185⟩,⟨Z1163,Z5257,Z1163,Z1163⟩,⟨(R u118 (R u98 Z1969 98) 118),Z6286,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨Z2832,Z7087,Z2832,Z2832⟩⟩,⟨⟨Z353,Z4770,Z353,Z353⟩,⟨(R u10 Z1327 10),Z5531,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R Z2133 u97 97),Z6602,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3051,Z7370,Z3051,Z3051⟩⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z4933,(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R u32 Z1530 32),Z5742,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u13 Z2305 13),Z6793,(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7577,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z988 u81 81),Z5107,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6026,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z6930,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3500,Z7796,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z258,Z3858,Z258,Z258⟩,⟨Z1189,Z5290,Z1189,Z1189⟩,⟨Z2010,Z6396,Z2010,Z2010⟩,⟨(R u113 Z2927 113),Z7138,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z405,Z4805,Z405,Z405⟩,⟨(R u89 Z1390 89),Z5566,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2197,Z6646,Z2197,Z2197⟩,⟨(R (R Z3127 u53 53) u57 57),Z7394,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u13 Z739 13),Z4992,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u32 Z1573 32),Z5824,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2344 u77 77),(R (R Z6823 u52 52) u116 116),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3326,(R (R Z7621 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z1039 u116 116),Z5146,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1825,(R (R Z6079 u52 52) u116 116),Z1825,Z1825⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6970,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3572,(R (R Z7819 u52 52) u116 116),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3660,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1091 u81 81),Z5192,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1905,Z6140,Z1905,Z1905⟩,⟨(R u118 Z2769 118),Z7014,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R Z296 u66 66),Z3880,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1219 32),Z5361,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),Z6448,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2993 u114 114),Z7311,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4868,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5657,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2235,Z6710,Z2235,Z2235⟩,⟨(R Z3179 u54 54),Z7532,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z895,Z5046,Z895,Z895⟩,⟨Z1624,Z5857,Z1624,Z1624⟩,⟨(R u112 Z2387 112),Z6867,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3397,Z7672,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z161,Z3716,Z161,Z161⟩,⟨(R u118 Z1137 118),Z5234,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R Z1950 u34 34) u54 54),Z6246,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R (R Z2809 u51 51) u53 53),Z7055,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z335,Z4751,Z335,Z335⟩,⟨(R u89 Z1287 89),Z5488,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u112 Z2076 112),Z6572,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3034,Z7336,Z3034,Z3034⟩⟩,⟨⟨(R u10 Z580 10),Z4913,(R u10 Z580 10),(R u10 Z580 10)⟩,⟨(R u89 Z1499 89),Z5706,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2269 112),Z6739,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3248,(R (R Z7553 u52 52) u116 116),Z3248,Z3248⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5078,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1656 96),Z5974,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2430 112),(R (R Z6895 u52 52) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3441,Z7779,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3827,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1169,Z5263,Z1169,Z1169⟩,⟨Z1988,Z6350,Z1988,Z1988⟩,⟨Z2837,Z7093,Z2837,Z2837⟩⟩,⟨⟨Z377,Z4777,Z377,Z377⟩,⟨(R u89 Z1340 89),Z5538,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u10 Z2140 10),(R (R Z6607 u52 52) u116 116),(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨(R Z3078 u52 52),Z7375,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z671,Z4941,Z671,Z671⟩,⟨(R u96 Z1546 96),Z5746,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u13 Z2313 13),Z6799,(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7602,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z997,Z5113,Z997,Z997⟩,⟨Z1798,Z6046,Z1798,Z1798⟩,⟨(R u112 Z2478 112),Z6950,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3506,Z7801,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z263,Z3862,Z263,Z263⟩,⟨Z1193,Z5298,Z1193,Z1193⟩,⟨Z2016,Z6404,Z2016,Z2016⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7144,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R u10 Z470 10),Z4818,(R u10 Z470 10),(R u10 Z470 10)⟩,⟨(R u89 Z1398 89),Z5573,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2205,(R (R Z6658 u52 52) u116 116),Z2205,Z2205⟩,⟨Z3138,Z7489,Z3138,Z3138⟩⟩,⟨⟨Z768,Z4998,Z768,Z768⟩,⟨(R u32 Z1577 32),Z5828,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2349 48),Z6848,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3333,Z7652,Z3333,Z3333⟩⟩,⟨⟨Z1044,Z5164,Z1044,Z1044⟩,⟨(R u98 Z1845 98),Z6089,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2614 113),(R (R Z6976 u52 52) u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3613,Z7827,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3618,Z7832,(R u65 Z24 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5172,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u98 Z1857 98),Z6100,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7001,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R Z270 u5 5),Z3869,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1198,Z5304,Z1198,Z1198⟩,⟨Z2021,Z6422,Z2021,Z2021⟩,⟨(R u50 Z2957 50),Z7154,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R u10 Z477 10),Z4825,(R u10 Z477 10),(R u10 Z477 10)⟩,⟨Z1403,Z5581,Z1403,Z1403⟩,⟨Z2223,(R (R Z6668 u52 52) u116 116),Z2223,Z2223⟩,⟨Z3146,Z7497,Z3146,Z3146⟩⟩,⟨⟨Z775,Z5015,Z775,Z775⟩,⟨(R u32 Z1582 32),Z5833,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),Z6854,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3351,Z7658,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1116,Z5206,Z1116,Z1116⟩,⟨(R Z1918 u97 97),Z6154,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u118 Z2780 118),Z7020,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z309,Z3886,Z309,Z309⟩,⟨(R u96 Z1236 96),Z5397,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),Z6468,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2999,Z7317,Z2999,Z2999⟩⟩,⟨⟨Z557,Z4889,Z557,Z557⟩,⟨(R u96 Z1450 96),Z5681,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2240,Z6718,Z2240,Z2240⟩,⟨(R u118 Z3189 118),Z7538,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z904 u17 17),Z5059,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u96 Z1645 96),Z5870,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),(R (R Z6873 u52 52) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3418,Z7682,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z172,Z3760,Z172,Z172⟩,⟨Z1148,Z5250,Z1148,Z1148⟩,⟨(R u98 Z1957 98),Z6266,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2820,(R (R Z7062 u52 52) u116 116),Z2820,Z2820⟩⟩,⟨⟨Z346,Z4758,Z346,Z346⟩,⟨(R u89 Z1299 89),Z5513,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6586,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3044,Z7362,Z3044,Z3044⟩⟩,⟨⟨(R Z614 u74 74),Z4923,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u89 Z1510 89),Z5727,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2280 112),Z6766,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3257,Z7563,Z3257,Z3257⟩⟩,⟨⟨Z972,Z5091,Z972,Z972⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5998,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2435 112),Z6920,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3449,(R (R Z7785 u52 52) u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3832,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1180,Z5277,Z1180,Z1180⟩,⟨Z1996,Z6370,Z1996,Z1996⟩,⟨(R (R Z2866 u52 52) u54 54),(R (R Z7101 u52 52) u116 116),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z385,Z4786,Z385,Z385⟩,⟨Z1360,Z5550,Z1360,Z1360⟩,⟨Z2168,Z6624,Z2168,Z2168⟩,⟨(R Z3104 u116 116),Z7382,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4960,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1557 96),Z5785,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2329,Z6805,Z2329,Z2329⟩,⟨Z3319,Z7611,Z3319,Z3319⟩⟩,⟨⟨Z1021,Z5136,Z1021,Z1021⟩,⟨Z1811,Z6066,Z1811,Z1811⟩,⟨(R u112 Z2483 112),Z6957,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3522,(R (R Z7807 u52 52) u116 116),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3645,(R (R Z7840 u52 52) u116 116),(R u1 Z36 1)⟩,⟨Z1077,Z5181,Z1077,Z1077⟩,⟨Z1873,Z6118,Z1873,Z1873⟩,⟨(R u113 Z2718 113),Z7006,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z281,Z3873,Z281,Z281⟩,⟨(R u32 Z1203 32),Z5309,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2025,Z6434,Z2025,Z2025⟩,⟨(R u50 Z2963 50),(R (R Z7160 u52 52) u116 116),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨(R u10 (R Z484 u9 9) 10),Z4853,(R u10 (R Z484 u9 9) 10),(R u10 (R Z484 u9 9) 10)⟩,⟨(R u32 Z1418 32),Z5603,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2228,Z6694,Z2228,Z2228⟩,⟨Z3153,Z7504,Z3153,Z3153⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5035,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1602 96),Z5841,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2364 48),Z6859,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3375,Z7663,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3684,Z139,Z139⟩,⟨Z1126,Z5221,Z1126,Z1126⟩,⟨(R Z1923 u97 97),Z6162,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u118 (R Z2785 u114 114) 118),(R (R Z7025 u52 52) u116 116),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4739,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1244 96),Z5414,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),Z6480,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3018,Z7325,Z3018,Z3018⟩⟩,⟨⟨Z561,Z4903,Z561,Z561⟩,⟨(R u96 Z1457 96),Z5692,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2249 48),Z6724,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u118 Z3201 118),Z7543,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5065,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1649 96),Z5903,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),Z6883,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3428,(R (R Z7770 u52 52) u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z176,Z3764,Z176,Z176⟩,⟨Z1154,Z5254,Z1154,Z1154⟩,⟨(R u98 Z1963 98),Z6278,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2829,Z7082,Z2829,Z2829⟩⟩,⟨⟨Z350,Z4767,Z350,Z350⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5525,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2116,Z6596,Z2116,Z2116⟩,⟨Z3048,Z7367,Z3048,Z3048⟩⟩,⟨⟨(R u13 Z622 13),Z4930,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u32 Z1521 32),Z5738,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),(R (R Z6773 u52 52) u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3261,Z7571,Z3261,Z3261⟩⟩,⟨⟨(R Z984 u81 81),Z5101,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1770,(R (R Z6008 u52 52) u116 116),Z1770,Z1770⟩,⟨(R u48 Z2471 48),(R (R Z6926 u52 52) u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3467,Z7793,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3855,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1186,Z5287,Z1186,Z1186⟩,⟨Z2006,Z6386,Z2006,Z2006⟩,⟨(R Z2891 u116 116),(R (R Z7112 u52 52) u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z401,Z4796,Z401,Z401⟩,⟨Z1385,Z5563,Z1385,Z1385⟩,⟨(R Z2185 u74 74),(R (R Z6632 u52 52) u116 116),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3115,(R (R Z7387 u52 52) u116 116),Z3115,Z3115⟩⟩,⟨⟨Z724,Z4973,Z724,Z724⟩,⟨(R u96 Z1561 96),Z5816,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2338,Z6816,Z2338,Z2338⟩,⟨Z3323,Z7617,Z3323,Z3323⟩⟩,⟨⟨Z1036,Z5143,Z1036,Z1036⟩,⟨(R Z1815 u97 97),Z6076,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2511 113),Z6967,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3531,Z7815,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3654,Z7851,(R u1 Z41 1)⟩,⟨Z1088,Z5185,Z1088,Z1088⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6134,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2725 113),(R (R Z7010 u52 52) u116 116),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z293,Z3877,Z293,Z293⟩,⟨(R u32 Z1212 32),Z5338,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2029,Z6442,Z2029,Z2029⟩,⟨Z2985,Z7170,Z2985,Z2985⟩⟩,⟨⟨Z522,Z4864,Z522,Z522⟩,⟨(R u32 Z1426 32),Z5642,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2232,Z6702,Z2232,Z2232⟩,⟨Z3157,Z7510,Z3157,Z3157⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5043,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1606 96),Z5853,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2378 112),(R (R Z6863 u52 52) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3393,(R (R Z7667 u52 52) u116 116),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z158,Z3703,Z158,Z158⟩,⟨(R u118 Z1130 118),Z5229,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R (R Z1945 u34 34) u54 54),Z6238,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨Z2796,Z7034,Z2796,Z2796⟩⟩,⟨⟨Z329,Z4745,Z329,Z329⟩,⟨(R u89 Z1283 89),Z5483,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u112 Z2071 112),Z6488,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3030,Z7331,Z3030,Z3030⟩⟩,⟨⟨Z565,Z4909,Z565,Z565⟩,⟨(R u13 Z1480 13),Z5700,(R u13 Z1480 13),(R u13 Z1480 13)⟩,⟨(R u48 Z2259 48),Z6729,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3234,Z7548,Z3234,Z3234⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5070,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1653 96),Z5958,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),Z6892,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3436,Z7775,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z186,Z3823,Z186,Z186⟩,⟨Z1164,Z5259,Z1164,Z1164⟩,⟨Z1977,Z6288,Z1977,Z1977⟩,⟨Z2834,Z7088,Z2834,Z2834⟩⟩,⟨⟨Z354,Z4773,Z354,Z354⟩,⟨(R u89 Z1335 89),Z5534,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2134 u97 97),Z6604,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z3074 u52 52),(R (R Z7371 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z4935,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R u32 Z1532 32),Z5743,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u13 Z2308 13),Z6794,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7597,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z989,Z5108,Z989,Z989⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6028,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z6931,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3501,(R (R Z7797 u52 52) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z260,Z3859,Z260,Z260⟩,⟨Z1190,Z5291,Z1190,Z1190⟩,⟨Z2013,Z6398,Z2013,Z2013⟩,⟨(R u113 (R u89 Z2928 89) 113),(R (R Z7139 u52 52) u116 116),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4814,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨Z1394,Z5570,Z1394,Z1394⟩,⟨Z2202,Z6648,Z2202,Z2202⟩,⟨(R (R Z3130 u53 53) u57 57),Z7395,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u13 Z740 13),Z4994,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u32 Z1574 32),Z5825,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2345 u77 77),Z6825,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3327,(R (R Z7622 u52 52) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R Z1040 u116 116),Z5147,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1827,(R (R Z6080 u52 52) u116 116),Z1827,Z1827⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6973,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3575,(R (R Z7820 u52 52) u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3661,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1093 u81 81),Z5194,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1906,Z6142,Z1906,Z1906⟩,⟨(R u118 Z2770 118),Z7015,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R Z298 u66 66),Z3881,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1221 32),Z5362,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),Z6458,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2994 u114 114),Z7312,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4876,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5658,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2236,Z6712,Z2236,Z2236⟩,⟨(R Z3180 u54 54),(R (R Z7533 u52 52) u116 116),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u50 Z896 50),Z5053,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u32 Z1636 32),Z5859,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2388 112),Z6868,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3399,(R (R Z7674 u52 52) u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3719,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u118 Z1139 118),Z5236,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u98 Z1951 98),Z6258,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7056,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z340,Z4752,Z340,Z340⟩,⟨(R u89 Z1290 89),Z5502,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2083,Z6574,Z2083,Z2083⟩,⟨Z3035,(R (R Z7337 u52 52) u116 116),Z3035,Z3035⟩⟩,⟨⟨Z590,Z4915,Z590,Z590⟩,⟨Z1501,Z5707,Z1501,Z1501⟩,⟨(R u112 Z2273 112),Z6740,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3249,(R (R Z7554 u52 52) u116 116),Z3249,Z3249⟩⟩,⟨⟨Z967,Z5080,Z967,Z967⟩,⟨(R u96 Z1657 96),Z5978,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2431 112),Z6897,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3443,Z7780,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3828,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1173,Z5264,Z1173,Z1173⟩,⟨Z1989,Z6354,Z1989,Z1989⟩,⟨Z2838,Z7094,Z2838,Z2838⟩⟩,⟨⟨Z378,Z4778,Z378,Z378⟩,⟨(R u89 Z1342 89),Z5540,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u10 Z2143 10),(R (R Z6608 u52 52) u116 116),(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨Z3081,Z7376,Z3081,Z3081⟩⟩,⟨⟨(R u13 (R u10 Z676 10) 13),Z4946,(R u13 (R u10 Z676 10) 13),(R u13 (R u10 Z676 10) 13)⟩,⟨(R u96 Z1547 96),Z5749,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u13 Z2314 13),(R (R Z6800 u52 52) u116 116),(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7604,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z1015 u52 52),Z5114,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1799,Z6048,Z1799,Z1799⟩,⟨(R u112 Z2479 112),Z6951,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3515,Z7802,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z265,Z3863,Z265,Z265⟩,⟨Z1194,Z5299,Z1194,Z1194⟩,⟨Z2017,Z6414,Z2017,Z2017⟩,⟨(R u113 Z2936 113),Z7145,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u10 Z471 10),Z4819,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u89 Z1399 89),Z5574,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2209,(R (R Z6660 u52 52) u116 116),Z2209,Z2209⟩,⟨Z3139,Z7492,Z3139,Z3139⟩⟩,⟨⟨(R Z771 u77 77),Z4999,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u32 Z1578 32),Z5829,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),Z6849,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3335,Z7653,Z3335,Z3335⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5166,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u98 Z1846 98),Z6091,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2615 113),Z6978,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3614,Z7828,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R (R Z7837 u52 52) u116 116),(R u65 Z25 65)⟩,⟨Z1070,Z5173,Z1070,Z1070⟩,⟨(R u98 Z1859 98),Z6106,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7002,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R Z272 u5 5),Z3870,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1199,Z5305,Z1199,Z1199⟩,⟨Z2022,Z6424,Z2022,Z2022⟩,⟨Z2958,Z7156,Z2958,Z2958⟩⟩,⟨⟨(R u10 (R Z480 u9 9) 10),Z4839,(R u10 (R Z480 u9 9) 10),(R u10 (R Z480 u9 9) 10)⟩,⟨Z1404,Z5583,Z1404,Z1404⟩,⟨Z2224,(R (R Z6670 u52 52) u116 116),Z2224,Z2224⟩,⟨Z3147,Z7499,Z3147,Z3147⟩⟩,⟨⟨Z777,Z5030,Z777,Z777⟩,⟨(R u96 Z1599 96),Z5834,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),Z6855,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3352,Z7659,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1119 u54 54),Z5208,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R Z1919 u97 97),Z6156,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7021,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z310,Z4733,Z310,Z310⟩,⟨(R u96 Z1238 96),Z5402,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),(R (R Z6470 u52 52) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3005,Z7318,Z3005,Z3005⟩⟩,⟨⟨Z558,Z4897,Z558,Z558⟩,⟨(R u96 Z1451 96),Z5685,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2241,Z6719,Z2241,Z2241⟩,⟨Z3191,Z7539,Z3191,Z3191⟩⟩,⟨⟨Z920,Z5060,Z920,Z920⟩,⟨(R u96 Z1646 96),Z5871,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2404 48),Z6878,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3420,Z7683,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z173,Z3761,Z173,Z173⟩,⟨Z1149,Z5251,Z1149,Z1149⟩,⟨(R u118 Z1958 118),Z6268,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2823,Z7064,Z2823,Z2823⟩⟩,⟨⟨Z347,Z4760,Z347,Z347⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5520,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6588,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3045,Z7363,Z3045,Z3045⟩⟩,⟨⟨Z616,Z4926,Z616,Z616⟩,⟨(R Z1516 u77 77),Z5728,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u112 Z2281 112),Z6770,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3258,Z7565,Z3258,Z3258⟩⟩,⟨⟨Z979,Z5096,Z979,Z979⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5999,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2436 112),Z6923,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3460,(R (R Z7786 u52 52) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3852,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1181,Z5280,Z1181,Z1181⟩,⟨Z2001,Z6374,Z2001,Z2001⟩,⟨(R u118 Z2869 118),Z7103,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z386,Z4788,Z386,Z386⟩,⟨Z1369,Z5559,Z1369,Z1369⟩,⟨(R u98 Z2170 98),Z6626,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3105,(R (R Z7384 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4967,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1558 96),Z5788,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2332,Z6811,Z2332,Z2332⟩,⟨Z3320,(R (R Z7612 u52 52) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z1023,Z5137,Z1023,Z1023⟩,⟨(R Z1812 u97 97),Z6070,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2484 112),Z6958,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3524,Z7812,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3647,(R (R Z7841 u52 52) u116 116),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1078,Z5182,Z1078,Z1078⟩,⟨(R (R Z1893 u5 5) u33 33),Z6120,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2719 113),Z7007,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z282,Z3874,Z282,Z282⟩,⟨(R u32 Z1206 32),Z5312,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2026,Z6436,Z2026,Z2026⟩,⟨(R u50 Z2966 50),(R (R Z7161 u52 52) u116 116),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z512,Z4854,Z512,Z512⟩,⟨(R u32 Z1419 32),Z5628,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2229,Z6696,Z2229,Z2229⟩,⟨Z3154,Z7505,Z3154,Z3154⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5036,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1603 96),Z5842,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2375 112),Z6860,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3384,Z7664,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z141,Z3697,Z141,Z141⟩,⟨Z1127,Z5223,Z1127,Z1127⟩,⟨Z1924,Z6164,Z1924,Z1924⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z7026 u52 52) u116 116),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4740,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1245 96),Z5417,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),Z6482,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7326 u52 52) u116 116),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z562,Z4904,Z562,Z562⟩,⟨(R u96 Z1458 96),Z5693,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2253 48),(R (R Z6725 u52 52) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3207,Z7544,Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5066,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1650 96),(R (R Z5930 u52 52) u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),Z6885,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3430,Z7772,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z177,Z3820,Z177,Z177⟩,⟨Z1160,Z5255,Z1160,Z1160⟩,⟨(R u118 (R u98 Z1967 98) 118),Z6280,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨Z2830,Z7083,Z2830,Z2830⟩⟩,⟨⟨Z351,Z4768,Z351,Z351⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5526,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R Z2130 u97 97),Z6598,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3049,Z7368,Z3049,Z3049⟩⟩,⟨⟨(R u13 Z628 13),Z4931,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u32 Z1522 32),Z5739,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,Z6775,Z2295,Z2295⟩,⟨Z3262,(R (R Z7572 u52 52) u116 116),Z3262,Z3262⟩⟩,⟨⟨(R Z985 u81 81),Z5103,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6014,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2472 112),Z6928,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3488,Z7794,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z244 u77 77),Z3856,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1187,Z5288,Z1187,Z1187⟩,⟨Z2007,Z6388,Z2007,Z2007⟩,⟨(R u113 Z2921 113),Z7116,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z403,Z4797,Z403,Z403⟩,⟨(R u89 Z1388 89),Z5564,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2189,Z6638,Z2189,Z2189⟩,⟨Z3121,Z7392,Z3121,Z3121⟩⟩,⟨⟨(R u13 Z735 13),Z4975,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨Z1570,Z5817,Z1570,Z1570⟩,⟨Z2342,Z6820,Z2342,Z2342⟩,⟨Z3324,(R (R Z7619 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R Z1037 u116 116),Z5144,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1817 u97 97),(R (R Z6077 u52 52) u116 116),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2512 113),Z6968,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3540,Z7816,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3656,Z7852,(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z1089 u81 81),Z5186,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1899,Z6136,Z1899,Z1899⟩,⟨(R u113 Z2726 113),Z7012,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z294 u66 66),Z3878,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1215 32),Z5356,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2032 48),Z6444,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2988,Z7307,Z2988,Z2988⟩⟩,⟨⟨Z531,Z4866,Z531,Z531⟩,⟨(R u32 Z1430 32),Z5649,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2233,Z6704,Z2233,Z2233⟩,⟨Z3158,Z7511,Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5044,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1607 96),Z5855,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2385 112),Z6865,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3394,Z7669,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z159,Z3704,Z159,Z159⟩,⟨(R u118 Z1131 118),Z5230,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z1946 u34 34),Z6242,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2797,Z7035,Z2797,Z2797⟩⟩,⟨⟨Z330,Z4746,Z330,Z330⟩,⟨(R u89 Z1284 89),Z5484,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2073 112),Z6492,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3032,Z7334,Z3032,Z3032⟩⟩,⟨⟨(R u10 Z567 10),Z4910,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u13 Z1486 13),Z5701,(R u13 Z1486 13),(R u13 Z1486 13)⟩,⟨(R u48 Z2260 48),Z6730,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3235,Z7550,Z3235,Z3235⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5071,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1654 96),Z5960,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),Z6893,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3437,(R (R Z7776 u52 52) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z187,Z3824,Z187,Z187⟩,⟨Z1165,Z5261,Z1165,Z1165⟩,⟨Z1978,Z6290,Z1978,Z1978⟩,⟨Z2835,(R (R Z7089 u52 52) u116 116),Z2835,Z2835⟩⟩,⟨⟨Z360,Z4775,Z360,Z360⟩,⟨(R u89 Z1337 89),Z5536,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2135 u97 97),(R (R Z6605 u52 52) u116 116),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3075,Z7373,Z3075,Z3075⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z4936,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R u32 Z1534 32),Z5744,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u13 Z2311 13),Z6797,(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7599 u52 52) u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z992,Z5109,Z992,Z992⟩,⟨Z1796,Z6030,Z1796,Z1796⟩,⟨(R u112 Z2476 112),Z6946,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3503,Z7799,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z261,Z3860,Z261,Z261⟩,⟨Z1191,Z5292,Z1191,Z1191⟩,⟨Z2014,Z6400,Z2014,Z2014⟩,⟨(R u113 Z2930 113),Z7141,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4816,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,Z5571,Z1395,Z1395⟩,⟨Z2203,Z6650,Z2203,Z2203⟩,⟨(R (R Z3131 u53 53) u57 57),Z7396,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z749,Z4995,Z749,Z749⟩,⟨(R u32 Z1575 32),Z5826,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2346 u77 77),Z6826,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3328,Z7628,Z3328,Z3328⟩⟩,⟨⟨(R Z1041 u116 116),Z5151,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1843 u52 52),Z6086,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2612 113),Z6974,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3577,(R (R Z7821 u52 52) u116 116),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3663,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1094 u81 81),Z5196,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1907,Z6144,Z1907,Z1907⟩,⟨(R u118 Z2774 118),(R (R Z7016 u52 52) u116 116),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z299 u66 66),Z3882,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1229 96),Z5390,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),Z6460,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2996 u114 114),Z7313,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z548,Z4878,Z548,Z548⟩,⟨(R u96 Z1444 96),Z5661,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2237,Z6713,Z2237,Z2237⟩,⟨Z3181,Z7535,Z3181,Z3181⟩⟩,⟨⟨(R u50 Z898 50),Z5055,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u32 Z1642 32),Z5862,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2389 112),(R (R Z6870 u52 52) u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3412,(R (R Z7675 u52 52) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3756,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u118 Z1140 118),Z5239,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1953 118),Z6260,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R (R Z2813 u51 51) u53 53),Z7059,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z341,Z4754,Z341,Z341⟩,⟨(R u89 Z1292 89),Z5505,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6576,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3041,Z7339,Z3041,Z3041⟩⟩,⟨⟨Z600,Z4916,Z600,Z600⟩,⟨(R u89 Z1503 89),Z5720,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2274 112),Z6741,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3250,(R (R Z7555 u52 52) u116 116),Z3250,Z3250⟩⟩,⟨⟨Z968,Z5082,Z968,Z968⟩,⟨(R u96 Z1658 96),Z5982,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),Z6898,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3445,Z7781,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3829,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1175,Z5265,Z1175,Z1175⟩,⟨Z1990,Z6365,Z1990,Z1990⟩,⟨Z2839,Z7098,Z2839,Z2839⟩⟩,⟨⟨Z379,Z4779,Z379,Z379⟩,⟨Z1348,Z5541,Z1348,Z1348⟩,⟨(R u10 Z2146 10),Z6614,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨(R Z3099 u116 116),(R (R Z7377 u52 52) u116 116),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u13 (R u10 Z677 10) 13),Z4947,(R u13 (R u10 Z677 10) 13),(R u13 (R u10 Z677 10) 13)⟩,⟨(R u96 Z1548 96),Z5764,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u13 Z2315 13),Z6802,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7605,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1016,Z5116,Z1016,Z1016⟩,⟨Z1800,Z6050,Z1800,Z1800⟩,⟨(R u112 Z2480 112),Z6952,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3517,(R (R Z7804 u52 52) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z267,Z3864,Z267,Z267⟩,⟨Z1195,Z5301,Z1195,Z1195⟩,⟨Z2018,Z6416,Z2018,Z2018⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R Z7146 u52 52) u116 116),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R u10 Z472 10),Z4820,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u89 Z1400 89),Z5575,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2214,(R (R Z6662 u52 52) u116 116),Z2214,Z2214⟩,⟨Z3141,Z7493,Z3141,Z3141⟩⟩,⟨⟨(R Z772 u77 77),Z5000,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u32 Z1579 32),Z5830,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2351 48),(R (R Z6850 u52 52) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3337,(R (R Z7654 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5167,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u98 Z1848 98),Z6092,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2616 113),Z6979,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3615,Z7829,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3620,(R (R Z7838 u52 52) u116 116),(R u65 Z28 65)⟩,⟨Z1071,Z5177,Z1071,Z1071⟩,⟨(R Z1869 u116 116),Z6108,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z7003 u52 52) u116 116),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z276,Z3871,Z276,Z276⟩,⟨Z1200,Z5306,Z1200,Z1200⟩,⟨Z2023,(R (R Z6426 u52 52) u116 116),Z2023,Z2023⟩,⟨Z2959,Z7157,Z2959,Z2959⟩⟩,⟨⟨(R u10 (R Z481 u9 9) 10),Z4842,(R u10 (R Z481 u9 9) 10),(R u10 (R Z481 u9 9) 10)⟩,⟨Z1406,Z5585,Z1406,Z1406⟩,⟨Z2226,(R (R Z6672 u52 52) u116 116),Z2226,Z2226⟩,⟨Z3151,Z7500,Z3151,Z3151⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5032,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1600 96),Z5836,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),Z6856,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3359,Z7660,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3672,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1122,Z5211,Z1122,Z1122⟩,⟨(R Z1920 u97 97),Z6158,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R (R Z7023 u52 52) u116 116),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z320,Z4734,Z320,Z320⟩,⟨(R u96 Z1241 96),Z5406,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),(R (R Z6472 u52 52) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3006,Z7319,Z3006,Z3006⟩⟩,⟨⟨Z559,Z4900,Z559,Z559⟩,⟨(R u96 Z1452 96),Z5686,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2242,Z6722,Z2242,Z2242⟩,⟨(R u118 Z3192 118),(R (R Z7540 u52 52) u116 116),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5061,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1647 96),Z5872,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),Z6879,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3424,Z7685,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z174,Z3762,Z174,Z174⟩,⟨Z1151,Z5252,Z1151,Z1151⟩,⟨(R u118 Z1960 118),(R (R Z6270 u52 52) u116 116),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2827,Z7066,Z2827,Z2827⟩⟩,⟨⟨Z348,Z4761,Z348,Z348⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5522,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2110,Z6590,Z2110,Z2110⟩,⟨Z3046,(R (R Z7364 u52 52) u116 116),Z3046,Z3046⟩⟩,⟨⟨(R Z617 u74 74),Z4927,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1519,Z5730,Z1519,Z1519⟩,⟨(R u112 Z2285 112),Z6771,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3259,Z7566,Z3259,Z3259⟩⟩,⟨⟨Z980,Z5097,Z980,Z980⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6002,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2437 112),Z6924,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3463,Z7791,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3853,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1184,Z5285,Z1184,Z1184⟩,⟨Z2002,(R (R Z6378 u52 52) u116 116),Z2002,Z2002⟩,⟨(R u118 Z2870 118),Z7109,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z391,Z4792,Z391,Z391⟩,⟨Z1380,Z5560,Z1380,Z1380⟩,⟨(R u98 Z2176 98),Z6628,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3108,(R (R Z7385 u52 52) u116 116),Z3108,Z3108⟩⟩,⟨⟨(R Z721 u77 77),Z4971,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1559 96),Z5810,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2333,(R (R Z6812 u52 52) u116 116),Z2333,Z2333⟩,⟨Z3321,Z7614,Z3321,Z3321⟩⟩,⟨⟨Z1027,Z5139,Z1027,Z1027⟩,⟨(R Z1813 u97 97),Z6072,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2485 112),Z6964,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3525,Z7813,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3649,(R (R Z7842 u52 52) u116 116),(R u1 Z38 1)⟩,⟨Z1082,Z5183,Z1082,Z1082⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6122,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2720 113),Z7008,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z283,Z3875,Z283,Z283⟩,⟨(R u32 Z1209 32),Z5332,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2027,Z6438,Z2027,Z2027⟩,⟨Z2978,(R (R Z7162 u52 52) u116 116),Z2978,Z2978⟩⟩,⟨⟨Z518,Z4860,Z518,Z518⟩,⟨(R u32 Z1420 32),Z5631,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2230,Z6698,Z2230,Z2230⟩,⟨Z3155,(R (R Z7506 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5041,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1604 96),Z5849,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2376 112),Z6861,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3385,Z7665,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z154,Z3699,Z154,Z154⟩,⟨(R u118 Z1128 118),Z5227,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1928,Z6166,Z1928,Z1928⟩,⟨Z2787,Z7031,Z2787,Z2787⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4743,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1247 96),Z5422,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),Z6484,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7328,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z563,Z4905,Z563,Z563⟩,⟨Z1466,Z5694,Z1466,Z1466⟩,⟨(R u48 Z2254 48),Z6727,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3211,Z7545,Z3211,Z3211⟩⟩,⟨⟨Z936,Z5067,Z936,Z936⟩,⟨(R u96 Z1651 96),Z5954,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),Z6887,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3432,Z7773,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z184,Z3821,Z184,Z184⟩,⟨Z1161,Z5256,Z1161,Z1161⟩,⟨(R u98 Z1968 98),Z6284,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2831,Z7086,Z2831,Z2831⟩⟩,⟨⟨Z352,Z4769,Z352,Z352⟩,⟨Z1307,Z5529,Z1307,Z1307⟩,⟨(R Z2131 u97 97),Z6600,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3050,Z7369,Z3050,Z3050⟩⟩,⟨⟨(R u13 Z634 13),Z4932,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u32 Z1523 32),Z5741,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u13 Z2302 13),Z6777,(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨Z3264,Z7574,Z3264,Z3264⟩⟩,⟨⟨(R Z986 u81 81),Z5106,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6022,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),Z6929,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3495,Z7795,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z247,Z3857,Z247,Z247⟩,⟨Z1188,Z5289,Z1188,Z1188⟩,⟨Z2009,Z6394,Z2009,Z2009⟩,⟨(R u113 Z2924 113),Z7137,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z404,Z4799,Z404,Z404⟩,⟨(R u89 Z1389 89),Z5565,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2193,Z6640,Z2193,Z2193⟩,⟨(R (R Z3126 u53 53) u57 57),Z7393,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u13 Z738 13),Z4986,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1572,Z5823,Z1572,Z1572⟩,⟨(R Z2343 u77 77),Z6822,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3325,(R (R Z7620 u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z1038 u116 116),Z5145,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1818,(R (R Z6078 u52 52) u116 116),Z1818,Z1818⟩,⟨(R u113 Z2515 113),Z6969,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3543,Z7817,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3658,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1090 u81 81),Z5189,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1901,Z6138,Z1901,Z1901⟩,⟨(R u118 Z2764 118),Z7013,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R Z295 u66 66),Z3879,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1218 32),Z5357,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),Z6446,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2991,Z7308,Z2991,Z2991⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4867,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z5652,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2234,Z6708,Z2234,Z2234⟩,⟨Z3164,Z7531,Z3164,Z3164⟩⟩,⟨⟨Z883,Z5045,Z883,Z883⟩,⟨(R u96 Z1608 96),Z5856,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2386 112),Z6866,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3395,Z7670,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z160,Z3706,Z160,Z160⟩,⟨(R u118 Z1134 118),Z5231,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z1948 u54 54),Z6244,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2807,Z7054,Z2807,Z2807⟩⟩,⟨⟨Z333,Z4750,Z333,Z333⟩,⟨(R u89 Z1286 89),Z5487,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u112 Z2074 112),Z6570,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3033,Z7335,Z3033,Z3033⟩⟩,⟨⟨(R u10 Z579 10),Z4911,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u89 Z1497 89),Z5704,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2261 48),Z6734,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3236,Z7551,Z3236,Z3236⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5072,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1655 96),Z5966,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),Z6894,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3439,Z7778,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3825,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1167,Z5262,Z1167,Z1167⟩,⟨Z1984,Z6292,Z1984,Z1984⟩,⟨Z2836,Z7091,Z2836,Z2836⟩⟩,⟨⟨Z374,Z4776,Z374,Z374⟩,⟨(R u89 Z1338 89),Z5537,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2136,(R (R Z6606 u52 52) u116 116),Z2136,Z2136⟩,⟨(R Z3077 u52 52),Z7374,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z4940,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u32 Z1535 32),Z5745,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2312,Z6798,Z2312,Z2312⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7601,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z995,Z5111,Z995,Z995⟩,⟨Z1797,Z6038,Z1797,Z1797⟩,⟨(R u112 Z2477 112),Z6947,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3505,Z7800,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z262,Z3861,Z262,Z262⟩,⟨Z1192,Z5293,Z1192,Z1192⟩,⟨Z2015,Z6402,Z2015,Z2015⟩,⟨(R u113 Z2933 113),Z7143,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4817,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1397 89),Z5572,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2204,Z6652,Z2204,Z2204⟩,⟨Z3135,Z7397,Z3135,Z3135⟩⟩,⟨⟨Z767,Z4996,Z767,Z767⟩,⟨(R u32 Z1576 32),Z5827,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2347 u77 77),Z6827,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3331,Z7629,Z3331,Z3331⟩⟩,⟨⟨Z1042,Z5160,Z1042,Z1042⟩,⟨(R (R Z1844 u34 34) u52 52),Z6088,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u113 Z2613 113),Z6975,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3579,(R (R Z7822 u52 52) u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3665,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,Z5201,Z1095,Z1095⟩,⟨Z1911,(R (R Z6146 u52 52) u116 116),Z1911,Z1911⟩,⟨(R u118 Z2775 118),Z7018,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z300,Z3883,Z300,Z300⟩,⟨(R u96 Z1232 96),Z5395,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),Z6462,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2997 u114 114),(R (R Z7314 u52 52) u116 116),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z551,Z4882,Z551,Z551⟩,⟨(R u96 Z1445 96),Z5671,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2238,Z6715,Z2238,Z2238⟩,⟨(R Z3182 u54 54),Z7536,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u50 Z899 50),Z5056,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1643 96),Z5865,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2390 112),(R (R Z6871 u52 52) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3415,(R (R Z7676 u52 52) u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3758,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u118 Z1141 118),Z5242,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u98 Z1955 98),Z6262,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2818,Z7060,Z2818,Z2818⟩⟩,⟨⟨Z342,Z4755,Z342,Z342⟩,⟨(R u89 Z1293 89),Z5507,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6578 u52 52) u116 116),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3042,Z7340,Z3042,Z3042⟩⟩,⟨⟨(R Z612 u74 74),Z4920,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u89 Z1505 89),Z5724,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2275 112),(R (R Z6742 u52 52) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3251,(R (R Z7556 u52 52) u116 116),Z3251,Z3251⟩⟩,⟨⟨Z969,Z5087,Z969,Z969⟩,⟨(R u98 Z1749 98),Z5994,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2433 112),Z6918,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3446,(R (R Z7783 u52 52) u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3830,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1177,Z5266,Z1177,Z1177⟩,⟨Z1993,Z6366,Z1993,Z1993⟩,⟨Z2840,Z7099,Z2840,Z2840⟩⟩,⟨⟨Z380,Z4783,Z380,Z380⟩,⟨Z1351,Z5543,Z1351,Z1351⟩,⟨(R u98 Z2164 98),Z6616,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3101,Z7379,Z3101,Z3101⟩⟩,⟨⟨(R u13 (R u10 Z678 10) 13),Z4950,(R u13 (R u10 Z678 10) 13),(R u13 (R u10 Z678 10) 13)⟩,⟨(R u96 Z1549 96),Z5767,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2326,Z6803,Z2326,Z2326⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7606 u52 52) u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1017,Z5122,Z1017,Z1017⟩,⟨Z1801,Z6054,Z1801,Z1801⟩,⟨(R u112 Z2481 112),(R (R Z6953 u52 52) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3519,(R (R Z7805 u52 52) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3866,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1196,Z5302,Z1196,Z1196⟩,⟨Z2019,Z6418,Z2019,Z2019⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7151,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R u10 Z475 10),Z4821,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u89 Z1401 89),Z5576,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2217,(R (R Z6664 u52 52) u116 116),Z2217,Z2217⟩,⟨Z3143,Z7494,Z3143,Z3143⟩⟩,⟨⟨(R Z773 u77 77),Z5001,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u32 Z1580 32),Z5831,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),Z6852,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3339,Z7656,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5170,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1851,Z6094,Z1851,Z1851⟩,⟨(R u113 Z2617 113),Z6980,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3616,Z7830,Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40107 ok40107)
