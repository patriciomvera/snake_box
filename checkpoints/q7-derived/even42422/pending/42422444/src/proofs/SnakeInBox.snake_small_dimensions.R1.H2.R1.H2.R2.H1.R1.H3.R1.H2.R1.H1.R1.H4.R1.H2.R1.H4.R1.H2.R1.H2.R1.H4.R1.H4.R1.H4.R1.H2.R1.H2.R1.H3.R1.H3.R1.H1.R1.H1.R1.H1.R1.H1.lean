import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s41236 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 3522845) (lf 1125991174495322138) (lf 1335435)) (node (lf 105015105872015) (lf 954870334661230632) (lf 9224281871739832057924) (lf 105015105872015)) (node (lf 100344827939109294114897932) (lf 9298113862040845713436) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1990851) (lf 17248600134) (lf 1990851) (lf 1990851))) (node (node (lf 927837191354318991) (lf 3195211) (lf 747687700915863588) (lf 927837191354318991)) (node (lf 16577454263) (lf 1080963977066709046) (lf 9224480056511715786868) (lf 16577454263)) (node (lf 16174948553) (lf 7600959370658021179432) (lf 16174948553) (lf 16174948553)) (node (lf 13577380161132188794928) (lf 909801896485994504) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 6107160603) (lf 3473785) (lf 945847186716246054) (lf 6107160603)) (node (lf 1564735) (lf 1117012565295038554) (lf 1564735) (lf 1564735)) (node (lf 14967038151) (lf 9298113871936450363438) (lf 14967038151) (lf 14967038151)) (node (lf 140204310323415) (lf 9076545758776975998988) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 57727112224777) (lf 1080953530968047640) (lf 1126015363751493674) (lf 57727112224777)) (node (lf 179226167328839) (lf 8855337954478412857360) (lf 179226167328839) (lf 179226167328839)) (node (lf 8389369885) (lf 639585916092006408) (lf 8389369885) (lf 8389369885)) (node (lf 139104664527069) (lf 78068681359374) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 109962438246537) (lf 3326247) (lf 127550328553498) (lf 109962438246537)) (node (lf 7583703057) (lf 927836092177694764) (lf 9224281872839343685702) (lf 7583703057)) (node (lf 130306960629901) (lf 9297915704756752678942) (lf 130306960629901) (lf 130306960629901)) (node (lf 1621361844068098120) (lf 76974940848136) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 114910844559501) (lf 3539285) (lf 882795691481907236) (lf 114910844559501)) (node (lf 12416639129) (lf 1144016570873266234) (lf 12416639129) (lf 12416639129)) (node (lf 120410953392339) (lf 8043735271623384268840) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 111059801817096) (lf 7852679219) (lf 7852679219))) (node (node (lf 10551960982613844549646) (lf 3408255) (lf 9224281855247157641254) (lf 10551960982613844549646)) (node (lf 12819292319) (lf 7526956208386795044880) (lf 12819292319) (lf 12819292319)) (node (lf 14564384969) (lf 9371846808334429126708) (lf 14564384969) (lf 14564384969)) (node (lf 136905641238713) (lf 9395650572) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 128105521160357) (lf 918823944650850332) (lf 1062957271447273522) (lf 128105521160357)) (node (lf 57729259970569) (lf 8855139800492854706200) (lf 57729259970569) (lf 57729259970569)) (node (lf 6376087583) (lf 1318938) (lf 6376087583) (lf 6376087583)) (node (lf 1153061709118619870) (lf 7305793436785970806798) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 95117487743115) (lf 3424565) (lf 945864778902454298) (lf 95117487743115)) (node (lf 7717969971) (lf 927837191689322542) (lf 129755928952906) (lf 7717969971)) (node (lf 12322848423588720623630) (lf 9371873817837565493278) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 7315742795) (lf 891787497707880456) (lf 7315742795) (lf 7315742795))) (node (node (lf 116560313417880) (lf 3514795) (lf 9002893903664964468772) (lf 116560313417880)) (node (lf 32439015923739) (lf 963882481382768716) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510330785989) (lf 7822230229749414133804) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867061) (lf 7305550241306580729868) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1351717) (lf 918823943845543952) (lf 111055640870954) (lf 1351717)) (node (lf 1564861) (lf 7379454313390888255504) (lf 1564861) (lf 1564861)) (node (lf 52232909905995) (lf 8043681238323460374586) (lf 52232909905995) (lf 52232909905995)) (node (lf 69827243630651) (lf 127552744914956) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 59926672416811) (lf 774708756708950046) (lf 13556596786) (lf 59926672416811)) (node (lf 128107132035209) (lf 6862900449926877265948) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114587295) (lf 882796790993436705) (lf 17114587295) (lf 17114587295)) (node (lf 3449251) (lf 9003056021156922195982) (lf 3449251) (lf 3449251)))) (node (node (node (lf 43432789811215) (lf 3522881) (lf 1126015363751493658) (lf 43432789811215)) (node (lf 134702859460773) (lf 954870335466537012) (lf 9076897078030818508882) (lf 134702859460773)) (node (lf 5436465225) (lf 6715398561528040243240) (lf 5436465225) (lf 5436465225)) (node (lf 13429788191944845393964) (lf 747672308289945608) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10330573028833030774792) (lf 3285391) (lf 9002956954059747770404) (lf 10330573028833030774792)) (node (lf 4094074909) (lf 963886879429279828) (lf 4094074909) (lf 4094074909)) (node (lf 12617996333166656897094) (lf 9371909854331165917228) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1135041812513849524) (lf 1107962482066145292) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 161631833538599) (lf 878296495538143256) (lf 945864778902454314) (lf 161631833538599)) (node (lf 46734412161093) (lf 9371729694952907980816) (lf 46734412161093) (lf 46734412161093)) (node (lf 138003407855819) (lf 9371909869724328706120) (lf 138003407855819) (lf 138003407855819)) (node (lf 9372081034555501002938) (lf 1044913185855062030) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 130303739076749) (lf 1080953531370700830) (lf 1099008059235991602) (lf 130303739076749)) (node (lf 120410416439435) (lf 8855256896282189807644) (lf 120410416439435) (lf 120410416439435)) (node (lf 1810649) (lf 127550328553505) (lf 1810649) (lf 1810649)) (node (lf 3408145) (lf 945846087204503578) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 22541666230281) (lf 3490079) (lf 111055640805402) (lf 22541666230281)) (node (lf 104465417232526) (lf 1080956280485314600) (lf 9224317900536851087428) (lf 104465417232526)) (node (lf 121509793849541) (lf 9298140883638609985564) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577798375) (lf 14093533217) (lf 16577798375) (lf 16577798375))) (node (node (lf 82209907356971112272592904) (lf 3391821) (lf 8560036937906308562980) (lf 82209907356971112272592904)) (node (lf 3825655861) (lf 900822190994817082) (lf 3825655861) (lf 3825655861)) (node (lf 1728595) (lf 9298059825442386935848) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 9127215112) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 33537051025421) (lf 3219847) (lf 1098969576328544294) (lf 33537051025421)) (node (lf 8523341883) (lf 1135039058432458864) (lf 8523341883) (lf 8523341883)) (node (lf 1777753) (lf 9298239972726016966702) (lf 1777753) (lf 1777753)) (node (lf 9150697582724241866934) (lf 909804095509184524) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 89464347826477860678565896) (lf 1144003925751349272) (lf 1099008059235991594) (lf 89464347826477860678565896)) (node (lf 127008023109831) (lf 8855391997673941401616) (lf 127008023109831) (lf 127008023109831)) (node (lf 14832853149) (lf 10805641224) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513899808129212) (lf 1107963581577904142) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13624254603) (lf 3195179) (lf 135247849472026) (lf 13624254603)) (node (lf 16174686383) (lf 981879287706239020) (lf 127556637229126) (lf 16174686383)) (node (lf 8707854109071898132620) (lf 7527082316872943042590) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835915977) (lf 639585916695986184) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7674638256168252850316) (lf 3473751) (lf 1044925280483164196) (lf 7674638256168252850316)) (node (lf 16711622837) (lf 954873083104755784) (lf 16711622837) (lf 16711622837)) (node (lf 1089990970954113218) (lf 8855401018067335692328) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255332435) (lf 9076743914961557405704) (lf 8255332435) (lf 8255332435))) (node (node (lf 999903581619609742) (lf 3539327) (lf 9224317884044176670758) (lf 999903581619609742)) (node (lf 17114325151) (lf 7379400270195359711248) (lf 17114325151) (lf 17114325151)) (node (lf 16711885013) (lf 9371900851529957670964) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812229816) (lf 7453367388276404027404) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6789194545579406164104) (lf 954852741669879836) (lf 1126007667169984562) (lf 6789194545579406164104)) (node (lf 128106595147973) (lf 7526983234382605828120) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523604047) (lf 137447611514906) (lf 8523604047) (lf 8523604047)) (node (lf 1056895) (lf 8560181040999756775438) (lf 1056895) (lf 1056895)))) (node (node (node (lf 112711552835723) (lf 3506487) (lf 1098987168514752538) (lf 112711552835723)) (node (lf 31339638579237) (lf 1080959579020197934) (lf 134153975529546) (lf 31339638579237)) (node (lf 122609439695047) (lf 9298122870339612098590) (lf 122609439695047) (lf 122609439695047)) (node (lf 7181262891) (lf 1107960283042889736) (lf 7181262891) (lf 7181262891))) (node (node (lf 14429708441) (lf 3228003) (lf 108862657576996) (lf 14429708441)) (node (lf 94905178124558541550665754) (lf 1117004868713644108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443416787) (lf 9371765739143089799212) (lf 16443416787) (lf 16443416787)) (node (lf 13724936103172250681396) (lf 9076437672385918910476) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 160532187643941) (lf 981874338628845584) (lf 409642) (lf 160532187643941)) (node (lf 1548473) (lf 8855193839290336739344) (lf 1548473) (lf 1548473)) (node (lf 67626072694859) (lf 8043735281518988918842) (lf 67626072694859) (lf 67626072694859)) (node (lf 114248065300118170422165562) (lf 9224434963340837355532) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 59927477723179) (lf 837759151492251678) (lf 1044950569250865202) (lf 59927477723179)) (node (lf 8560262138234951729288) (lf 9297870667660967264284) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 778273) (lf 11141390374) (lf 778273) (lf 778273)) (node (lf 3383707) (lf 9224434964440348983310) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1216014783430770703) (lf 3227973) (lf 1108013059601661978) (lf 1216014783430770703)) (node (lf 1499191) (lf 1080962877555081268) (lf 9076861061328427384936) (lf 1499191)) (node (lf 7583965261) (lf 9297942731852075089960) (lf 7583965261) (lf 7583965261)) (node (lf 139104127639725) (lf 8560036922513145774088) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12416393353) (lf 3482023) (lf 127554355527716) (lf 12416393353)) (node (lf 8389107741) (lf 1117009266760155220) (lf 8389107741) (lf 8389107741)) (node (lf 135804250415315) (lf 9371756733043346669614) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440148023) (lf 7231862344203410636812) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1035923583082487970) (lf 819744752580083736) (lf 1107994367903711274) (lf 1035923583082487970)) (node (lf 178126521466949) (lf 7822230214356251344912) (lf 178126521466949) (lf 178126521466949)) (node (lf 1126020867820241098) (lf 8855392031758801862734) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2072701) (lf 1107963581577773070) (lf 2072701) (lf 2072701))) (node (node (lf 1062946280693858444) (lf 1144003926154002462) (lf 16509747250) (lf 1062946280693858444)) (node (lf 8634058123378647646346) (lf 8043618171436002656284) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1777825) (lf 2105394) (lf 1777825) (lf 1777825)) (node (lf 3522833) (lf 1098968476816801818) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1188989886728896521) (lf 3227941) (lf 344090) (lf 1188989886728896521)) (node (lf 3288719401) (lf 783720904101576748) (lf 9003074065242245660740) (lf 3288719401)) (node (lf 121509793849485) (lf 9372080982320913285148) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577781927) (lf 630578716367486984) (lf 16577781927) (lf 16577781927))) (node (node (lf 79724190736521) (lf 3359055) (lf 891802890870800420) (lf 79724190736521)) (node (lf 3825639465) (lf 954865386523361338) (lf 3825639465) (lf 3825639465)) (node (lf 63228026200147) (lf 8043699242826365239336) (lf 63228026200147) (lf 63228026200147)) (node (lf 1153054011597586608) (lf 7748515291257270468616) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 12684861581) (lf 3391869) (lf 8707745999584586399782) (lf 12684861581)) (node (lf 4228243487) (lf 1144050655733727352) (lf 4228243487) (lf 4228243487)) (node (lf 5973401625) (lf 7822239241346715402292) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445950812216) (lf 1098955282677317644) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 128104447402149) (lf 774708756574732316) (lf 16778215466) (lf 128104447402149)) (node (lf 1035945575865442498) (lf 6346382606463792283672) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16980353229) (lf 76974471397388) (lf 16980353229) (lf 16980353229)) (node (lf 14093889002893577470014) (lf 909805195020877838) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 24740957921293) (lf 3375405) (lf 945863679390810138) (lf 24740957921293)) (node (lf 11879653521) (lf 1135001675037114412) (lf 135253218738246) (lf 11879653521)) (node (lf 44535523139655) (lf 8043618172535514284062) (lf 44535523139655) (lf 44535523139655)) (node (lf 132506789159081) (lf 8559928836122088685576) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 679963) (lf 3490139) (lf 1107975676205875236) (lf 679963)) (node (lf 9150418326558640242840) (lf 981894680869027912) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 64327135158341) (lf 9372026945722454507560) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846332147) (lf 9003056017858387312648) (lf 16846332147) (lf 16846332147))) (node (node (lf 270361) (lf 734173610343907344) (lf 9076861025044543668262) (lf 270361)) (node (lf 1056831) (lf 6198817656675055681552) (lf 1056831) (lf 1056831)) (node (lf 16711884953) (lf 9371864823832450269238) (lf 16711884953) (lf 16711884953)) (node (lf 69827377979507) (lf 8707754992490189996044) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 8560118009301034123400) (lf 981874339434151964) (lf 1062958370958917682) (lf 8560118009301034123400)) (node (lf 128107668906183) (lf 7822176175558769311768) (lf 128107668906183) (lf 128107668906183)) (node (lf 14967070927) (lf 90163309215777) (lf 14967070927) (lf 14967070927)) (node (lf 2105599) (lf 9076689875064563744782) (lf 2105599) (lf 2105599)))) (node (node (node (lf 112711552966797) (lf 3473723) (lf 13556596762) (lf 112711552966797)) (node (lf 64325524299813) (lf 819754099167117364) (lf 9224480033421971603530) (lf 64325524299813)) (node (lf 999913480378728646) (lf 9298140884738121613342) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1941613) (lf 738665109035188232) (lf 1941613) (lf 1941613))) (node (node (lf 14362591384) (lf 3178857) (lf 8707773020082839044132) (lf 14362591384)) (node (lf 16778756283) (lf 954876381639639118) (lf 16778756283) (lf 16778756283)) (node (lf 16443482325) (lf 7822320301741961707564) (lf 16443482325) (lf 16443482325)) (node (lf 139104664576213) (lf 76969169600524) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 94569275629730) (lf 1135014318145765392) (lf 891820483057057834) (lf 94569275629730)) (node (lf 1515681) (lf 7379472327789397770256) (lf 1515681) (lf 1515681)) (node (lf 104576584825608357357961242) (lf 9371927876426256826426) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204713140443) (lf 9224470992137856385036) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 59926403915789) (lf 918823944785068062) (lf 1108000964973576242) (lf 59926403915789)) (node (lf 50033081294923) (lf 7822176177757792567324) (lf 50033081294923) (lf 50033081294923)) (node (lf 729121) (lf 17247387690) (lf 729121) (lf 729121)) (node (lf 3326217) (lf 9076897040647423164430) (lf 3326217) (lf 3326217)))) (node (node (node (lf 96217938927759) (lf 3211591) (lf 1108015258624950298) (lf 96217938927759)) (node (lf 65425170161703) (lf 837769597188259894) (lf 9224480049914646020200) (lf 65425170161703)) (node (lf 7583965201) (lf 7822230227550390878248) (lf 7583965201) (lf 7583965201)) (node (lf 139104127393965) (lf 9224119709167897591816) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14563877001) (lf 3277173) (lf 135250937036836) (lf 14563877001)) (node (lf 16980091067) (lf 981902377450422358) (lf 16980091067) (lf 16980091067)) (node (lf 16577667287) (lf 8043618181331607306286) (lf 16577667287) (lf 16577667287)) (node (lf 13798705064518622036022) (lf 8707601870102859120652) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 26940786663461) (lf 918823944382414872) (lf 13556596778) (lf 26940786663461)) (node (lf 116561655931074) (lf 7822239221555506102288) (lf 116561655931074) (lf 116561655931074)) (node (lf 6241869901) (lf 9372081009808703979598) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792889672658419804) (lf 738668407570071566) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1433647) (lf 819747502097350696) (lf 1126035154961088562) (lf 1433647)) (node (lf 51132458688581) (lf 7822338307344378200092) (lf 51132458688581) (lf 51132458688581)) (node (lf 23757471850) (lf 1062957271447273505) (lf 23757471850) (lf 23757471850)) (node (lf 3473689) (lf 91262820859930) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 110512261177481) (lf 3162407) (lf 107756703334426) (lf 110512261177481)) (node (lf 3288702993) (lf 900814494413422636) (lf 137452107808836) (lf 3288702993)) (node (lf 130306155323533) (lf 7822176178857304195102) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528037642313) (lf 7231754255613330292744) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 114908697059465) (lf 3391829) (lf 1062939679261016100) (lf 114908697059465)) (node (lf 8120639529) (lf 1080966176089964602) (lf 8120639529) (lf 8120639529)) (node (lf 6107619411) (lf 8855364989270316662824) (lf 6107619411) (lf 6107619411)) (node (lf 1990771) (lf 8707754990291166740488) (lf 1990771) (lf 1990771))) (node (node (lf 34636696870927) (lf 3506557) (lf 108862791794726) (lf 34636696870927)) (node (lf 12819325103) (lf 5829855753602429288464) (lf 12819325103) (lf 12819325103)) (node (lf 8120901705) (lf 7527172400960118521908) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554777) (lf 891789696731332620) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 128105521160359) (lf 819744752848519196) (lf 891820483057057842) (lf 128105521160359)) (node (lf 57729259987013) (lf 7526974227183351070744) (lf 57729259987013) (lf 57729259987013)) (node (lf 1826911) (lf 3355713562) (lf 1826911) (lf 1826911)) (node (lf 140204578889951) (lf 9529868302) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 1206988891270283277) (lf 3457327) (lf 1098986069003108378) (lf 1206988891270283277)) (node (lf 32439284441139) (lf 837765199141748782) (lf 8707809069770579001418) (lf 32439284441139)) (node (lf 52232104534031) (lf 8855337962174994251806) (lf 52232104534031) (lf 52232104534031)) (node (lf 1080992019110232232) (lf 9224011622776840503304) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14295670937) (lf 3408225) (lf 7748515306650433257508) (lf 14295670937)) (node (lf 34638576115755) (lf 1135017070347386952) (lf 34638576115755) (lf 34638576115755)) (node (lf 12544308438262711230546) (lf 7822203208151649861676) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16846315731) (lf 9224479997138087886856) (lf 16846315731) (lf 16846315731))) (node (node (lf 1319065) (lf 810737552788455440) (lf 9076897053841562697766) (lf 1319065)) (node (lf 1056825) (lf 7526983229984559317008) (lf 1056825) (lf 1056825)) (node (lf 51133398278171) (lf 8855392018564662329398) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732068411) (lf 9002920912068589207564) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 1342130966965354539) (lf 1134996726765027356) (lf 1126008766681628722) (lf 1342130966965354539)) (node (lf 114912455598217) (lf 7822320290746845429784) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114587351) (lf 11006148641) (lf 17114587351) (lf 17114587351)) (node (lf 3219847) (lf 9076743918260092289038) (lf 3219847) (lf 3219847)))) (node (node (node (lf 918828892453707914) (lf 3408193) (lf 1062964968028782618) (lf 918828892453707914)) (node (lf 11363716799950966136868) (lf 918833290969448500) (lf 9003074072938827055186) (lf 11363716799950966136868)) (node (lf 999913480378695822) (lf 9372080983420424912926) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 68726792233005) (lf 8560027915313891016712) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1253401) (lf 3178861) (lf 9224281854147646013476) (lf 1253401)) (node (lf 4094124077) (lf 1080977171206242382) (lf 4094124077) (lf 4094124077)) (node (lf 48934106587207) (lf 7896125292435443646508) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664330421) (lf 1044912086343434252) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 30239724216359) (lf 734173610880778264) (lf 13153894442) (lf 30239724216359)) (node (lf 1630403) (lf 6641611572038928285712) (lf 1630403) (lf 1630403)) (node (lf 138003542139083) (lf 9371864833728054919240) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578791643) (lf 78068681228302) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 130304007577765) (lf 954870333990141982) (lf 1099005860212703282) (lf 130304007577765)) (node (lf 1486246157188956235) (lf 6862963500321660567580) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1827033) (lf 108856349179937) (lf 1827033) (lf 1827033)) (node (lf 3211535) (lf 90163309215770) (lf 3211535) (lf 3211535)))) (node (node (node (lf 113811198828687) (lf 3342663) (lf 16778215450) (lf 113811198828687)) (node (lf 135802102669479) (lf 927841589735833654) (lf 9224480052113669275756) (lf 135802102669479)) (node (lf 14027448465) (lf 8855256902879259574312) (lf 14027448465) (lf 14027448465)) (node (lf 1135037413930401964) (lf 9127149576) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 3959660571) (lf 3375481) (lf 11140415526) (lf 3959660571)) (node (lf 12684992669) (lf 1135024766928781398) (lf 12684992669) (lf 12684992669)) (node (lf 135804116164807) (lf 7822338317239982850094) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204444672183) (lf 747674507313201164) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 26940786663433) (lf 954852741401444376) (lf 1062964968028782634) (lf 26940786663433)) (node (lf 1468220762757857351) (lf 7527172381168909221904) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8389369941) (lf 9372081014206750490710) (lf 8389369941) (lf 8389369941)) (node (lf 139105067245805) (lf 7305658328797149446158) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 25841409253391) (lf 918826693899681832) (lf 9076689904751377694788) (lf 25841409253391)) (node (lf 44535388872717) (lf 8855364982673246896156) (lf 44535388872717) (lf 44535388872717)) (node (lf 1892515) (lf 17248583748) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 945847186716147738) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 1597579) (lf 3359007) (lf 3355787290) (lf 1597579)) (node (lf 855780697969049742) (lf 963862690173468712) (lf 8560235113882099269700) (lf 855780697969049742)) (node (lf 114912724082885) (lf 9371900838335818137628) (lf 114912724082885) (lf 114912724082885)) (node (lf 1990819) (lf 1062960569982205985) (lf 1990819) (lf 1990819))) (node (node (lf 927837191354310794) (lf 3244363) (lf 747687701452734500) (lf 927837191354310794)) (node (lf 16577388711) (lf 1116992774085738550) (lf 16577388711) (lf 16577388711)) (node (lf 14027399313) (lf 7822320299542938452008) (lf 14027399313) (lf 14027399313)) (node (lf 13577380161131920359472) (lf 945830694041829384) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 50031738740763) (lf 3506553) (lf 1044926379994791974) (lf 50031738740763)) (node (lf 4228341815) (lf 1135026963804553306) (lf 4228341815) (lf 4228341815)) (node (lf 16577716439) (lf 9371900848231422787630) (lf 16577716439) (lf 16577716439)) (node (lf 140204310192311) (lf 76969169731596) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 57728185999369) (lf 1116982327987077144) (lf 15570108458) (lf 57728185999369)) (node (lf 118211393167559) (lf 9298059812248247402512) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832853205) (lf 738665108095639560) (lf 14832853205) (lf 14832853205)) (node (lf 139104664527037) (lf 891790796242894862) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 109962438312073) (lf 3424553) (lf 129749620244506) (lf 109962438312073)) (node (lf 11879702701) (lf 954857689941966892) (lf 115462009143366) (lf 11879702701)) (node (lf 8707854109071898132676) (lf 6862963501421172195358) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1621357445551554600) (lf 639585915622244360) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 114910844559497) (lf 3359063) (lf 891802890870865956) (lf 114910844559497)) (node (lf 16711622839) (lf 918844286085726280) (lf 16711622839) (lf 16711622839)) (node (lf 981902380739748034) (lf 8855392010868080934952) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 8255365235) (lf 9076707886164538376200) (lf 8255365235) (lf 8255365235))) (node (node (lf 12819095695) (lf 3441023) (lf 8707809049979369701414) (lf 12819095695)) (node (lf 17114325175) (lf 7600743184681767469072) (lf 17114325175) (lf 17114325175)) (node (lf 16711885015) (lf 7822338320538517733428) (lf 16711885015) (lf 16711885015)) (node (lf 136905641107641) (lf 1098955282677383180) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 128104447385737) (lf 918841536836894748) (lf 13153894450) (lf 128104447385737)) (node (lf 99135754527527676485877768) (lf 6346391613663047041048) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6376054863) (lf 1056794) (lf 6376054863) (lf 6376054863)) (node (lf 9445881521099733975230) (lf 8707745986390446866446) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 112709673787531) (lf 3473717) (lf 1044943972181000218) (lf 112709673787531)) (node (lf 7718002739) (lf 954858789453594670) (lf 9003074068540780544074) (lf 7718002739)) (node (lf 12322848423588720590862) (lf 8043735266125826129950) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 7315742763) (lf 1044909887320178696) (lf 7315742763) (lf 7315742763))) (node (node (lf 14228553880) (lf 3539297) (lf 7453376408669798318116) (lf 14228553880)) (node (lf 67623924949035) (lf 963882483530252364) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832804051) (lf 7379517379178834346028) (lf 14832804051) (lf 14832804051)) (node (lf 66528305913909) (lf 8559928838321111941132) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29140078370853) (lf 927831143100301328) (lf 115454224252970) (lf 29140078370853)) (node (lf 1564857) (lf 7527028265980833103888) (lf 1564857) (lf 1564857)) (node (lf 67626341195859) (lf 9150485882748046737466) (lf 67626341195859) (lf 67626341195859)) (node (lf 69827243499579) (lf 9076842996352382992396) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 33538124898341) (lf 783715955963707422) (lf 1098989367538040882) (lf 33538124898341)) (node (lf 8560262142083443769540) (lf 7822131141761518780444) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 778333) (lf 882796795087323174) (lf 778333) (lf 778333)) (node (lf 3482023) (lf 129751902421006) (lf 3482023) (lf 3482023)))) (node (node (node (lf 43433863553039) (lf 3547567) (lf 1062977062656868378) (lf 43433863553039)) (node (lf 16443220149) (lf 963869287243235380) (lf 9224471030620763357266) (lf 16443220149)) (node (lf 7583965263) (lf 7379481348182792060968) (lf 7583965263) (lf 7583965263)) (node (lf 139104396091627) (lf 7231871349203642138632) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1253513) (lf 3375473) (lf 9076743930354720194596) (lf 1253513)) (node (lf 8389107765) (lf 963886881576763476) (lf 8389107765) (lf 8389107765)) (node (lf 12618104422856315822162) (lf 7379508373079091216430) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2023543) (lf 1125976880844062732) (lf 2023543) (lf 2023543))) (node (node (lf 100617059377319) (lf 783715955561054232) (lf 1062958370958917674) (lf 100617059377319)) (node (lf 1459212463857270853) (lf 6715425569931664982032) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 999920078253867210) (lf 9298239987019668127816) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 9372081034554964132026) (lf 1062927584632979470) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 130304812884109) (lf 1116982328389730334) (lf 1108015258624950322) (lf 130304812884109)) (node (lf 8634058124478226456770) (lf 9297978754052024352796) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1810641) (lf 127552006717490) (lf 1810641) (lf 1810641)) (node (lf 3440913) (lf 1044925280483049498) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 40133852274697) (lf 3522847) (lf 115454224187418) (lf 40133852274697)) (node (lf 104465350049934) (lf 1116985077504344104) (lf 8707908145663846449220) (lf 104465350049934)) (node (lf 130305886871749) (lf 9371927859933582409756) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257863) (lf 14094180434) (lf 15638257863) (lf 15638257863))) (node (node (lf 82209907429036952849072140) (lf 3440973) (lf 91270471270436) (lf 82209907429036952849072140)) (node (lf 3825655849) (lf 900827140340645946) (lf 3825655849) (lf 3825655849)) (node (lf 50033618231379) (lf 9371846801737359360040) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507057660081) (lf 1098953083654127624) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10478164998020239958042) (lf 3244411) (lf 1107976775717503014) (lf 10478164998020239958042)) (node (lf 4228309039) (lf 1135039060579942512) (lf 4228309039) (lf 4228309039)) (node (lf 5973401685) (lf 9372080992216517935150) (lf 5973401685) (lf 5973401685)) (node (lf 9372058511608756486326) (lf 945832893065019404) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 97318121824421) (lf 734173611149213724) (lf 1126029657402867754) (lf 97318121824421)) (node (lf 963883583378350274) (lf 9298113855443775946768) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14832804045) (lf 76968028749836) (lf 14832804045) (lf 14832804045)) (node (lf 9445872510601273245884) (lf 1125977980355821582) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13624270987) (lf 3244331) (lf 137447141163034) (lf 13624270987)) (node (lf 11879686313) (lf 981891932693938220) (lf 9003056051943247773766) (lf 11879686313)) (node (lf 8707854107422429315212) (lf 8043591150937750011934) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835915945) (lf 639585917232857096) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7674638256168252850312) (lf 3359067) (lf 1062939679261081636) (lf 7674638256168252850312)) (node (lf 12416524441) (lf 954873085252239432) (lf 12416524441) (lf 12416524441)) (node (lf 1744981) (lf 9298122875837170237480) (lf 1744981) (lf 1744981)) (node (lf 8255332403) (lf 9224317867551502254088) (lf 8255332403) (lf 8255332403))) (node (node (lf 1318945) (lf 734170311808974864) (lf 8707908129171172032550) (lf 1318945)) (node (lf 9371806279240076607646) (lf 7822122127965194256400) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14564368537) (lf 8043618185729653817398) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302006923448) (lf 8707745985290935238668) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8560118009301034123428) (lf 954870333855924252) (lf 909835981346619442) (lf 8560118009301034123428)) (node (lf 110514274869385) (lf 7600770210677578252312) (lf 110514274869385) (lf 110514274869385)) (node (lf 6375989279) (lf 747687700647411745) (lf 6375989279) (lf 6375989279)) (node (lf 1056893) (lf 8707754993589701623822) (lf 1056893) (lf 1056893)))) (node (node (node (lf 95118293082253) (lf 3522871) (lf 1107994367903711258) (lf 95118293082253)) (node (lf 33538661834789) (lf 1116988376039227438) (lf 135253487173706) (lf 33538661834789)) (node (lf 113813078204559) (lf 9371909846634584522782) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846266603) (lf 1125974681820807176) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429905049) (lf 3260771) (lf 9224263839749136498724) (lf 14429905049)) (node (lf 94905178124558541550600218) (lf 1135019267223158860) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368581) (lf 7379535393577343860780) (lf 14564368581) (lf 14564368581)) (node (lf 13724918087124272185396) (lf 738667307118837772) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 160532187676709) (lf 1080953530431176720) (lf 134148203626538) (lf 160532187676709)) (node (lf 1548465) (lf 6420241635954756255760) (lf 1548465) (lf 1548465)) (node (lf 50033349713947) (lf 8855419042361449857082) (lf 50033349713947) (lf 50033349713947)) (node (lf 114248139087094465260372026) (lf 134149814779916) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 59926403964941) (lf 878304192522305566) (lf 1062964968028782642) (lf 59926403964941)) (node (lf 8560262142083443769480) (lf 9371657643955939688476) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 761945) (lf 17248337958) (lf 761945) (lf 761945)) (node (lf 3178761) (lf 134149948997646) (lf 3178761) (lf 3178761)))) (node (node (node (lf 87420906365067) (lf 3293509) (lf 1126027458379579418) (lf 87420906365067)) (node (lf 65424767508519) (lf 1116991674574110772) (lf 134155988795496) (lf 65424767508519)) (node (lf 5436448785) (lf 9371729708147047514152) (lf 5436448785) (lf 5436448785)) (node (lf 139104396091597) (lf 91268592222216) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14563877001) (lf 3506545) (lf 129753378816036) (lf 14563877001)) (node (lf 12685107381) (lf 1135023665269669972) (lf 12685107381) (lf 12685107381)) (node (lf 14564384979) (lf 7379517380278345973806) (lf 14564384979) (lf 14564384979)) (node (lf 69826975260759) (lf 7305649320498383061004) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1035927981128999074) (lf 837759151089598488) (lf 1126008766681628714) (lf 1035927981128999074)) (node (lf 117111747322053) (lf 9371756716550672252944) (lf 117111747322053) (lf 117111747322053)) (node (lf 1126021967331868874) (lf 9298122896727891165262) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727732084845) (lf 1125977980355690510) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1062952877965025420) (lf 774711505823563816) (lf 16778215474) (lf 1062952877965025420)) (node (lf 8634058124478159274122) (lf 9297996768450533867548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1712289) (lf 137447141163041) (lf 1712289) (lf 1712289)) (node (lf 3375385) (lf 1107975676205760538) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1188989886728962057) (lf 3260709) (lf 134148203560986) (lf 1188989886728962057)) (node (lf 3288719377) (lf 810742501865848876) (lf 9224434994127162933316) (lf 3288719377)) (node (lf 130305886871693) (lf 6420223629252828135454) (lf 130305886871693) (lf 130305886871693)) (node (lf 15503777959) (lf 6051162634893771505672) (lf 15503777959) (lf 15503777959))) (node (node (lf 97316511015053) (lf 3457359) (lf 909817289648717860) (lf 97316511015053)) (node (lf 3825639449) (lf 963872585778118714) (lf 3825639449) (lf 3825639449)) (node (lf 6107603027) (lf 9371864816135868874792) (lf 6107603027) (lf 6107603027)) (node (lf 1153054011597390000) (lf 8560172030501967134728) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14832345229) (lf 3416479) (lf 107763280150566) (lf 14832345229)) (node (lf 8523341871) (lf 1144052854756982908) (lf 8523341871) (lf 8523341871)) (node (lf 5973385289) (lf 7896026217641687826484) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445145505848) (lf 1107962482066276364) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 97318121824393) (lf 783715955829489692) (lf 1108019656671526954) (lf 97318121824393)) (node (lf 1646665) (lf 6420169582758764707864) (lf 1646665) (lf 1646665)) (node (lf 14832738461) (lf 1062927584633036814) (lf 14832738461) (lf 14832738461)) (node (lf 115457138711704186634616894) (lf 945833992576712718) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 42333143965709) (lf 3391789) (lf 1044942872669356058) (lf 42333143965709)) (node (lf 16174686377) (lf 1144008874291871788) (lf 9076897071433748742214) (lf 16174686377)) (node (lf 44535523106831) (lf 9297996769550045495326) (lf 44535523106831) (lf 44535523106831)) (node (lf 136904835670185) (lf 8707502788712033533960) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 679987) (lf 3539291) (lf 1125990074983792676) (lf 679987)) (node (lf 1531963) (lf 1080973872671359048) (lf 1531963) (lf 1531963)) (node (lf 64327403610181) (lf 9372080988917983051816) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662547) (lf 9076842994153359736840) (lf 16443662547) (lf 16443662547))) (node (node (lf 270353) (lf 756694357259911184) (lf 134151559610406) (lf 270353)) (node (lf 499745) (lf 6346391609265000529936) (lf 499745) (lf 499745)) (node (lf 9150562459341049888920) (lf 7822347328837284118582) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 69827377979483) (lf 108861046964236) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8560118009301034107016) (lf 1080953531236483100) (lf 13288128562) (lf 8560118009301034107016)) (node (lf 119310502125705) (lf 8855193843688383250456) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114587355) (lf 90168610930724) (lf 17114587355) (lf 17114587355)) (node (lf 2105597) (lf 7748542316153569624078) (lf 2105597) (lf 2105597)))) (node (node (node (lf 774704907479523466) (lf 3506491) (lf 1098989367538040858) (lf 774704907479523466)) (node (lf 11363464596172608782372) (lf 837768497676632116) (lf 8707908153360427843666) (lf 11363464596172608782372)) (node (lf 8191291231262545068174) (lf 9371927861033094037534) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930637) (lf 7231862342004387381256) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117659959279768) (lf 3211625) (lf 111061680865316) (lf 117659959279768)) (node (lf 16778772667) (lf 963883580894396494) (lf 16778772667) (lf 16778772667)) (node (lf 16443416773) (lf 7896107278036934131756) (lf 16443416773) (lf 16443416773)) (node (lf 139104933028053) (lf 882782497342177292) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 98967322140834) (lf 1144003925214478352) (lf 909834881834975274) (lf 98967322140834)) (node (lf 1450145) (lf 7527046280379342618640) (lf 1450145) (lf 1450145)) (node (lf 104576584825608357357895706) (lf 7822338331533634011208) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204713140411) (lf 738668406630465550) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 90673421238059478307651596) (lf 918841536971112478) (lf 1126015363751493682) (lf 90673421238059478307651596)) (node (lf 58829174317131) (lf 8043537106642709839900) (lf 58829174317131) (lf 58829174317131)) (node (lf 663585) (lf 129751030005802) (lf 663585) (lf 663585)) (node (lf 3244301) (lf 9224470993237368012814) (lf 3244301) (lf 3244301)))) (node (node (node (lf 113810124972175) (lf 3227975) (lf 1126029657402867738) (lf 113810124972175)) (node (lf 93696104730989123407855654) (lf 900819991971561526) (lf 134156257230956) (lf 93696104730989123407855654)) (node (lf 14027448525) (lf 7379517376979811090472) (lf 14027448525) (lf 14027448525)) (node (lf 1135039063399416012) (lf 74770146476040) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 2080612379) (lf 3309941) (lf 137449960325156) (lf 2080612379)) (node (lf 12685058221) (lf 1080981569252753494) (lf 12685058221) (lf 12685058221)) (node (lf 122609976631495) (lf 8855337970971087274030) (lf 122609976631495) (lf 122609976631495)) (node (lf 13798732086116386258998) (lf 90169349013516) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 31338833174565) (lf 918841536568459288) (lf 1098989367538040874) (lf 31338833174565)) (node (lf 116561924366530) (lf 9371765723749927010320) (lf 116561924366530) (lf 116561924366530)) (node (lf 8389369947) (lf 9298239993616737894484) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658288700) (lf 8560027918612425900046) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 26941189349415) (lf 837761900606865448) (lf 8707755023276515573828) (lf 26941189349415)) (node (lf 59928551710789) (lf 8043699236229295472668) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925351) (lf 13153894433) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 882796790993436698) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 110512261243017) (lf 3211559) (lf 108856349179930) (lf 110512261243017)) (node (lf 7583703085) (lf 900827139401121836) (lf 9224471022924181962820) (lf 7583703085)) (node (lf 130306960629957) (lf 7895963155152276619294) (lf 130306960629957) (lf 130306960629957)) (node (lf 66528037642281) (lf 7305541231908302716936) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 114910844559503) (lf 3424597) (lf 11006197796) (lf 114910844559503)) (node (lf 8120639513) (lf 1116994973108994106) (lf 8120639513) (lf 8120639513)) (node (lf 7718232147) (lf 9298086847040151207976) (lf 7718232147) (lf 7718232147)) (node (lf 7986913395) (lf 108860778528776) (lf 7986913395) (lf 7986913395))) (node (node (lf 52231030431771) (lf 3539325) (lf 9076689888258703278118) (lf 52231030431771)) (node (lf 12819325087) (lf 6346364587667236257808) (lf 12819325087) (lf 12819325087)) (node (lf 5973286937) (lf 7600959377255090946100) (lf 5973286937) (lf 5973286937)) (node (lf 136905775554745) (lf 909804095509250060) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 128104447402121) (lf 837759151358033948) (lf 909834881834975282) (lf 128104447402121)) (node (lf 40136939708425) (lf 7600761203478323494936) (lf 40136939708425) (lf 40136939708425)) (node (lf 6376087639) (lf 8657453082) (lf 6376087639) (lf 6376087639)) (node (lf 140204578889919) (lf 1098956382189010958) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 1207006484530069517) (lf 3277107) (lf 1107993268392067098) (lf 1207006484530069517)) (node (lf 3691421747) (lf 900815593925050414) (lf 115462277578826) (lf 3691421747)) (node (lf 52232104501263) (lf 7600977379558972555294) (lf 52232104501263) (lf 52232104501263)) (node (lf 1117020816129196200) (lf 74769609474056) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14295670941) (lf 3440993) (lf 8560172045895129923620) (lf 14295670941)) (node (lf 34638576050203) (lf 1144024267454660680) (lf 34638576050203) (lf 34638576050203)) (node (lf 12544308438262711230532) (lf 9371729710346070769708) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2007157) (lf 639588114645499916) (lf 2007157) (lf 2007157))) (node (node (lf 1319057) (lf 819744752043212816) (lf 9224480013630762303526) (lf 1319057)) (node (lf 401441) (lf 7822131135164449013776) (lf 401441) (lf 401441)) (node (lf 67626206978123) (lf 9298113876334496874550) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727731871803) (lf 9224281840953506480140) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1342130966965370923) (lf 1135014318951071772) (lf 945866977925742642) (lf 1342130966965370923)) (node (lf 128107668906181) (lf 9298059816646293913624) (lf 128107668906181) (lf 128107668906181)) (node (lf 14967038111) (lf 11007172644) (lf 14967038111) (lf 14967038111)) (node (lf 3252619) (lf 9224317870850037137422) (lf 3252619) (lf 3252619)))) (node (node (node (lf 918828892453732493) (lf 3440961) (lf 14093533210) (lf 918828892453732493)) (node (lf 12416622757) (lf 918841538447507508) (lf 134154512400466) (lf 12416622757)) (node (lf 999912930287337614) (lf 7379472340983537303592) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13429788193594314408012) (lf 90169080578056) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1261056276323049480) (lf 3244397) (lf 8560235096289913225252) (lf 1261056276323049480)) (node (lf 4094124061) (lf 1117005968225271886) (lf 4094124061) (lf 4094124061)) (node (lf 65426915254343) (lf 8043699245025388494892) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135043461982863572) (lf 1062926485121351692) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1324087980348211239) (lf 878288798956634136) (lf 1098986069003108394) (lf 1324087980348211239)) (node (lf 1663171) (lf 7379481334988652527632) (lf 1663171) (lf 1663171)) (node (lf 122610245066955) (lf 9298086864632337252424) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578660539) (lf 882783596853805070) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 130304007577741) (lf 963859941058854942) (lf 1108013059601662002) (lf 130304007577741)) (node (lf 1486246157188972619) (lf 9297933718055750565916) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1827025) (lf 108860308766770) (lf 1827025) (lf 1827025)) (node (lf 3244303) (lf 882795691481792538) (lf 3244303) (lf 3244303)))) (node (node (node (lf 783713206245908618) (lf 3457353) (lf 1108019656671526938) (lf 783713206245908618)) (node (lf 16577405111) (lf 954863187500105782) (lf 135256305746036) (lf 16577405111)) (node (lf 14027432137) (lf 9297978760649094119464) (lf 14027432137) (lf 14027432137)) (node (lf 1135039063399170220) (lf 1125974681820938248) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 6107144219) (lf 3408249) (lf 882796790993535014) (lf 6107144219)) (node (lf 16980091053) (lf 1144031964036055126) (lf 16980091053) (lf 16980091053)) (node (lf 14430134471) (lf 9371864819434403758126) (lf 14430134471) (lf 14430134471)) (node (lf 136905775440087) (lf 8707610877302113878028) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 31338833174537) (lf 963859940656201752) (lf 14093533226) (lf 31338833174537)) (node (lf 1468220762757857351) (lf 7822320286348798918672) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6241820701) (lf 9372081028500401651824) (lf 6241820701) (lf 6241820701)) (node (lf 139105067245789) (lf 8560036925811680657422) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 11142112670088899674126) (lf 918841537642201128) (lf 7748542345840383574084) (lf 11142112670088899674126)) (node (lf 59929625468997) (lf 9298086840443081441308) (lf 59929625468997) (lf 59929625468997)) (node (lf 1990891) (lf 1107993268392067105) (lf 1990891) (lf 1990891)) (node (lf 3440925) (lf 1062940778772611098) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 13020446858) (lf 3408159) (lf 107756703268890) (lf 13020446858)) (node (lf 104465417232550) (lf 981877088682983464) (lf 115461874925636) (lf 104465417232550)) (node (lf 130306155323595) (lf 8855419025868775440412) (lf 130306155323595) (lf 130306155323595)) (node (lf 1597603) (lf 13556596769) (lf 1597603) (lf 1597603))) (node (node (lf 1187857) (lf 3293515) (lf 7231871364596804927524) (lf 1187857)) (node (lf 1107989974287311014) (lf 1135007172595253302) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16174948497) (lf 7896107275837910876200) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279994892218925104) (lf 1044909887320375304) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 6107389979) (lf 3539321) (lf 1062940778772709414) (lf 6107389979)) (node (lf 4228341807) (lf 1144034163059310682) (lf 4228341807) (lf 4228341807)) (node (lf 16577650887) (lf 9298122879135705120814) (lf 16577650887) (lf 16577650887)) (node (lf 9372063017957968363734) (lf 882782497342308364) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 89462576903014139050622984) (lf 1134996726496591896) (lf 1108013059601661994) (lf 89462576903014139050622984)) (node (lf 127007486189767) (lf 9371846788543219826704) (lf 127007486189767) (lf 127007486189767)) (node (lf 14832853197) (lf 747672307484598280) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513900345131228) (lf 1044913185855193102) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 900812294652559497) (lf 3522857) (lf 409626) (lf 900812294652559497)) (node (lf 11879702697) (lf 954870334929666092) (lf 9076743949046417866822) (lf 11879702697)) (node (lf 8117504253868195217548) (lf 8043555122140730982430) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1621361843598065704) (lf 6051171642093026263048) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 6493974569610265067656) (lf 3408215) (lf 909817289648783396) (lf 6493974569610265067656)) (node (lf 12416622761) (lf 918844288233209928) (lf 12416622761) (lf 12416622761)) (node (lf 1089988771796639938) (lf 9298113868637915480104) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 7986896979) (lf 8560235080896750436360) (lf 7986896979) (lf 7986896979))) (node (node (lf 14966579343) (lf 3473791) (lf 115459861659686) (lf 14966579343)) (node (lf 12819226783) (lf 7822104113566684741648) (lf 12819226783) (lf 12819226783)) (node (lf 14564384921) (lf 8043699249423435006004) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812360920) (lf 1107962482066341900) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 128104984289417) (lf 927831143905607708) (lf 1098986069003108402) (lf 128104984289417)) (node (lf 114912455614661) (lf 6420178589958019465240) (lf 114912455614661) (lf 114912455614661)) (node (lf 8523604055) (lf 2105370) (lf 8523604055) (lf 8523604055)) (node (lf 1153061709118423230) (lf 107761669537806) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 95118293049483) (lf 3359031) (lf 1062958370958917658) (lf 95118293049483)) (node (lf 11289920815357227335731) (lf 963865988708352046) (lf 9076861044835752968266) (lf 11289920815357227335731)) (node (lf 114912858300559) (lf 8855392005370522796062) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255266891) (lf 1062924286098096136) (lf 8255266891) (lf 8255266891))) (node (node (lf 14228553884) (lf 3162467) (lf 8560181053094384680996) (lf 14228553884)) (node (lf 67623924949019) (lf 981896879892283468) (lf 67623924949019) (lf 67623924949019)) (node (lf 134704470319301) (lf 7527091331768779194412) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329169461) (lf 8707502790911056789516) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1315079681447624741) (lf 954852740864573456) (lf 127550328553514) (lf 1315079681447624741)) (node (lf 1564849) (lf 7600815242275805528080) (lf 1564849) (lf 1564849)) (node (lf 52232909840411) (lf 8043699252721969889338) (lf 52232909840411) (lf 52232909840411)) (node (lf 67627683373115) (lf 129751768203276) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 24741897609229) (lf 810737553727979550) (lf 1107996566926999602) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 8043492070646436053020) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 778329) (lf 1044926379994693665) (lf 778329) (lf 778329)) (node (lf 3514795) (lf 9003074035555431710734) (lf 3514795) (lf 3514795)))) (node (node (node (lf 43433863667727) (lf 3178821) (lf 15570108442) (lf 43433863667727)) (node (lf 16443154597) (lf 981883685752750132) (lf 9224480037820018114642) (lf 16443154597)) (node (lf 5436465169) (lf 7822203205952626606120) (lf 5436465169) (lf 5436465169)) (node (lf 132507057873069) (lf 7305658325498614562824) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1515673) (lf 3408241) (lf 9224317882944665042980) (lf 1515673)) (node (lf 4094009373) (lf 981901277938794580) (lf 4094009373) (lf 4094009373)) (node (lf 12618104422856315822150) (lf 7527082325669036064814) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 69827109511255) (lf 738667307521572876) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 127005875314855) (lf 878297595049787416) (lf 13288128554) (lf 127005875314855)) (node (lf 178125984563269) (lf 7379508356586416799760) (lf 178125984563269) (lf 178125984563269)) (node (lf 1126021967399051474) (lf 8043735291414593568844) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9298289549712696230074) (lf 9529671694) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 846773498580074636) (lf 1134996726899245086) (lf 1126029657402867762) (lf 846773498580074636)) (node (lf 8043708269824413548682) (lf 9371765730346996776988) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1810593) (lf 409633) (lf 1810593) (lf 1810593)) (node (lf 3457297) (lf 1062939679260966938) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 40134926016521) (lf 3178789) (lf 127550328487962) (lf 40134926016521)) (node (lf 1450033) (lf 1134999476013858856) (lf 127556503011396) (lf 1450033)) (node (lf 112713566560397) (lf 9298239962830412316700) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257831) (lf 14093918290) (lf 15638257831) (lf 15638257831))) (node (node (lf 82209907429036952849072136) (lf 3457357) (lf 90163309264932) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 918836589504331834) (lf 3825655833) (lf 3825655833)) (node (lf 63227757764691) (lf 7822338313941447966760) (lf 63227757764691) (lf 63227757764691)) (node (lf 132506789224625) (lf 1107960283043086344) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 85837127663781805736280076) (lf 3277179) (lf 1125991174495420454) (lf 85837127663781805736280076)) (node (lf 4228309023) (lf 1144046257687216240) (lf 4228309023) (lf 4228309023)) (node (lf 5973401673) (lf 7379517383576880857140) (lf 5973401673) (lf 5973401673)) (node (lf 2039929) (lf 1062926485121482764) (lf 2039929) (lf 2039929))) (node (node (lf 101716168335525) (lf 878288799225069596) (lf 16375513130) (lf 101716168335525)) (node (lf 1035941177416278210) (lf 9298239956233342550032) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 16980353237) (lf 88520081621004) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 882783596854001678) (lf 2089087) (lf 2089087)))) (node (node (node (lf 111060205011083) (lf 3309867) (lf 891820483057057818) (lf 111060205011083)) (node (lf 11879686289) (lf 1080958479508570156) (lf 129755660517446) (lf 11879686289)) (node (lf 8707854109071898083468) (lf 7822239229252087496734) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905372803273) (lf 7305550239107557474312) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7674638256168252833928) (lf 3391835) (lf 11006263332) (lf 7674638256168252833928)) (node (lf 16711622825) (lf 963880282359513160) (lf 16711622825) (lf 16711622825)) (node (lf 48933972369477) (lf 9371909852132142661672) (lf 48933972369477) (lf 48933972369477)) (node (lf 7718199347) (lf 8707908112678497615880) (lf 7718199347) (lf 7718199347))) (node (node (lf 270367) (lf 878285499884830736) (lf 127554489745446) (lf 270367)) (node (lf 516153) (lf 8855139796094808195088) (lf 516153) (lf 516153)) (node (lf 16711885001) (lf 9371846809433940754486) (lf 16711885001) (lf 16711885001)) (node (lf 9445854496202495295672) (lf 107761535320076) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8560081976655523119240) (lf 963859940924637212) (lf 945864778902454322) (lf 8560081976655523119240)) (node (lf 128107132035271) (lf 8043492068447412797464) (lf 128107132035271) (lf 128107132035271)) (node (lf 8523603999) (lf 747687706754334756) (lf 8523603999) (lf 8523603999)) (node (lf 1056889) (lf 108861181181966) (lf 1056889) (lf 1056889)))) (node (node (node (lf 112710479126669) (lf 3359035) (lf 1126008766681628698) (lf 112710479126669)) (node (lf 64324987412517) (lf 1135002774548742190) (lf 137452510462026) (lf 64324987412517)) (node (lf 122609439694991) (lf 8855419026968287068190) (lf 122609439694991) (lf 122609439694991)) (node (lf 15906726091) (lf 6125057697579801018376) (lf 15906726091) (lf 15906726091))) (node (node (lf 14429905055) (lf 3309923) (lf 7748542328248197529636) (lf 14429905055)) (node (lf 12752224443) (lf 1135019269370642508) (lf 12752224443) (lf 12752224443)) (node (lf 16443449557) (lf 8043618180232095678508) (lf 16443449557) (lf 16443449557)) (node (lf 13724936101522781667380) (lf 747674506507796492) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 99517413531813) (lf 1116982327450206224) (lf 135247849472042) (lf 99517413531813)) (node (lf 1548449) (lf 6715389541134645952528) (lf 1548449) (lf 1548449)) (node (lf 67626072694811) (lf 9150566947541339553850) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204713140467) (lf 135249326424076) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 26941055082509) (lf 900809546275553310) (lf 14093533234) (lf 26941055082509)) (node (lf 8560262142083443753096) (lf 6715371533333206204444) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 761889) (lf 3355787297) (lf 761889) (lf 761889)) (node (lf 3211529) (lf 135249460641806) (lf 3211529) (lf 3211529)))) (node (node (node (lf 96216999387275) (lf 3342661) (lf 15838576666) (lf 96216999387275)) (node (lf 34638307680295) (lf 1135006073083625524) (lf 135255500439656) (lf 34638307680295)) (node (lf 7583965257) (lf 7379508369780556333096) (lf 7583965257) (lf 7583965257)) (node (lf 139104396091565) (lf 9002758780282980319240) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14564139161) (lf 3539313) (lf 9224434976534976888868) (lf 14564139161)) (node (lf 12685107373) (lf 1135023667417153620) (lf 12685107373) (lf 12685107373)) (node (lf 135804250415303) (lf 7527091332868290822190) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975031351) (lf 7453223273088327909388) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1035927981531652258) (lf 878304192119652376) (lf 945866977925742634) (lf 1035927981531652258)) (node (lf 954875284611965122) (lf 7379517363785671557136) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1810525) (lf 9371909873022863589454) (lf 1810525) (lf 1810525)) (node (lf 68727731888189) (lf 6125057700878335901710) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1062952877763625100) (lf 783718705078321192) (lf 1108019656671526962) (lf 1062952877763625100)) (node (lf 1679437) (lf 9371783744745506291740) (lf 1679437) (lf 1679437)) (node (lf 9445732885817342951584) (lf 891820483057057825) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408153) (lf 1125990074983677978) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 92919001391241) (lf 3309861) (lf 135247849406490) (lf 92919001391241)) (node (lf 7583703087) (lf 819749701120606252) (lf 134153572876356) (lf 7583703087)) (node (lf 130306155323589) (lf 7379454321087469649950) (lf 130306155323589) (lf 130306155323589)) (node (lf 1108013067185733798) (lf 6124949611188743929864) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 114908697059469) (lf 3277139) (lf 945846087204552740) (lf 114908697059469)) (node (lf 8120639541) (lf 981886984287633466) (lf 8120639541) (lf 8120639541)) (node (lf 7718215763) (lf 7822347321140702724136) (lf 7718215763) (lf 7718215763)) (node (lf 1153054011328954544) (lf 107761266884616) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 14832607389) (lf 3441021) (lf 9076680881059448520742) (lf 14832607389)) (node (lf 8523341855) (lf 1144052856904466556) (lf 8523341855) (lf 8523341855)) (node (lf 8120901717) (lf 9371765743541136310324) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955257345633878072) (lf 1125976880844193804) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 128104984289447) (lf 878297595318222876) (lf 1126034055449444394) (lf 128104984289447)) (node (lf 44535120453701) (lf 6862891440528599253016) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980353181) (lf 9529729038) (lf 16980353181) (lf 16980353181)) (node (lf 14093889002893577273406) (lf 1044913185855258638) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 42334217707533) (lf 3506477) (lf 1062957271447273498) (lf 42334217707533)) (node (lf 16174686353) (lf 810743601377476654) (lf 9224471024023693590598) (lf 16174686353)) (node (lf 52232104534087) (lf 9371783745845017919518) (lf 52232104534087) (lf 52232104534087)) (node (lf 1117024664621465800) (lf 78074452492296) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 12147990681) (lf 3318163) (lf 7305793448880598712356) (lf 12147990681)) (node (lf 33539064422427) (lf 1117002669690388552) (lf 33539064422427) (lf 33539064422427)) (node (lf 64327672045637) (lf 7379481350381815316524) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846348531) (lf 9224434961141814099976) (lf 16846348531) (lf 16846348531))) (node (node (lf 1319071) (lf 774708755769425936) (lf 135251071254566) (lf 1319071)) (node (lf 466993) (lf 6641539514444890226704) (lf 466993) (lf 466993)) (node (lf 1794139) (lf 9298086854736732602422) (lf 1794139) (lf 1794139)) (node (lf 69827377979451) (lf 7748542315054057996300) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 32438747504683) (lf 1080971123422527516) (lf 1098987168514752562) (lf 32438747504683)) (node (lf 128106595147913) (lf 9297915701458217795608) (lf 128106595147913) (lf 128106595147913)) (node (lf 14967070879) (lf 882795691481792545) (lf 14967070879) (lf 14967070879)) (node (lf 2105593) (lf 111060204470286) (lf 2105593) (lf 2105593)))) (node (node (node (lf 918820095555379338) (lf 3350935) (lf 1126010965704917018) (lf 918820095555379338)) (node (lf 93091568025198314593337380) (lf 900818892459933748) (lf 127557442535506) (lf 93091568025198314593337380)) (node (lf 936862535504150670) (lf 9298239963929923944478) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 68727060930605) (lf 7305649318299359805448) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14362787992) (lf 3309929) (lf 9002920925262728740900) (lf 14362787992)) (node (lf 1548349) (lf 963883583041880142) (lf 1548349) (lf 1548349)) (node (lf 9003002018649834406084) (lf 9371846803936382615596) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028021) (lf 891789696731136012) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 98967590576290) (lf 734172511369134104) (lf 945863679390810154) (lf 98967590576290)) (node (lf 9445588753034933305504) (lf 7822194185559232315408) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 121510733439179) (lf 8855355999663247949896) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067163867) (lf 747675606019424270) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 90673421238059478307602444) (lf 927831144039825438) (lf 1062977062656868402) (lf 90673421238059478307602444)) (node (lf 58829979623499) (lf 9297915703657241051164) (lf 58829979623499) (lf 58829979623499)) (node (lf 106390194915959185433296928) (lf 344097) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293453) (lf 9224480000436622770190) (lf 3293453) (lf 3293453)))) (node (node (node (lf 113811198713999) (lf 3260743) (lf 16375513114) (lf 113811198713999)) (node (lf 11437512784544570728486) (lf 900827140072210486) (lf 137454792163436) (lf 11437512784544570728486)) (node (lf 14027448521) (lf 7527091329569755938856) (lf 14027448521) (lf 14027448521)) (node (lf 1135039063399415980) (lf 891787497708011528) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 32437673631771) (lf 3211639) (lf 9224471005331995918372) (lf 32437673631771)) (node (lf 12685058205) (lf 1117010366271782998) (lf 12685058205) (lf 12685058205)) (node (lf 135804653068499) (lf 9298059828740921819182) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204444672231) (lf 9076536751577721241612) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 22542605918217) (lf 927831143637172248) (lf 1107996566926999594) (lf 22542605918217)) (node (lf 1630279) (lf 7379535378184181071888) (lf 1630279) (lf 1630279)) (node (lf 6241869853) (lf 9372026969911710318676) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672121417788) (lf 8707601871202370748430) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 26941189316623) (lf 900812295390167080) (lf 108864805060676) (lf 26941189316623)) (node (lf 42336231399437) (lf 9298077833243826683932) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990887) (lf 13154656324) (lf 1990887) (lf 1990887)) (node (lf 3522841) (lf 891803990382395418) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 92369178460297) (lf 3227943) (lf 111055640870938) (lf 92369178460297)) (node (lf 3288670225) (lf 918828892922937388) (lf 9224480030123436720196) (lf 3288670225)) (node (lf 121509793800333) (lf 8043537107742221467678) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129453998121) (lf 8559919828922833928200) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 97316510998665) (lf 3473749) (lf 1098968476816850980) (lf 97316510998665)) (node (lf 12416639157) (lf 1135009371618508858) (lf 12416639157) (lf 12416639157)) (node (lf 7718264915) (lf 9371873823335123632168) (lf 7718264915) (lf 7718264915)) (node (lf 8255348851) (lf 8560199052099731406856) (lf 8255348851) (lf 8255348851))) (node (node (lf 10551960982613844549658) (lf 3359103) (lf 7748542329347709157414) (lf 10551960982613844549658)) (node (lf 17114325179) (lf 6420151563962208682000) (lf 17114325179) (lf 17114325179)) (node (lf 8120901657) (lf 7822320306140008218676) (lf 8120901657) (lf 8120901657)) (node (lf 136905775456441) (lf 945832893065084940) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 128104984289445) (lf 900809546141335580) (lf 945863679390810162) (lf 128104984289445)) (node (lf 57730333745223) (lf 7895909108658213191704) (lf 57730333745223) (lf 57730333745223)) (node (lf 6376087631) (lf 108860308766746) (lf 6376087631) (lf 6376087631)) (node (lf 140204578693311) (lf 1107963581577969678) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 1207006484530167821) (lf 3326259) (lf 1126007667169984538) (lf 1207006484530167821)) (node (lf 3959857203) (lf 900827139535339566) (lf 9224317903835385970762) (lf 3959857203)) (node (lf 12322848423588720623686) (lf 8043699237328807100446) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1925227) (lf 74770146344968) (lf 1925227) (lf 1925227))) (node (node (lf 12080873624) (lf 3473761) (lf 8707745998485074772004) (lf 12080873624)) (node (lf 67624193450027) (lf 927853684363739212) (lf 67624193450027) (lf 67624193450027)) (node (lf 119311307530437) (lf 6715425585324827770924) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329415253) (lf 6051171644292049518604) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1351843) (lf 837759150552727568) (lf 107756703334442) (lf 1351843)) (node (lf 1056817) (lf 8043492064049366286352) (lf 1056817) (lf 1056817)) (node (lf 51133398212635) (lf 9371900852629469298742) (lf 51133398212635) (lf 51133398212635)) (node (lf 69827243696219) (lf 8707809035685718540300) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 1417261) (lf 1144003926019784732) (lf 1044946171204288562) (lf 1417261)) (node (lf 119310502109321) (lf 9298239960631389061144) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114587343) (lf 11006910500) (lf 17114587343) (lf 17114587343)) (node (lf 3318163) (lf 8707908115977032499214) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1171471) (lf 3473729) (lf 1098993765584617498) (lf 1171471)) (node (lf 16443187381) (lf 927840490224205876) (lf 135254024044626) (lf 16443187381)) (node (lf 1712209) (lf 7527046293573482151976) (lf 1712209) (lf 1712209)) (node (lf 13429788193594314407980) (lf 9076536749378697986056) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1261056277933719577) (lf 3309933) (lf 8707809048879858073636) (lf 1261056277933719577)) (node (lf 8389107771) (lf 1135020366734786638) (lf 8389107771) (lf 8389107771)) (node (lf 65426781003847) (lf 8855355984270085161004) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135043461982863540) (lf 9395453964) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 161631296618535) (lf 756694357796782104) (lf 1126007667169984554) (lf 161631296618535)) (node (lf 1728707) (lf 7527055287578597376016) (lf 1728707) (lf 1728707)) (node (lf 138003676356819) (lf 9298113886230101524552) (lf 138003676356819) (lf 138003676356819)) (node (lf 9372081034555501134042) (lf 891790796242763790) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 103915460010125) (lf 963877533244899358) (lf 1126027458379579442) (lf 103915460010125)) (node (lf 120410416455883) (lf 7822203199355556839452) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105567) (lf 111055640870945) (lf 2105567) (lf 2105567)) (node (lf 3293455) (lf 891802890870751258) (lf 3293455) (lf 3293455)))) (node (node (node (lf 927828394321764490) (lf 3539273) (lf 1126034055449444378) (lf 927828394321764490)) (node (lf 12819292327) (lf 963870386754863158) (lf 137455329034356) (lf 12819292327)) (node (lf 16174948557) (lf 9371765736944066543656) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 882780298319118344) (lf 1974385) (lf 1974385))) (node (node (lf 50031738724379) (lf 3424633) (lf 891803990382493734) (lf 50031738724379)) (node (lf 16980091037) (lf 1144031966183538774) (lf 16980091037) (lf 16980091037)) (node (lf 16577650899) (lf 9298086850338686091310) (lf 16577650899) (lf 16577650899)) (node (lf 136905775440055) (lf 91268860657676) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 57727112241161) (lf 981874339165716504) (lf 1098993765584617514) (lf 57727112241161)) (node (lf 179225630408775) (lf 7896107262643771342864) (lf 179225630408775) (lf 179225630408775)) (node (lf 8389369933) (lf 88520082333708) (lf 8389369933) (lf 8389369933)) (node (lf 139105067245757) (lf 91268994875406) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 11142112670088899641358) (lf 927833893154439208) (lf 111063828348996) (lf 11142112670088899641358)) (node (lf 59928551661581) (lf 8043735265026314502172) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925315) (lf 909835981346619425) (lf 1925315) (lf 1925315)) (node (lf 3473693) (lf 11140382746) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 1122313) (lf 3440927) (lf 108856349114394) (lf 1122313)) (node (lf 96768768655502) (lf 981891932425502760) (lf 9076743947946906239044) (lf 96768768655502)) (node (lf 114912724082829) (lf 9150566931048665137180) (lf 114912724082829) (lf 114912724082829)) (node (lf 1089999768120737954) (lf 1126010965704917025) (lf 1089999768120737954) (lf 1089999768120737954))) (node (node (lf 9346855575561) (lf 3342667) (lf 7305658340891777351716) (lf 9346855575561)) (node (lf 1515577) (lf 1144014371850010678) (lf 1515577) (lf 1515577)) (node (lf 8855378520966094717072) (lf 8855337967672552390696) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057856721) (lf 1062924286098292744) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1286173) (lf 3187075) (lf 11140481062) (lf 1286173)) (node (lf 4228341791) (lf 1117024659922944112) (lf 4228341791) (lf 4228341791)) (node (lf 9076798002144061571270) (lf 9371909855430677545006) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372063017957968363702) (lf 891789696731267084) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 89464347826477860678582280) (lf 1135014318682636312) (lf 15838576682) (lf 89464347826477860678582280)) (node (lf 127008023060679) (lf 9298086833846011674640) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980353243) (lf 1044909887320236040) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345000124) (lf 9529802766) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9597722763) (lf 3162411) (lf 134148203626522) (lf 9597722763)) (node (lf 11879702673) (lf 963864889196724268) (lf 9224317901636362715206) (lf 11879702673)) (node (lf 8707800064226900869260) (lf 8043564129339985739806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905372803303) (lf 6124958618387998687240) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7674566190327676371080) (lf 3424599) (lf 945846087204618276) (lf 7674566190327676371080)) (node (lf 12416622745) (lf 927851485340483656) (lf 12416622745) (lf 12416622745)) (node (lf 1089990970819895490) (lf 9371900844932887904296) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 7986896947) (lf 115457848393736) (lf 7986896947) (lf 7986896947))) (node (node (lf 122608365592719) (lf 3506559) (lf 9002956955159259398182) (lf 122608365592719)) (node (lf 17114325167) (lf 8043465042451602014224) (lf 17114325167) (lf 17114325167)) (node (lf 14564368585) (lf 9371864822732938641460) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812360888) (lf 1125976880844259340) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 128105521160329) (lf 927848736091652124) (lf 1107993268392067122) (lf 128105521160329)) (node (lf 119310502125765) (lf 6862900447727854010392) (lf 119310502125765) (lf 119310502125765)) (node (lf 6376054815) (lf 137447141023770) (lf 6376054815) (lf 6376054815)) (node (lf 1153061708849987774) (lf 7453376396575170412558) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 112710479093899) (lf 3424567) (lf 13288128538) (lf 112710479093899)) (node (lf 1482805) (lf 981880387217866798) (lf 9224434997425697816650) (lf 1482805)) (node (lf 114912858267791) (lf 8043744273325080887326) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255266859) (lf 9127018504) (lf 8255266859) (lf 8255266859))) (node (node (lf 12282224793) (lf 3195235) (lf 8707755005684329529380) (lf 12282224793)) (node (lf 67623924883483) (lf 1080976071694614604) (lf 67623924883483) (lf 67623924883483)) (node (lf 14295916741) (lf 7822239236948668891180) (lf 14295916741) (lf 14295916741)) (node (lf 13724936103172250681428) (lf 78074720927756) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 160531650773029) (lf 963859940119330832) (lf 129749620244522) (lf 160531650773029)) (node (lf 1564833) (lf 7822176171160722800656) (lf 1564833) (lf 1564833)) (node (lf 67626341195803) (lf 8043708259921224646714) (lf 67626341195803) (lf 67626341195803)) (node (lf 114248139091603013227069498) (lf 9003074034455920082956) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 59926403964965) (lf 819744752982736926) (lf 1126010965704917042) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 8855148809891132719132) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 778321) (lf 1062940778772611105) (lf 778321) (lf 778321)) (node (lf 3547567) (lf 9076861011850404134926) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1215997190170869775) (lf 3195205) (lf 1099005860212703258) (lf 1215997190170869775)) (node (lf 1098981675520925860) (lf 981891933230809140) (lf 129757942218856) (lf 1098981675520925860)) (node (lf 5436448841) (lf 7895990182247599030312) (lf 5436448841) (lf 5436448841)) (node (lf 139104127639757) (lf 7453232278088559411208) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1777817) (lf 3457393) (lf 8707908128071660404772) (lf 1777817)) (node (lf 8389107757) (lf 1080980469741125716) (lf 8389107757) (lf 8389107757)) (node (lf 119311441748167) (lf 7822230230848925761582) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827109511223) (lf 738667308058443788) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 819750800968704162) (lf 810737553325326360) (lf 1098987168514752554) (lf 819750800968704162)) (node (lf 178126521434181) (lf 7527082309176361648144) (lf 178126521434181) (lf 178126521434181)) (node (lf 1126021967399051466) (lf 9298113888429124780108) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 9372076526007534436538) (lf 1098956382188814350) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1062952877965025444) (lf 1135014319085289502) (lf 16375513138) (lf 1062952877965025444)) (node (lf 8634004080183119200394) (lf 7600896313666168111132) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1777873) (lf 1318962) (lf 1777873) (lf 1777873)) (node (lf 3490065) (lf 11006148634) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 40134926082057) (lf 3195173) (lf 129749620178970) (lf 40134926082057)) (node (lf 3288719405) (lf 1144006675268616232) (lf 129755526299716) (lf 3288719405)) (node (lf 130306960629963) (lf 9372026939125384740892) (lf 130306960629963) (lf 130306960629963)) (node (lf 16577781959) (lf 1108000964973576225) (lf 16577781959) (lf 16577781959))) (node (node (lf 82209907429036952849055752) (lf 3490125) (lf 882795691481841700) (lf 82209907429036952849055752)) (node (lf 8120639543) (lf 927843788759089210) (lf 8120639543) (lf 8120639543)) (node (lf 5839167571) (lf 7896125290236420390952) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011597586640) (lf 1125974681821003784) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10478164998020239958028) (lf 3375485) (lf 8560172046994641551398) (lf 10478164998020239958028)) (node (lf 8523341879) (lf 1135043456478969976) (lf 8523341879) (lf 8523341879)) (node (lf 8120901719) (lf 7527091336166825705524) (lf 8120901719) (lf 8120901719)) (node (lf 66528440393833) (lf 9395585036) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 92919941079177) (lf 756694358065217564) (lf 16509747242) (lf 92919941079177)) (node (lf 1035945575462789314) (lf 5829873772398985314328) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 14832803997) (lf 76969169657868) (lf 14832803997) (lf 14832803997)) (node (lf 14093889002893577470046) (lf 891790796242960398) (lf 14093889002893577470046) (lf 14093889002893577470046)))) (node (node (node (lf 1155085) (lf 3326251) (lf 909834881834975258) (lf 1155085)) (node (lf 16174686381) (lf 1116987276527599660) (lf 9076861042636729712710) (lf 16174686381)) (node (lf 1695823) (lf 8043600158137004769310) (lf 1695823) (lf 1695823)) (node (lf 136905372803241) (lf 7453124191697502322696) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 417819) (lf 3473755) (lf 1098968476816916516) (lf 417819)) (node (lf 16711622809) (lf 963880284506996808) (lf 16711622809) (lf 16711622809)) (node (lf 51132995625029) (lf 9298239969427482083368) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896691) (lf 127552476479496) (lf 16577896691) (lf 16577896691))) (node (node (lf 270365) (lf 734172510832263184) (lf 129753513033766) (lf 270365)) (node (lf 516129) (lf 9297861653864642740240) (lf 516129) (lf 516129)) (node (lf 14564270233) (lf 7822338321638029361206) (lf 14564270233) (lf 14564270233)) (node (lf 2056315) (lf 9002893890470824935436) (lf 2056315) (lf 2056315))) (node (node (lf 8560118005452542083208) (lf 963877533110681628) (lf 1044943972181000242) (lf 8560118005452542083208)) (node (lf 114912455614601) (lf 9297870665461944008728) (lf 114912455614601) (lf 114912455614601)) (node (lf 14967070935) (lf 90168610865188) (lf 14967070935) (lf 14967070935)) (node (lf 1056881) (lf 9002902898769591320590) (lf 1056881) (lf 1056881)))) (node (node (node (lf 112711552868493) (lf 3391803) (lf 1062960569982205978) (lf 112711552868493)) (node (lf 64325255864357) (lf 1144009973803499566) (lf 9224471026222716846154) (lf 64325255864357)) (node (lf 122609439662223) (lf 9150566932148176764958) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846250187) (lf 738665108498317320) (lf 16846250187) (lf 16846250187))) (node (node (lf 12215107736) (lf 3342691) (lf 8560199067492894195748) (lf 12215107736)) (node (lf 137451705696443) (lf 1144026466477916236) (lf 137451705696443) (lf 137451705696443)) (node (lf 14832804037) (lf 7527172396562072010796) (lf 14832804037) (lf 14832804037)) (node (lf 139104933028083) (lf 76968632729612) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 810742502202319010) (lf 1134996725959720976) (lf 137447141163050) (lf 810742502202319010)) (node (lf 1515697) (lf 6862963493724590800912) (lf 1515697) (lf 1515697)) (node (lf 67626072629275) (lf 9298140900131284402234) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204713140459) (lf 9076897039547911536652) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 33538124849165) (lf 900827138461597726) (lf 1098993765584617522) (lf 33538124849165)) (node (lf 1663051) (lf 7600815248872875294748) (lf 1663051) (lf 1663051)) (node (lf 729169) (lf 10804936746) (lf 729169) (lf 729169)) (node (lf 3293449) (lf 137448483930126) (lf 3293449) (lf 3293449)))) (node (node (node (lf 113809185431691) (lf 3162439) (lf 1099008059235991578) (lf 113809185431691)) (node (lf 65424633258023) (lf 1144013272338382900) (lf 137454523727976) (lf 65424633258023)) (node (lf 5436416017) (lf 7527082322370501181480) (lf 5436416017) (lf 5436416017)) (node (lf 132507057627309) (lf 9076545756577952743432) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12416393353) (lf 3178869) (lf 134151425392676) (lf 12416393353)) (node (lf 12685107357) (lf 1144030864524427348) (lf 12685107357) (lf 12685107357)) (node (lf 14564384967) (lf 7822239238048180518958) (lf 14564384967) (lf 14564384967)) (node (lf 13798732086666477846614) (lf 7748371178268217606156) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 1384489) (lf 900809545872900120) (lf 1062960569982205994) (lf 1384489)) (node (lf 112163609419970) (lf 7527091316375616405520) (lf 112163609419970) (lf 112163609419970)) (node (lf 6241869909) (lf 9298239990318203011150) (lf 6241869909) (lf 6241869909)) (node (lf 68727329366077) (lf 738668407033200654) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8707709976289488437388) (lf 810740302842593320) (lf 1126034055449444402) (lf 8707709976289488437388)) (node (lf 44535388921925) (lf 8855337961075482624028) (lf 44535388921925) (lf 44535388921925)) (node (lf 942187) (lf 891820487016497220) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 91262283989018) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 110511187435657) (lf 3326245) (lf 137447141097498) (lf 110511187435657)) (node (lf 3288703017) (lf 837764099630121004) (lf 135253084520516) (lf 3288703017)) (node (lf 114912724033677) (lf 7600815249972386922526) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908841) (lf 630578717978099720) (lf 1908841) (lf 1908841))) (node (node (lf 97316511015049) (lf 3293523) (lf 1044925280483098660) (lf 97316511015049)) (node (lf 3825541145) (lf 981891933633462330) (lf 3825541145) (lf 3825541145)) (node (lf 63228026216531) (lf 7896134297435675148328) (lf 63228026216531) (lf 63228026216531)) (node (lf 9445818463007429755056) (lf 8560181037701221892104) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 990895282853224588) (lf 3473789) (lf 8560181054193896308774) (lf 990895282853224588)) (node (lf 12819325111) (lf 5756068777307456864272) (lf 12819325111) (lf 12819325111)) (node (lf 5973385241) (lf 8043618184630142189620) (lf 5973385241) (lf 5973385241)) (node (lf 136905775554793) (lf 882782497342373900) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 101716168335497) (lf 810737553593761820) (lf 1126035154961088554) (lf 101716168335497)) (node (lf 48933166964805) (lf 7379400274593406222360) (lf 48933166964805) (lf 48933166964805)) (node (lf 9298154428528259072156) (lf 2818842650) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 14093889002893308837950) (lf 1062927584633176078) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 42334217805837) (lf 3359023) (lf 13153894426) (lf 42334217805837)) (node (lf 8855234388183685070992) (lf 819750800632234030) (lf 9224480031222948347974) (lf 8855234388183685070992)) (node (lf 43435743043599) (lf 8043681222930297585694) (lf 43435743043599) (lf 43435743043599)) (node (lf 1117024664621465768) (lf 9002650693891923230728) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 14295474329) (lf 3375457) (lf 7453367401470543560740) (lf 14295474329)) (node (lf 67624059232299) (lf 1135017068199903304) (lf 67624059232299) (lf 67624059232299)) (node (lf 12544200349672429731908) (lf 7527055302971760164908) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16577880275) (lf 134149546344456) (lf 16577880275) (lf 16577880275))) (node (node (lf 1319069) (lf 783715955024183312) (lf 137450094542886) (lf 1319069)) (node (lf 466977) (lf 6862900443329807499280) (lf 466977) (lf 466977)) (node (lf 67626206978131) (lf 9371873831031705026614) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727732068443) (lf 8707773006888699510796) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 1342130966160048171) (lf 1116982328255512604) (lf 1107994367903711282) (lf 1342130966160048171)) (node (lf 128107132035269) (lf 8043618169236979400728) (lf 128107132035269) (lf 128107132035269)) (node (lf 14967038159) (lf 882795695575695396) (lf 14967038159) (lf 14967038159)) (node (lf 2105585) (lf 115458251046926) (lf 2105585) (lf 2105585)))) (node (node (node (lf 918828891648401546) (lf 3375425) (lf 1044950569250865178) (lf 918828891648401546)) (node (lf 11363716799950966136882) (lf 900827139937992756) (lf 129756465823826) (lf 11363716799950966136882)) (node (lf 999913480378728590) (lf 9372026940224896368670) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 62129722466349) (lf 7453223270889304653832) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14362787998) (lf 3342697) (lf 9076707901557701165092) (lf 14362787998)) (node (lf 4094124085) (lf 981897979403911246) (lf 4094124085) (lf 4094124085)) (node (lf 1761367) (lf 7600977387255553949740) (lf 1761367) (lf 1761367)) (node (lf 136905641074869) (lf 945832893064888332) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1368103) (lf 878287699444989976) (lf 1062957271447273514) (lf 1368103)) (node (lf 1614019) (lf 9371720687753653223440) (lf 1614019) (lf 1614019)) (node (lf 138003542139091) (lf 9298077857433082495048) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067032763) (lf 78068144357390) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 97318390243469) (lf 954852741804097566) (lf 15570108466) (lf 97318390243469)) (node (lf 1486246156383649867) (lf 9371702679952213475356) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1827037) (lf 137447141097505) (lf 1827037) (lf 1827037)) (node (lf 3326221) (lf 90162772344858) (lf 3326221) (lf 3326221)))) (node (node (node (lf 96217938911371) (lf 3293511) (lf 16509747226) (lf 96217938911371)) (node (lf 12416639143) (lf 918834390481076278) (lf 9224471044914414518380) (lf 12416639143)) (node (lf 16174948559) (lf 7822239234749645635624) (lf 16174948559) (lf 16174948559)) (node (lf 1080994218401956012) (lf 1044909887320309768) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 50029859676187) (lf 3252619) (lf 91262820892710) (lf 50029859676187)) (node (lf 16980091061) (lf 1135024764781297750) (lf 16980091061) (lf 16980091061)) (node (lf 14967038163) (lf 9371846805035894243374) (lf 14967038163) (lf 14967038163)) (node (lf 140204444672215) (lf 9224110704167666089996) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 57727112241189) (lf 927848735823216664) (lf 1126010965704917034) (lf 57727112241189)) (node (lf 47834058006599) (lf 8043618164838932889616) (lf 47834058006599) (lf 47834058006599)) (node (lf 6241820749) (lf 9372081013107238862932) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792886373586534460) (lf 90169483231246) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 34637770743847) (lf 900827139132686376) (lf 9002902928456405270596) (lf 34637770743847)) (node (lf 59928551710733) (lf 7822347314543632957468) (lf 59928551710733) (lf 59928551710733)) (node (lf 1892547) (lf 13154394180) (lf 1892547) (lf 1892547)) (node (lf 3375389) (lf 909818389160312858) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 109961364504713) (lf 3309863) (lf 115454224252954) (lf 109961364504713)) (node (lf 7583703081) (lf 918841537910636588) (lf 7748542346939895201862) (lf 7583703081)) (node (lf 130305886822541) (lf 8855193846986918133790) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500509225) (lf 8707493781512778776584) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 114908697043081) (lf 3490133) (lf 1125990074983727140) (lf 114908697043081)) (node (lf 12416639145) (lf 1135014320964337722) (lf 12416639145) (lf 12416639145)) (node (lf 12470512453668972429395) (lf 7896161319033439420456) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7852679251) (lf 8707773004689676255240) (lf 7852679251) (lf 7852679251))) (node (node (lf 86441664369572614550798350) (lf 3383707) (lf 111061815083046) (lf 86441664369572614550798350)) (node (lf 12819292335) (lf 6862873421732043227152) (lf 12819292335) (lf 12819292335)) (node (lf 14564384981) (lf 7896107282434980642868) (lf 14564384981) (lf 14564384981)) (node (lf 136905641238745) (lf 1062926485121548300) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 101716168319113) (lf 900827138327379996) (lf 1044942872669356082) (lf 101716168319113)) (node (lf 57729259986953) (lf 8043483061248158040088) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523604059) (lf 270362) (lf 8523604059) (lf 8523604059)) (node (lf 140204310257855) (lf 1125977980355887118) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 86321394720907) (lf 3391797) (lf 909835981346619418) (lf 86321394720907)) (node (lf 7717953587) (lf 918829992434565166) (lf 127556905664586) (lf 7717953587)) (node (lf 100948774286038799349235726) (lf 8043708244528061857822) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8255283307) (lf 882780298318921736) (lf 8255283307) (lf 8255283307))) (node (node (lf 14228357272) (lf 3490145) (lf 107763145932836) (lf 14228357272)) (node (lf 67624193450011) (lf 954875282128011340) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368595) (lf 7527082324569524437036) (lf 14564368595) (lf 14564368595)) (node (lf 68727597867093) (lf 639588116256112652) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1368227) (lf 900809545336029200) (lf 108856349179946) (lf 1368227)) (node (lf 96718788214909369626001440) (lf 9297870661063897497616) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626206978075) (lf 9372026953419035902006) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243696187) (lf 115458116829196) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 26941055131685) (lf 756694358199435294) (lf 1062960569982206002) (lf 26941055131685)) (node (lf 128106595131529) (lf 6346391615862070296604) (lf 128106595131529) (lf 128106595131529)) (node (lf 14966972575) (lf 17248321572) (lf 14966972575) (lf 14966972575)) (node (lf 3350935) (lf 127552879132686) (lf 3350935) (lf 3350935)))) (node (node (node (lf 25840603766799) (lf 3506497) (lf 1108000964973576218) (lf 25840603766799)) (node (lf 12685058213) (lf 954862087988478004) (lf 137453047332946) (lf 12685058213)) (node (lf 5436465229) (lf 7822194198753371848744) (lf 5436465229) (lf 5436465229)) (node (lf 13429734148749316948012) (lf 9224110701968642834440) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 10330573028833030774792) (lf 3342701) (lf 115459727441956) (lf 10330573028833030774792)) (node (lf 4094074925) (lf 1144027565989544014) (lf 4094074925) (lf 4094074925)) (node (lf 103367511432038939215151174) (lf 9371864818334892130348) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1117027414004367540) (lf 1098955282677186572) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 161631833489447) (lf 774708756306296856) (lf 909835981346619434) (lf 161631833489447)) (node (lf 1613893) (lf 7822203192758487072784) (lf 1613893) (lf 1613893)) (node (lf 138003676356811) (lf 9371900862525073948744) (lf 138003676356811) (lf 138003676356811)) (node (lf 9372081034555501134010) (lf 945833992576516110) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 130304812884133) (lf 981874339568369694) (lf 15838576690) (lf 130304812884133)) (node (lf 113813212455051) (lf 9297942725255005323292) (lf 113813212455051) (lf 113813212455051)) (node (lf 1826977) (lf 111059332055090) (lf 1826977) (lf 1826977)) (node (lf 3375377) (lf 909817289648668698) (lf 3375377) (lf 3375377)))) (node (node (node (lf 927837190414786698) (lf 3162443) (lf 1126035154961088538) (lf 927837190414786698)) (node (lf 135802505322663) (lf 981884785264377910) (lf 137455463252086) (lf 135802505322663)) (node (lf 14027432081) (lf 8043618178033072422952) (lf 14027432081) (lf 14027432081)) (node (lf 13577380161132188991536) (lf 891787497708077064) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 3959676955) (lf 3449251) (lf 909818389160411174) (lf 3959676955)) (node (lf 9298010295745849426076) (lf 1080983768276009050) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 135804653068487) (lf 9371873826633658515502) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775308983) (lf 9002758782482003574796) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 57727649128485) (lf 981891931351760920) (lf 1108000964973576234) (lf 57727649128485)) (node (lf 179226167279687) (lf 8043681215233716191248) (lf 179226167279687) (lf 179226167279687)) (node (lf 6241755165) (lf 630578723279699976) (lf 6241755165) (lf 6241755165)) (node (lf 139105067180221) (lf 9224119712466432475150) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 97318524477583) (lf 954855490918711336) (lf 9002920942854914785348) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 8855392004271011168284) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925283) (lf 13288874054) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 1107976775717404698) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p41236 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e8409048b3825e0b6c07e810a901704742a888b310150dce3388372821f04cc019857f021d4f7e09782e50062043a9eec7ab0af21b143bb53db8d660d7426484a6a7b30a6c28e87e58baa1f9406e43e580520f929ebc1f726094f56410815ea7074e0c1b353d3853206229e8c0e3003921f601484568fd31fa4431887ca79f23ac3f3c8c10fcd4f36110847101151fce48188c10fe6037e09880dea7971abc9e4c6090c0d224648f889108814e962c093a51aa21dda9e3c35907560dba9e0c58105d21ddc0858d5192321ffe46087fe9817182c1e64bed9aa2302c5f68103179535469e08c3501ee3542949c3590d664a4a3e3c7c710154f1630d829927874c0c34253c181fa03d462953bf858e06e29dec26503c94eee28a812f053603843fc810aa7730ba42c0877326e61c429dbc2e90b024ed6097810ea73704c49cd53b3843a1f0242dc33f01be216c3f7c8ff0fdd4ec642d833e8f8304c43e0538f8fde23fc3f147c58262240c3e2938e913f1f1444f484b8f8e212a422c91f108931f663e810ca75f0a6c38880e112064eb646087f2a757085434253a9805600129d3c13d00094e96174810ea6eb1b049ba53a38baa047c9d0c803116d1f963f788ff11751f0e3e187e491671f1c459539f91c6200e48f8802a6cf4d9c44d47c98baa22dc3e4880302394e761ab8372a73703843fc810e91eb242447a539984d21bca9cbc0e301a94e5631a81aaa7230d5c9c84153827a054a9c9c0bb0db54e462698372a71f1fcc06e538d877e0dba9b4d36902914e2e3e387e8a7134a842f8529f8be20acc94f53878f6e1ed430681910c6d4a362f8928d07ad4e161b29383a6d2051a3fcc7f912261fb2473c7c311cd4e06480887b91d221ea412c7c710494dfe01480048f83023c3f187c10fde037a024c04900094df61bf937b86ce4de6958886ea6ef08842388684a6eb0b8c3bb537391f624464898910a6e34a440dc536f8d7e14542bc87150972226447d536d86d221b440b814aa6d74ba40af5369902a21ae45a886aa6cf23fc48a47f58f8e1fd29b2c14d03554d8e1b288658be2219496ec90711894b061fa92c08f97241c3e5482190424b741bf536189f60e429afc7b10b7a17b29aec589022d4d6e18d8128a6b318bc3964bdb845605340d44bd997b20b7416c8bda97b32f641738bea87230d641c8534988f64d229abcc7d021d4cce2ea933309754d4e2ea93530f254d562ea879726a7247445b5351826e0bbc18b8354a69f4d0c2b15287869e0d0c943534d8d62181a9a5c22303d54d261b583c488a70d5c23a85b1268a114c2f683dd0a4e0dca2eec5dd0bbe0d529a3c36b0b16109234bc7b70d2d4d162c1858506e5216642c833ea51f17c494781b688a711d422985eca687128c25286b90acd4d061ab8370a6574cac19f533f827a04fc0d4533d8ffe0b243e2885288a70e9c229533b86b2001299cc6b50e094cde3e388c291fb1f0447e4c7d8baa1fe448988b898c331f41898c60896f15bc25b4833922620ca25bc59b096d094e1818252a66b04dc2c98051022d12de285848b0baa12dc999c8b91133244c44c48bf8f8a22fc2ea488f9182223a998c2890dda4cbe19f87972657215c48ec91f12394366872854b21b1094e16b828904720cfc9958252907f244c41f532d84b20cfc995c83f12262162994c52d0e554c9e162913ca64b192c33c53238c661cb2990c64b0ced4c7e11582f3029a0792420c8ff10814c7635a8606a637053498cc2f304cd4c5e179822b06a94c5623d836b07994c4e3258606a6231ffc19f87c510bd37462c8878a9b9f37446e78354a61f0c5c166530d827a096c0c68152a5ff0d5c97f52bda57a06e2966c5f1259a05723edc0690fb621ca984c2e926112076034881d0fb723dc3ed484d923e2132985c60b21d11e5e3d48796a6131eac2c0833f021e2164983c9130ff14c163d7868326070cfc47388e910b94c063d587af0cb94bfe26384a6a5fb23dc48552fb8baa22ac48f88b69147247c45152f991c64bde48f8890a5eb209c46cc90711b14bce1328154a5e31a742f852d987324b6243bc8b510ed4bbe26b80d6a53f23243ddc7bb253d4bb60fc81baa5d705740a492e99bd22062417c0e3017d1efe3df882ea5cf20bc1b287bf10d94b9632483db257a06ea971d2b906f94b863df8820a5bf20841c092dd8f7e21e23ecc9090fb14b6e27d80d6a5af10dc96b52d986fa057443b88b5103d4b5e32092c3a58617c2441c8f71105205e3df8816a5ab0d6c2068372a5a7052c968cde9104d225e45a8896912b238444a52cf8be24b3640d8909118d4b2e0bb81489bd3241c4064da59b4a02bc6f452c9898e0312963c6410f7b1ef41ec528da51a220a41dc8e110754b16013807ea587233444283daa54b232495252c187b24afe9598364a57b20b4442c8b511091ef644285f10f7a233295dc381257321c444052b787e64ad61ec8369256721fc958c90710c94abe013809100fd4ab60b7815ca55709a40b047b990521ee440d815ca553009c00252a787e60da2952c69b0be14a8e2f883812543231c438c90910e14a7e41581b8a53b17c494781baa53723dc41552998f764a5e46485f0a52b17f42fd929389f612a2948c5f1251f20ac946c8f711914a2e41492899212206a943c13f04054a16236821f0c3a1a0a941c3830785) (ReplayFast.packedGroup 6 0x24443b9543b883a4e729b7c1c728853796a1d8de5260302cc8564de5a84a37a494b88d125364ff447a872f038e4c040dc81b7056607c4a25944d016250f42f985f5289e09a40b3816f028a08e46f2936ea89f1bcc378878d0ebe051c3b4861b0cb9513626e9047058246caa25c613287951261cd837ea88f4e941c654459b6a20329ccc78d2731510e0c08146a88309a40b6543f87e60da424583d8a87b05a40b78146a87702cc8eb5439842a4ec29ecd29b1bd24f62a1bc7d510594ffe1c6839306c94fe617d878aa7eb05b40b581f102de4fd29fbc42f07194fd60db93efa5a2051a9f6c6b10ef61d929f5c815105a4f629f3c3f327cb4afc1eb53e190d2234433053dd8f7e4f660a381b7279b05bc0f88168a78b0d5c00253c18e1e4ff447a86f0a7770bb40f553b986224f829d7c1cb07ee19829d5c70f0d8e194c31053a5885e0f5a9c6c3d707264dd61f6836ea6df0c2c14482d70592213486d817f028d4d660599106a6af10dc1c0534391ce22ea998c01701554c8e1879330901704b44055317843e4f12984c12f26ad247e3d593b8922704c49ec4909825e4e92483c7ad275d23fe1ae934291ef15ec9dd47b18f624f92478c12f278123be3d5936e91d304bc98440e18a2e0382470c7af27d90dce1ab8372880315dc20048db8f564f9a460c7ad26e922d63d793aa8f6b1ed49ac48b1854a4c5a431c7b526451c563d687148e271eb4389410d825e0432085c12f02151e4e3d487928f2b1ea43ca478f8f521e3a3c8c7a90f21022609980888e231eb4388408f8266023a045c133011519fe3d7867e8d0b1ebc34240db8262036a06ec13101b91dce3d587728eef1eac3bb47718f561dc23bac7ab0ee91a063d786809003218c4004855918222c2404c8c1101120f642a883c8faf21543eb47d190aa1f423eac8b50fa91f3e45a87ce912723a4449488d91d2223241cc8e91071229e47f88a6913723fc44d484791fe211a456c913115922264898888909f244c42748ab923e22aa469c8e111e1234647b88da8fa723dc3e948cd9212234a3e6c9090f99230e48388ee917b241c46845f1919a17c22eac8c30ba922ee45e85d4917322ec2ea48b79172175242fc8b70ba90cfe42f833e90bb217419f537786ae4aa208ec12d0239047e096811e811b04cc0464121825a04829aec46d27f14d6e3d893f48f671ecc9f553298f6a4ca29a4c13b27ed4d1e09d93ee87cb0d6c1f2534585c64f7299bc133279922ce2ba88b2a66b1ebc9bb531b86ae4d12942c5272691494e09b935c9bc304d49ad4bdb854a2f6a6e8c47b268d23263d98dd08f6f0a9498d40ad827602b2053c13b014d029609d80a4815704ec055436f86ae0dba054c13b0151045e09b811687cf0d6c1f346958f6e1a52349c7b70d251a463db86908d1f1edc34744a586ba1292251c35d0945231e32483d8918b1ebc942436d86ae0db21c7c359071d0e2e1ac838a871b0d641c644a786ba129a1f1c35b07c50fae1ad83ea82cf04fc0b34169827e05a21f4c35b07d11e2e3d9878a8e5b1ed4396416b827e05aa0b6c13f02d91e9e3d887a68e571ed439547298f6a1ca2393c7b50e4d1c963da872482a304f40a8414f827a053a0aac13d02a904a609a81288f4b1ec43d247a38f621e8a3d0c7b10f411e263d987888f0f1ecc3c347858f661e121e4c13b079121861ab938c90570be499a482391fe208a40dc7690ec9203619f85d5266e218222dc45b23be20348e490a702ee071ca13480d901a206c0e3928e903736c46d985f1119223dc41581b7037607040e493ff04e209ac929480da15a071c2f888c71192231448488f7120e206c415880d037237846f1c159028d37860e381f703e650cc0af8de11bc605cc0a582d724a702c442bc33f0592213442b50db90ae0cfa22dc26f21b602cc22d9252a86b0cfc4318860a85f02cc86e50dba1b602cca1750dba86a02cc86d5435838e17c446488c511ee241c415880d037208f40a5543382ee057aa18c6450c8e18fc8b7542f84de116e2f888c7015e242440d815f02ee3f8222ac45508b647c4356926488b71aa435591d088ab1a9435386a323a5082e22d85db08a9081e1038345041550b61f98364a85707ec4718837923e20daa14c871101d509e96e8146a84b23142f844a986ba12a2a11c53525854de69bc837ea8434ae41ed541fa6f60df2a0ed37906c9506e2588366a8330e641b15417849a051240ec81d02c11f7645a87dc9153224c47488a8a82b05f40af490d91c22432a09c16f259950460e381b8a58f0fcc963540f82964b762f892dd101950369448866a81721941b452998a9e4b0a485c6450a9e0f6a3a5c74b2532242a978c8c925e150260bb8146a80f21dc1c048cb919617c2a02c647058e1a8c94e5403a59e057aa00d2df02c14ffe9678160919f233c2f853fd918e17c29fdc5f706dd4a861cc83649aaf17c4950837c9aab355c66786551aa90386097829701c11b463688606a7f31ebc10f861d0d094fde11680a8a7eb16cc3d353f38b72141a077c0ef01850f26242823501550f1e1e385e707914fc623d85850bd91a0e3d78682a7df120c05453ed842a1a029f5c6d90b1a1e1a9f4c7b305521b5439453e785d21dd29f2c5c106521e9c3d286b50c124c4a9f1c5210b6e11d42f6440186c2119c20053e1825a117c03293a18baa)) (q (ReplayFast.packedGroup 6 0x1d74178878a9b730bdc3c546f385461ca20bfc26b1bc6437c39781c702fe4b5c902417f838e05fc92a860d27b105fe7048e0d038e055c94b85f1284a4a6c44188771bd206e40db936f060a3a9c3799223281e051c14882d702fe436c41b81fd070f10dc1c346f38c264f1c1d583ed288d116e3dd8810883b071c9ec4387a71a0df21bcc53507e61072135d4c3252e220c13583f307b214d42f8886b27f509ae22d94c3217e52bc22d8387219236e46de93fd11ea17c443b929711a2220c94d91f51eee0de42ff93771de6072c1fb93af037206dc1eb83d90ed215cc16e82b303e610c421a85350ec252ac3c684d70dde0dfc379851904d50de622d94af070e43242f8887723ea3ddc6df8dbb0d724ff4944929711a2220c94d946b1de642b4137816103e20de426394d086f31ae41c9837906fe10bc26b92c5094a52ac04a84bd29755346253836d0a6a0fb446354c388b6530aa67c3f3299b4a5c2f8888310d6532e1ec94c78a6a1072a4ac4c726810de61c994c706f10e1e22d8de3070e0fcca3f85f1085e21ac86f8365072613ec1c553fb8d72107625384ab06d10e1e22d94c30d724a5c94d888311a242fc6dd8dbf299617cca358ef3292a0e1c9fd93410716107420b84bd09e617b21c3cdbf1b760e9c1d28387297652aaa4ac42f070a5252a65d361085e0f6c29a93a5070652aa405c5a11015532627d94aaa987378c86f54b187520dbaa57c45b21154ffea3f85f1085e21ac9ff547b885e4d829d2c4fb071d4c1626184a688b71cbc0e3845b25af0fcc94b85f1284a220c468886b1bd20f64330865f06ca0da40a581470ade0b8c362947aa3eb10dc96b94b907013a6e26b94aa88b74b746f194af08b63a6c0e386e3274a4a5c2f887d32536220c4688877037206dc0f8830503f207cc98294c329623cb47d291f5255e10bc1c094c787b652e626b94b8a98b1ae425354c3838e1ae4a0483ed07b2197ca3485350cfa17cc253836b097a1314a5ec6390c6a0ab43945409898e4e729d2cde308b63a6c88986b9098e4a5c44184a70a6a231c1f6939c9e7f2364a124e9ba40a071c94b929b037206dc18281f1284a37a446888830fa64494a4c81f903e63a9c7db9305077e3cfc9ba93a5255d116ea5781c708b61ae4a5e92970be250944418de929325024a6085350aae15744638da507da131c43b836d094a0e4c26b852106fe37fc74d83b90bd94c160e383f7007a00ec9d7814707ae197c09782e908ca05dc0b99304a9831ae497f54bf82ee3872a5ec45b0d7252bc0e39297284a4a6c4418de9036e07c488c9409225a4dbc73584c7094e14d446383db25ae0fdc2178f7d255e3bf2a5dc5570aba17b2a5cc535295552de29084a4a95f52bca5c860b296d52e6a578de3297213ec90283a9071a4a5c2178883292952e6a5794b789f6116aa5ac7650f160d043d354b38982129aa57d4b30bea182ca128de9295d52ce0e3838f296a5214a5954b5872210bc94b888307b614d4a55845aa9670ed4a58d1131d2a4b74a4c54af88b6502426384a4a813071c8899409241952b626284a488b7378c328872f08b64492a55c6b9095151b694b85f1110621aca3654a98126014aa53c25d0dbd06663068198a94b072c77354078be210dca034199833209dc0b554a388fa1a4aa4bc635287b11dc349539990ee0dfa980d3fd0be24a5c47a8885253623441ec81b70372198429a81f105661da40b693990ec1378e6f193009bcb02cc7734de3838e378c6f29297284a4a6c6f481b703e218340e3943ca9270bf43b2543f8e5218da9ecd29727b250929acc0b32035378ea4b8de3217e0fcc2f8888507b2152c7f34de3a6b2071c9fe85f1252e509447a8885253623446f481b703720acca5183d90cc214d43b487610f1a378c9ac85f1110a528c1eb842f10d6525c24484d709ba50fc8fa94930c160e42a51c1c726b24a5c94d81b703f207c4a128de9293217c4442949707ee0fcc7968fa51d2a009c048807f085e0f6c2a59036a9430d9401d949f8fae21b29f2c42f07264f92a4bd49726b152763df81b6a9370e941c647638c160ea41c647618ec617ec3b05497a602122439781c727fa4a5c43888f5253623440db81b903ee07cca4b949b292602c430b949d06fe0e041c98461086a4dd432f86610d060b74471891d109a1e54164826f0de552760589046a937071ca128de92932525c2f8888509121374a498e9b10c20fb41ec854b208d52660ba8146a92f17c444284892926182c1d4838d085e52569ba83d6a9271944397845aa92311cc1b754858c165212a34c1c728d1523e404833ea91b14d41ed548ba51606daa44c11d1012214a138c1f902c109ae138826b1019378e6f186f2a90f224c45d548587520e3aa41d38906fd5206255939ca8ff0fcc946547d8a461ca2a3dc8c50ee624444725479849a052aa3bc3570c0d51d6142947385420342a38d29703f24a6c0db546f87320dfaa36c36909260f62a35c1cb07ee51a640d853507b1519e0fc81b6a8cb038c0115463873e0dfa40dc1b90cc20acc40d545d837a5174a30c16f02a1517e134816f02d551761f6865706de0e4c31153ab87da4e741b784ab07264eaaa2dc3a11c81516638786caa57710dc95d83d6a8af0c7c1aa545587260dfaa29c3f30a961ef2a28c47f0155513e29880c2a89b097c0aa544b91f6) (q (ReplayFast.packedGroup 6 0x52760c78168a917023414d851d0fc651ae3f780dea8bb0fb49465441a53606eaa16c64d0052104c1f35427838a509aa0ed48b02b94e361cc941d06f94e1e44487e0a6eb19341f3530185461caa19ac133117622e43e187ef011a0cd406f5295822e0bd406151f58b1e0bbc08b4e0d8b06159a6ffc2f903d537e619281289b930e4c31c4dbf863e206e15082848f1b07c4a2047638f7621ca2a8c5bd08a10e1e0588f9286e33b440588f1c84d7244442c415b84d6056c305860d0be605fca7386b906ba04f494b85f12536220c468886b28d60dc46e583870aa21e341ec8535103606f40a881a31b7d15460bf94e706ba09ac0ad860b252e4a6c2f986b911062344a35860d06e2372c3b18387827a02bc94743718be221dc1ae813d0aa237fa0adc37102b605fc13594e7027a0e1c6e592970be24a6c441886b037206f40e5815103461d8c6e48dbfa366468c744839b1b7d37263c683d7085e0d741c68393000a4e3425583631c1a3cb26dfd42d23451d8e0bf8dcb027a3e649bb8f20870f0dc413594e706ba05fc09e83871bfe4a5c2f8929b10ee06e40dd81cb03e252e42a8cefd000a47d40138f7c870f4a446e481ba86e305fca73813d06e20e1c94b88831b7e154494b88830fa60e1c0ad837102fe09aca738dff0ec60fcca3f83d9086e03f46fc92951f3137e60e5803c8aa34a5c441838706e205fca73813d0aa236fe6e58df90f1b0d74a4e455182b60dc413594e702fe36fc980855103961e326e4c1f1297237222a8c13d06ba1ae430383cf0aa24a561ae813d000a009c7904551a6c24a5427d855d071e0eb422b438782fe09ac30b94e706ba122409e872f070e4a5c2a88dcb251f3b749548f649b9707e494743879ffa06449c394b902d605446e5815286e305fc135861729ce04f432883cf06e24a5c4419375070d4fee1ec80fd00794eae031808ca6eb50241f68df9820a0f621c3c5f110ee4a5c44184890e5e15448238edd070e4ddc7b2455191a2220c94d81cb07ee0f5c2a883d882b705fc135815b252e232c94d883b037206ec05781bd03e20554a5c82471ffa09bc12248af83964dc20adc17f04d6185ca7384890e5e0b0494b93fd2536220c46892891bf20f5c1ec8551037a06d40a8816f0322056a2a8c59d036e198432f8573042a118c2a8868311ce22ba6fcc3ed07e6502481b4df584de057a6e5c31f05e6088c14e8da106a937266e48dcb27b11d8e6fc9113032205446fa815286e30d7409e8763290a0ea42db837106de1304a61530187da0fcc9808191270e05440a994b11be94c061f9911307524dd2377c31b059909ae377826a9d3702bc72346efa52e220c1f983d90be221ac9fd94e684d7542ca7386b902fe1bbc13591a3252e220ca7393ab07b214d4a60426b84d62156057903684d74a5c94d81b927fa2334441945d04d51bbea8593010dde468a429c4d709561292377d50b27561bba3c6d29725363a6c0db46efa52e220c1ec853502fe0acc9fe88f52536539c3288853036e06f40aa86b9094e52ac26084c509ae36e43b0878d0dde1c3c8f34853a52e220c1eb83d90b3a2344a7384890e5e06d418286610ae60b7408282c90aa2215442953abaa16509446193fd119a539c1f693ab273a13148f35301858240dc160942511864ff446692971106539c35c950d04d709ac1ec4e9ba52e220c1ec8535036a3a6c980415b82b63ff2a86c3ed27564e742629074aa17419405791d6aa1302bc83255078156015aa30c1bd28c154167c68f5b815e3d6aa81d0fb2a0302bc7f954ff8a6a4f6aa65c3f3299553f617582cca7f714d49fd54fb9ec202bc7ca54f985e6088c1aa5457831e0542700c44325f21a0a6fac2f31bea444ca5c816b0446515a6ffcdff1c0244643068191297205440a9816b04460bcca2bc29d28ad53de3878624a9eb1b643b252f3827a4bca0adc26f02b5504e38786c8a55b4ab40a8528fa8264a3aa79c47d0d2d4a3e0a881bd251d53c61fb83f31e2d539ea7394dea9df08bc34954ed815e416aa75d2970be2220c43b8386a9d302c481254e7816253960599024a9731834a5c54e39f1a0e6c71554e181c6030a97dd2fb0aa1537e82d94dd815e4732a6dc0af1f25536621b83d6a9af038c00f54d58736390aa69c4dd06fd534623b838c9b7f182c6df9112a98711cc214937708ad52e60c88168a6574cac3ca54af91060f62a4ec3f707e63e949548f2ca8d30a940d85447816240da9fbc15f25ff09bc81250c984b6054a6ddc0b3221110760e5803a86f35274443426b8a6a4bfa0bfc41d1b7643240bf86b904d604fc1bc90bf27ee17cc94b85f12536220c468887728d647d477993771eed0de61f992970be2220c4358379118d4ffe1df9340a7ef10746dd90c902fe09ac09f92970be2220c43b91f51eee4ddc77981cb07ee4c04a5c88c69b7710740bf826b0c2636fc6dd90be9b7f0fcc9ff4dbb8c2636fc6dd92971106131c35c84a7278e14d41d293f707b54f6627d9361071e11d41c794ab076252ea9e3c6b9094e129427394baa71b1ae425284a709ce14d41ec83db07e610bc6fa8df9071a0eb4a5d52d789f6521220ec1c702fe09ac39792d7252e509494d8de9037210740a5823d234538360138fa4883b4a5c94d88d111061ae420e85f328d20fb4a044e09858240da6f1c7650ebe0c8c9ad4dbd8ece) (ReplayFast.packedGroup 6 0x4ec5bb821d044231fcb228d4aacc317a409a82970526307461586d710c5594e2f48351026a24a448d87930dc61ca435d86d32ca5597e2ef83472cbb1bdc3d3565b826a04dc1818309185e59545f6564f852e593ab2cc6d50f15595e09a80f502762cf416d85e906a24fa439586f32c92314430b86bb0ee6245c47395fcacab177c1a386f90f4d594e3b98c50aca3002c06f564b81f2592ab27c009043a216ab26c5df068e1d3c9e587a6ac9704d409b8bc581fe2f12627c8b9114e138a5f5c72f0bbe0d1c3d28bea980f301c07a8c4eac9303d42c08c50ac8f04d409b8139175a03d45cf56458bd60d4c317869697d704d409b8beb17d9590e3e1885c97d717941a6872f0f1230cc5f58135186204dc0798be8a91f0a34a478120986704d409b87430e6a55725f5c135026e1ccc5f58c32aba757bc1aa53ed8b0a4fb2a41c1c5028d3716b1b95d29b0f0e64a414d859b8a361c0bb8d849b8b05d40c08dc4ac8314342d185d4ac7f008c055563d85521b5c396563b845a02b2b1cc40b07d150463219410ac6f0e3c23a839088b717bc22d56358d5e181ab19c2fb044607929bdc6b50c961d9a1bdd37b06f558c61f4847307d558be32586b10ef21d92b16c585085158ae0e583f7257958a6466880eac4f11dc34a562587560e3ab11c1e9143958862e087a2981717642ed839118160e2ab0fc64f1b79561e23986b929761ae4a559587094d587625e9340ac3712fc27584a2ac3316c41f45617827604d4b0ac44b00f9584e1cd81752709584638b86dcac1f1dac34e8f3ea57b231c32492bcaa5f54bc085560d81ba1fbc9d8560b85d21dcab04c305067d581e3f780dcab8f11e4ae35605854a0a740b548d587421c3c1b388d50c49580e0f08154aab3160c2d7955883db00740118483269107a60f4834b03d952861fa94a0ac030a740a955ff80460074290848306a957f611084710d0557ee1ac835b08ee1142afcc0df271e0232afbc05f06220482afac3ef07e222e2af9c29f044a058c0d855f1863604a427b85b5095157be293851f071d57b62eb85e308ad57ae0ef81d905a5075e0eb81dd05a557a619185b90e061e9a3d9c2f70f65235643588d4abcf00ac22583e6abcb56d4a688694abc756d434a8485004157863068638abbf184498e55dd84fa05b2aedc60d02d557660c7860d2972054ca2b95d782d60c7c14e8da4abab1e9c3b355d3879a0e3aae8cf992b9f470421b91b2ab9b0ca42e08128ab97161c3c455c983220aa40a955c7844e01d405455c58b661d6c3d155c384521a5aacdc5af2b3557061fa8364ab7f16ec6fc55bdaa2a1dcaaddc19f02a556e61d08364ab6f021c00855b589021a52ad9c2f72b1556c60c795aaab5f46bc1cd919eab5b162c1aa55ab82a20bcc0a9442b88e6115a213c42b0bc6109aad4c7070e16148c39655a78b7a1e92ad2c39b06c9568e15580ceab431584a55559f833605a2acec70326b5566e29093e2ab3308ac17682d2ab2f0644306863aab2b04ec09c818f00395436307950cab2705bc1c98024ab2311dc1148694ab1f0e64311837d10ee2352ac6c6130719562e2f986790cea11f434a43bd898e4e749a084a5094e0ef42d793e2ab13120434755878a3e56162db8354ab0715841f4558187e60f5aabfd28910e20dfc374815eaafb1bfc379557b8a461caaabcc4fd0d6e1292431c2ad10c555de181828910b155d62c08911260e20cc3ba810d058e074aab9c581006e19640868d510ee955c614a86c10e2155be10d8680aadb16e419187030f4555ae32181b6a6eb102c9ba556985f619c43c45567846a02b246bc17d0c4a235c0af47f98ff20372a1bc1cb083a50dc0db55658a621cb2ab1c5f90c6d53162b094c4a9f3107c1b754bb8b0a162c2534da59b4a53e29eccda527b14f1e6d293c6a7e33694a5d53e39b4a4fc29a8cda527c5114e6d284529163369445845ed9b4a4d421aacda50bd90b4e6d2835485a30b441a082d2aac310bc1f3555faa561b22aaecc0918a12fae07b8bea88b7116c0a55369a6d20d9aaadc44b07d54d4e2d6831526a5351618a8794984b24743ca4c2397e630f407a8d44977f2efc61280fd184555662508562aaaf17fc30182cd0ebd5556048801eaaa7043499b945f8f861ff247ac16f0c491bc646688f50c4a517c37855518a921ef2aa7c29b0a3a1c4c97ec68311ce24023a4d29725fa4a6c0dc86590e91553616381baaa970b74406554985864a726a7c6a30be130266a780f51811551e2a782c725c95516322854f0d3a1ef2aa1c1c707e64e123f4c7e907454b7696e8148aa830fd4946553f917a5092a9ec86b06cd3cfe79f8660aa77234432f4c358e6630d2a9cc4c9094954de00587c0aa6b10dc971553387da4b8aa98c4d3078554bea9687f698fb04bc172803718f954b6401811caa57230ca125529829a079aa93c4d3268154961379400aa470b0c0dd552182ee0572a8fc69b0be10de63248378a5d305dc0a392e902b9235e97088d686f30de41eb4d578732355aa8ec4fb0951546e25084d4aa331a7c258849eaa2f04f430353efa7de06e2a8ac911116d544e99a93cf266d54464328366aa1f0934122550d8a0a0e423b6c21511c2238c47588ed123a50d445f876d0f29530e324928ca9834ff44668624a5c74b8c1eb5377827e4ddaa20d297058e5102a58c8e71249)))) (q (q (ReplayFast.packedGroup 6 0x31f20adc64102b551fe320947ea7b3182c9ec53178f5a4c5a21cc303087107be09981eeaacb1184b20555d85ae55daa09c69b2825516634d945882ff19040bf53af8c824eba489c7ad122524261748908920f04c448354ad8d6652b22b5c2210ad554a614f9600a91304f4b11547785ce55ca9f4c6412b0123c63d588f0911f1b5444745e9855a17a21a8c51d06a1345e2388d1697d718245f54bb78c122eda9e1c5812c1506be3269638835b06bc1a781aca6870eecb0e4da1805658526c6c64f2b0535f60e5956a98a30c8cace43d78c920f5a46dc58111b51ed615687b4988f14a4b1e4c438056585a61fc613072130f62de95fa986f0ca4b104c33ab2a5762431c52d10c530c61579564985f148cabe4c2b890a559a613c31d2b89308e2c89568983b0e64abf8624980f0e841b34bed85f616343c44be986b204fc3098606978b15dc1ff456b88e2022c9e78d168ad315ac2eb856897831844141816c977f146430c8712911f0bdc154885b8f0e178439646658b0e1e1a2f5c223040517a629487b48bcb07840a845df842a1a0a21cc2d7051221720b1c225063e058c101435381be09d442287ea86a30a6c38941ef85b20864a1a40259b42009408280251b4203ec0f742bf81be12ec44c87ec83df36840128135026e04045e040e18a3a0a6c42d4025826e00945f48da1026a2f12012cda101c2194409a8c312c8e03d40f785e5004a0cb415f965b180e14741a994772c92236c48a87ef01be368461880f5026a04ec59e964703de1794012832d01c2194415f83532c9251dc46d89192ca230dc48b88e7060a309c1818c2f000e002460e95f30c2e18c499a835086a73684618964701ea07bc2f280252cb6301c28e8135026e0c146138303185e0aec09d8b3d05b6038432885df025617ac2f4835108e219945df8671187a00cc2bf835311d61f9c44788bf01160ffc21c805d079e115c61f4353827604d459e847106a60d1c342861b183a20d60b182048ccb11c401881d3106a20cc3f388e5011e1a1400380090c2e57cc60e45e9826a04ec59e81370cd619b461e805b006636322f2c13b026a368461880f5167a038409b87af0f560d44628866b0cda30f402d80331af907be09d81351b4230c407a8b3d01c2177c09b8347043208845df83510cca19b40f787a50f4e1ad43b241ef827604d46d08c3101ea2cf4110835101c204dc10c8bbf0cde30f4336964928ee0b6c32881ef11b624643ff810e804b04d46d08c3101ea0b6cb23812b026e0d342f280250b8a172c28885170a3a146c6238c43180e30dcb2f966117da50d4b29872f18661b4c3c34025826a368461880f52c8e0384328813718460a3414d8293185e301c615965517da17a4a3b96491866236c48c890f123a4d0c2d28c470dfe0094b2b8350a68704ec09a8da1186203d459e812b117e11c43c983510dc600922f4c0e10bd20d342f293e90daa4dec3c34c23827604d46d08c3101ea2cf416d96470256217442c833f11ce5944611964f1b4230c407a8135183a30dc07086510bd60d4c34083510c621a52611c13b026a368461880f5167a0b6c0708651026e11ac2388c2306a219ac3379477177e00c4aba4d898b021dda618cda1026a03cc6184d4d844211c49e14c4d8ae61dc2602c47126864cd25e9c8b711120ffa1a8c135026e301407a8c4c804b36842f483510e56591c09d81390c5e18b40128bd31b1200240078b7e97a704d409b8bd301ea3072603cda1180e3532a3bcda1026a04dcaae4c07826a04dc60346f18e1e1bc26a5c6110c0d3526a4482ca8e9b1d34a3b4d458d6e13f42544d418d6e13e42544d2b8dce500268bc2210d0133c64738680999b1934014841307d131fe26286b3094d314ea2f808e986b15cc39d85529813068c0a84beb8e2e18d25dbc7170c6d2dde31f960e83df07bc39d873518a507be61a8c3083131ffc08540e19b42062408280e08313038409a8137031203ec5e0418982020386b2585eb06a603840c4411b8b5a351208cd44b0e29038609c964b176e03846a6851d053607bc09b8be902762ddc09a8c3102560d342f28353044211c408d8c090f121e2c08c8beb05c20b940848d17199a1f04004952918fd046654a8a9702722edc09d8b77026a30c409b831502320c441868bed291633c4695964d000e0024af98c7e97d70884b06411b8442147414d82e917d6046cb064beb8b0211c448940e183de592c09c8bb7026e2fa409d8b77026a30c45f585e906a204ac1a685e52cb2038414b828d052631fc6958d172c8a59546a58bed08e216b46a4878b0e52218c60486e31a82160428d93529a9304e45db813717d204d4618812b0d761b5c36a8d49181215ec28b95bc83df592c2f583530f5e06263498d4a81c3592cb3496592cc604e45db813717d204ec5bb813518622fac2f4835102560d342f28353067e21649d887e7275a594448888231a82599c63f800901c23524b32878b0e5a302430b862d0b02236c0c48d4b028211c432a808f199a00bc0f75667ac9659a4b2c966317d6599ab34c135186204dc18a830d17da59546955659826e592c5f4813518620d342f282e105d2345cb2c8c08accf04e45db813717d204ec5bb8135186217a4095833f10b24eb448896511a82218cb328d490a2e0372b28d3ad0a365942b32c6bb0da630242c08772acc7) (q (ReplayFast.packedGroup 6 0x16c41aa57758bf20a94154863aaee7295452e837714c55dc617b8266ab5b4d041b7851f2b5952f60e88a18902717e4a5e46c990261b22bb7c13f21f144960fc9124aedb2924508865514995dae09f8004aed3071c787575b83f24522b89c26502a55bf63049712a91f0c34a4753b98b564ee2991c5a5264555ce3579572980b04cc6024d4d8f5e3532a1bc643286d4d4e3d49352abbf04fcaef56cbad9649026a5c13f1a955ba61ad96e8adbb5bf4b6e4d8d8c9e3632484c7ab12114efe32393bea48f190c92356cb8c825b2a931c6ad24c55536323954cac2f118c2ef55c58c16585a1dac60b0769532e30795c48edb1eac3b6532d8c82532a0bdc35b00565d6a0bcc17b02f24cb2bb3c2a704cd5d96321966eaec70d64954576184560bec0f5575f85da0b32baec7790eb956de1d081812b6d5d6e62185f900095d6624094eea69b0d6c306813f0c9e4d32babc60d033605aabaac2652125310e015844b18855d4e09f93a986b64ea2ba8c44b072158463579610a64b1de4992574f8732476aba6c39922895d2e3bc86749b9321c4944837d1b92057298ec60926390b2e42682caabb70644aed574988fa5d123a3c7a90f561d1aba3c63b2e8b08cc34955d78c1a575aba1c6af0e2e1b6a6a5c6af1a955d062a59176a4435d04910864922d55d06323864522bd5cfe2a69220ae7b1de4339573b8c8a41e2b9cc64523d55cde2dc87a0ab1717d43bc962f0ebe562c1a2935aae6b120c1e657338c9245226e4c16f1b915cc614f8284ae5f0ca43d3572d8046007cb95c23103555ca63ae87652e4f0c7416656f58ef25bd4b1757258ef21b82b91c16f02bd49d6920864524e9491e3238649248d5c861f48025081e0d52483c51d120d5c7e0b785e4ae3b228c272557384ca55ca890c54b22415c6e83f86a52dcd5c661169680902320440a357178b721e92ab9c4d12ae5514e320945298870e346218390ae2b0934ac056bbad761c12b89c71717d618ec119943c8cbb236432e57118d4a47a272fc2c31cbd565632783eaa93b5654a4e570f8d5e55cab86c7972e170484b84c7c7125155ce38b86de9887310c22595732bcd5076132941d25e55c1e26886e0a83b054c0de816f28395c1638b8704ae07153c1ec57018e2e055436f8bed97da1b72b7fd1810d56450aad8c3ad0d255276ad8949d031e515c0b5815304460c7cb0282d2adfb1a9c355927eabaf52e40c881532bae0542b7dd14d0d46453ab7ccf9f0d3a3e6ab7bd6051b495bd63ae96f3863a1e9ab78c6e10db65bbe154957aaddb0e4c1c556eb85820b1484f56e98c9e1ae430356e7a0be1a8c83056e5a3a21a6c8e756e3a21a1a8c88556e1a0525b7e351902aadbb47a435191eaa56f190495b56db8d4a4712b6cc3272b4d5b5e3d2870a83df0a2c0f753818e264e041d1442188321082b6ac1c7036d5b0e32096c2ada713e41c856d190022282b5ec6432d795b3e227844706a95b361a281e6ad9719248c34d519aa2236ab64c6a923715b1ea9d836882b71a940ad56c58ee635449db56c38c8645c2b60c31f04055afe162916aad7b071cb4e56bb8e120c8cad356b98ac61d9aa10c43728424d5ab5bc5a3189d1fce3f98350ad6b226c25c56b383965a9ab58d49f00795abe0bb9482ad5b0a0c9fa56a5ad4a5092b55c01d268e008ab0ac8c32c291fd63fa891a91db061c41288ecad530ff495041459bd205123edc7db06f95a9e32181b8ad4b4ac495052638d421aac93156a3810a00829f5c1c727d555861f6956106f95a868ae903d058246a2907d20f0c864562b4fc16d053e05a20cfc19f04b6053ab4ec2c103715a6e8ef864322915a661cc8e58ad2f42a40be9082ad2b1ab435291a6ad270e6c1be5691874206049c248119022197a7ddcf930d563eeab47c6a90d5a3e7aa9dd53b10d15a361cd941ead17089c169442188420d52b44c5b11c195a1e1c9842f2b195a162b58622ad0708bc11a8056a8a3014ca288058ad030bcc0f3567f84ce0bd405f4c0790ca301a09dc1370276014ab3ec7cf102959ee1758266acf305bc0a456779f3259d60598fb6ace7099c15380beace3044c05f566f82961984408c8d1102159b6210966b82260162b34c2c12821599e18b82d2aaeb101caba5665889213cc6055663875e007a0d9c0e301ca032c0b5816d044a06cab30c54f0f7956161f596312b09597e0578f64acb70c640b65659832e05aab2bc4c32cab044c06256539f3259461268fcaac9f0a0c0b5564d844e02aab25d2a70f7621a2b24c3270f49591e3c5930f0ebd1e162c38784ac8b078c0ed82d2ac8311e422c563d9f2219247c056398a4a008ab11cf652c4302bc7cc542389ae508c254561d9f9e191c7c35617876213bc1c756158e1a1b2ab07c5830b160fa2b06c64907b54ace1b392b307b5582e2759601897e1292afdc4eb094957ce1cc94f6ab0f0e6c9be4d8d8ac23634ac383eaabb314a425243b5876a0e3aae2c505071d56f6a068366891f17c4435848f06cd567632286491f15204e4698812aafb0934abe558387325442a57d4af10d156061619410aaff0b0c0dc557d82ee0e649b45411838e4b4ca085577895655e2abac41106a955ceacd83eaaad308a410155678c92372a378c69b0de1523e098948ea6471ea49914c058f5e3012070c13101c135360998d4ca6a704b49a94c7d8afe) (ReplayFast.packedGroup 6 0x1d8e0de876297270fd44634b9183f2284201cc0f300712e3e0ba8148904320840b04025804a379a59acc69193601946104b258ef21b7222dc1c508b50d3602f806318750d1e59292ec826b4a449df4025804a04d459a4025869a0d1c1668024967f131cabc4b3d88160dba59dc51d16730a6c3e28710966f05d40ae4b358166382a599c6b5164506de32481b691af1c3c46b4b27a8ce2c9694582709647192ca8b4139835218e209bc1f925d104d609a81370272034425080be9643003c5924b1f83f2057258ec0e7099a02fa58dd09501623f5a265c4cb099e0d5258cc2ad036308ac0d84b178a52513a4b0c96102da0c9416949cb87324df24c3c3f5256925de015808292e71cacabd95d892c305ac112816c92af149429584a4925b4e741e148ad8a424a0a3f4c231015905360a686e08ba70b1c1618fd88b93147c2c683548aa700a42b343e58642035212bc2890472095a1d1c519001a187c3f4808c865f0cbc81f973f243d0cbe19792270a9e4102197c54b0a92413213bc3d10ae222dc456855282570ddc1d1406f86ee110a021c5d306760cbc2e4868329621e5201fc0e3007e01bc0978131025a2e3c190895502662c5c4ab800500862e441168041130d010e098812f007e365c0378133162e04ac241804301520d2c1138b93036a4c3c5ca4043825e04c4099803f162e25544ab812d171e01bc0028321008600a40948b990b6a16fc5cf89cb173504ae098812f007e25544ab812d171e365c03780cd173a00140998b17172e008c1188163172606d45ca8de10bb616d42df80a9173e2e6c1c5804300520ddc5cc83d11bf901be0978131007e25540998b17025a2e3c4ab806b000900fe0378321007e0f9417a812b053a0b4c13b80970252175c08b427784ee01bc17a81310266365cbd5832102560a7416989732b1e25821f2c27700de365c098813307ca2c6c09f897705de2c6458e892d163d2c7658c897705de2c7258cc97705de0d2c1f28277007e01bc1908d97026204cc590816316312c8613b803f2d552c6e13b803f25d62c6c1f2827700de365c098813305de2c74496892b163f258403b8004963b0f9413b806f1b2e04c4038806b12c92c6e1f28277007e01bc1908d97026204cc4bb834b05de5b0458cc961130f02a44bfc5db025125de13b803f25d525ce112801c92cb25b44b28b230009258658e8b1b036a2c7a1f2c277007e01bc190812b05f20f94ac748258be619ca1f2c34f2a52079213bc0c700dd061e0c38091904a241201fc06f018e04c4099803f0122009c496892b000900fe03783211b2e04c40958b19009600fc04e804d2f5609dc16982fd025216d42df896d07ca2584002976b12be5b045904961826217f44b9897f12c2261c4bb86790cb20f4470142779b2e01bc58c809d2f5600fc0258321026225b4593800512ca09dc1014b27a50e2c8e4af8b21836a258a4b2c961036a25924b6c96b12da001258cc06f064204c4099892d125604a400285b50b7e011c0148b2716462c844e5c3d11c09256e1c9802291570be40f24761863e5a2a2e8c22d03c90cce35986e080df038c037812d0262256c4ac800480df17446cb8131025604cc096802700de038c58c809700da2e940da8ba705de599cbd64259922a210412c406f8ba2009c6cb8131026604b40378b1916660be44158333167101be2e8802b004e04c4095812d012e01bc45582f91056079492981172a5216542f682d306461d844e58bab17522eb45d78ba70e76381a4e5c015016a054a455c12d0262038c5d145d181c65eba2e6c9c91396001219bcdc703f2364a199c133025a494c08b80b5016e2cf42ca8b3516762cfc199930f166d0cce36285d10b9a0cdc19985c902661cec3b9890f122a22ac420889b04ae12ec16083611b16528461a57af826204cc0968b192f6a0be402597af0bc6045abdac133025a04c458c8d9717465eac5d381b5174a0c7cbd9c22704115ec617782ccaf5f012c9a44e0787a2381abd6d1f501854dce9b98714af371214bcd558f85f20b4c115958e9bff08ac6ff57ab85de4c3aac7c22d00393736309949c9b2f37340578d96908705dc1cc938d2b1e5eac1be941f08d221bc43c8de9117a4b840a4862502be057416f828f0d8608ec12b88432cd7239c470413b805204ec1aa95752cd55eae9c686572b1d047e188811eaccf0a74b3357a98ef2192cb17875f0b66160c2b147cf8f9e21ac009836701b2574e25580c283db038c0f652eb817a030c2c78116a3f7182c30350d98b0616cc1aa503182ea4baa7f0cfe12062152c2a69200a06348242a791fa9fc340f48188549205d3f7e86c8fed1fc215247ef50d9a1b2153c2a690cca243574c22c511d89ee12a27fcd1371ffa153c88f4ff79fee44a47fc854f22393fde890854d0a923fda890d12120015e56b079794af4f16141ee8566af4b3f943b58fe8af470a9c067579d85ae5e72bd0c4850d295e7e2ca81169097212c494579d8522436abcdc23501515e6618f822905a55e5e33b867305f616343c357958a3e5612bc9c5830a3e16bc1aa579188f20e32bbcd77926815e3e32a8ac6af1b148c38c9780af17513c36f578987ea0f62bc3c4810ce55e160898596af0718ec31a8233267d5e06391853101aa0344bbfc32105095df6b18935f07d55dee2dc8766aef34e74acd84a6aeef))) (q (ReplayFast.packedGroup 6 0x3430e8e1c9eff178c7bf88ac9f4729344a7800115ba01fc0318ec69eff2c242f085d70c2e2edca89850700c60e0c56e4c4d9bca164c44585350d760bcc2f085d7027a3dfc32884210ba207941a2820d18993dfe2c98de5136626e43d587b7135204f417986030db60aa405f888b0a6a1aec2b6813f03d25a04a1d804f08220d14111822b125e56044c9898f026611c488889ad273626747bf8bb7050a3e8c4cc4f7f932624bc2f185e10c0604fc2ff872b115a1bfc37b89a5258a26643ae806302b23dfa9cdc98f125e26cc09f85f90726003430e80210c7239a406581591331379609e822f0cde5a02445cde51116164c2c289b091170bcc30187b70db61aec678856d000217fc9ce8f2d022648e402a80bf1352268432886732736222c4ce4de585e6180c3db86db0d7633c42b680010bfe041c05f8de516062bac2c2931b15963cb491c80550ca219cc9cd8ab71117144c1b084010976226c445539b8bc6178400b862d07993cb62ff813d1e5a07a26f2c10719e2175c09e8909276e19443fe81e92d021f0c91c8345045a088c11785851292291c57f933700ba017c09489de99e30bcc2b685ff027a00bc0f485d103ca19441a2820d069e08bc13386bb0f0219cc2c98585189a379457f8b0312920ba42388cf10eed3796179802f263e04f42e881e90ca207941a2820d044608bc1a782670d761e042ff86730b2616142078c4d0f6e02fc30194bb01f623c45068aeb149a37945428fa382b23e8a888c59b0916142cb5a88b89f47180ca5d813f0bfe0b349f68ff69bcb29344a780010196031c57b807b13ca122c02f8f5e989b26c44dc892f136656042388c4d19e333c448b47b78bfe04f42c5858d1e761edc0178de503d20bcc796c673045e07923dbcf2d09a21eda796c58f0b1604f43288f2d0ff348e40f447b7827a02e42c18fa30b1e16342c585ff0002583c888867905e64c643db8343050e0aa4b65939b0ff225f44c293b70ffe246446d872f0e760b3c4b6539b96022c3c9db87ff1232236c397873b059e2a6a3fcc56d0c0617fc28e87f9141a4e6c1668764a7372c0c09f813d059e2a747ef8ff705b605d49cd47f98ff24edab7bc72f027e04f439d8fdf1fee05d44f956cb8ada26c44dc8955136e5604b6589150eea0b74166899aad971474b0355818e5e1cec167899aa223163c2c591112473000409e80552e320162888c5832cc63e8e30193049e77178c2eb84ca9bcb37942c789910b16287401989351e5a160c51485ff0b1a19e40008059027e3cec1fa83d12222455c51095c7142207e47d18073138203dc81a4f3b8bfe0004b07858d0b1619e479691bf098602cc91c4f358c0617fc7848f1b2b02504479d82b30ec93cb62c78de50b1a28c42c1858b143a000402c85ff2c1e091c2f185d709a2132c26196cb1e6a0fcc7964f359e6a02cc78d56cb8c0617fc09e83fd07ee42dc8ff915328221dac159876524013796000858f0b1601642c1858d0bfe583c2f185d70ada04f426584c32d96379458dc1cb03a22c6a6f2c13d2dee379477756f7838e3c2c0598f02ad9717fc33c800100b25b2c4d096cfacc645be09e90bd038a43468b783f522ad42f685e83f521a15b2e09e85ff0cf2000402c82e52d96598c01b8ac52d9e4374868854b0a925b9e6a8810aad9f07148bc80b3228d5b2e56580372cc55a2e7ef873b2d1307148c55667937219644d056639e7a02cc78f5645863653f26c2ce691d6609bc7424d838c2e04fc09e803f1b0a36ac0be8d82ac830a6430d8712ac130854b04563b8a520302affc221011957ae2638024987f184c61f96372baf16c41aa404181c607b4020801cab5b038c05e804505f24baaa48c5b10b0612f46fe835508a65242acdc3910bea1292959c39b086e4acaaccc1c50295563e305936109f630d4a58558581c603420cbd243049a43420c9c193032e0b4a758ceb11cb20934742557588e60edc1b754b1894a5a2425454a18d661314012544f86ba1ae49895431ae361aa4b73487d86920a9497548758b7e01cc23c812906820d0c1a28321015602a49cb887d10e949d62a492c2a48f491ca1892750c8245da9f8c0b320054f8e83082c3203d21d623c80ab015259041ac93a701c621d408980bd017e134413353d9a44e0fa402680bea78f02c484a487581c613bc99d83550bf20ebcbc8966287ab1a7c9ab886f10ea21c4958889527fa0da41ea95189887193c6214025804a129296fd2df02b92a965518aa50c0d4d7e17582d2a6a305f446a4025804a5de2974c0252ded1d860128760a5230094ad644cb804a132a2e4c0250b914a0e0129798a44f0094bca521f804a5df2890c0252b09436601290d8a0830094bc9503f804a599a705c0252241258601289609c0f0094ac74421804a1082701c0252bad37f601296ce9b1b00946c64de7804a55d26e3c0252c89075e01281d69b4b0094af54d97804a57fa6c9c0252b350ef601283bc9b170094acc4c3b804a369261ac02527b12ebe01293c6975b00949f84bab804a4f8a5d4c02526a1114e0128452974f00949af48b1804a22c21aac02506a90b4e01282d2974b0e945d1c40306dd2e7e3d4830f27612e76027963a97370c7c0404385804a0eac27d838b071e17d41c293412a3a52ec23984bd2eed0e161c2836e973318fc2f84b97ad865b2a5cac1bd2649) (q (ReplayFast.packedGroup 6 0xc4755c0371282368607180ac9aa33d2478f82c31e19080e0f7813d0f6e02fc153826705d60d2c1a087fd070600042ff8991136226a44cd85852636016433c89a12cce23bc101828e91df4c6c2ab855922de3d1c79584b11e790a3e09e8f7f1fc9080e4d080bf051e383c4ce820322de3d241628f1e851f484c16291a0840726842ff828f01c6262c2f185e1027e02b41e2892f1b4200d41018ec50e27017c4c9428f8bc617842eb812901c6579c1e241ef827a1edc05f82a704ce0bac16a834b0ffa0e0c2f185e10bae15b4301813f000217fc29a84a70b2e1d9414786512cda5c8420d8fdf1fc21c4c4c889b91352266c6a887ab0e76040c3ba898b1236038c06381a9015a26644c7892f060607ba389c6030f6e14d425385ff027a0a9c13382eb0ffa1d9409f85e30bc200042eb97211fee3f7c1c1966d0ca20d2c1a085f90e261fec50b8d5101ee23bc2e687290192031cb6b4d5199e212c480581c51dad1fee07e939b0962532a389caeb152222cc39d8d50851f04f43db80bf054e099c17585350bfe180c3fe876506960e0c14787130ff6288c5758a9101fa1cec9d847fb8bc20a9c39485ff027a099c17586030ffa14d43b287b7094e0e0c3fd8a31153a03f4a6593b109161d0c57b86f716251fee2f082a70e5217fc09e826705d6180c3fe85350eca1edc25383830ff6285c07d813d27621cccbd28aa111161bdc3b58a93091641623fdc6030a6a129c07e849329951c4e29a85ff0c061d9425380bf027e04f44c889b91352266c39d93b10206262c07180c9035226b44c7848b225243940ba8eaa851f04f43db80bf054e099c3fe8f51051e26dc4dc86bf13510a3e3db87fd05d63e8c2ff86030a6a1d9425382d506960d041c185e30bae04bc07e88b30ff61ffc47e936914622c3c57587ad0a2a4ec43a18b130f461b8ca65848b15ee55b4542828f06060cfc389821b0c2e1a5c58454cba7c6402a9d8c13d20e63fb40e39016a6d304f439d90731fda405c0e38a230d7e28ba7d1ca9d15361afc5484f51827a1edc05f82a704ce0bac29a85ff0c061ff43b2859706960d041c185e10bae3e8c6f393692736285c54e93b115421ccc7a853b18bae1e929cdc0fd20fa404c1619026a6d317fc30185350eca04f44c889b913361cec7a8d27721ea07447a84fa38a6a17fc3018765094e02fc09f813d1fbe3fdc67888ef132226e44cd873b24ee071c8ca48ef827e000409e80f701fa173407180c9018e06a44774cf1a0a641742a4907c91df2a7454d8a91152629c44f9848b051e05dc477488ba0de071c80947fd8f6e04f417b85952ce6161c2ff80010b220fa430187b7094e165417b8383048e15b435d86d50f021dec12e80bf11161ff41a29247000201649ce813f027a0b447ef8ff71fc233c47bf8fa31336383c081899d131631341908325131e26640ac89929f470b9407e8a8d15362a4401b851506c23e8c9da4cf1943a26445118a2f142e0d849b447fd8ada1edc1c182f70b0e16442ca86bb0daa1dec3c0825d027a02fc445800100b217fc1f4939d0c06129c09f82d3059e3f7c7fb8fe119e2383c3fe8a1d06c2288a707c9a906c22682678c6030f6e161c2538591273a1dec2b6838305ee165435d86d50f02097409e80bf111617fc00083e9059e3f8409f8ff71fbe0b4c106924700b2091c2fc939b132226dc4d4899b1efe1eb428a82d9020633c44c580c7019226644d68709051e0c0c24586e91c1e4ec29cdc7fd144628bc50b93698a2a22cc7d1ccf10ff51ff63fe80fd1eff3dfc0e881c5201d3dfe76d81c71d9d33c644d88fd19e24da40a484b91bd2379624894248ffb0b945468a9b152200dc28a93b50ff61ff447e8cf113e608c41198225127a2a6451c846b0cae59aa678c29902ee1c52445ca2916022b9456289b105ca145401b812f276a1fec3fe87ff11fa226c47384bb06c22ac467882cf11162a52678c7ad06020d146268a05042e0a6419f4c4d80364cfa445c13f027a0b4c106888b05322814118801b046608944a481ad15fe291c23586170cae22d2445c7ad027e0cfc38883030dc60a1453f47f9806200cc50e4383827a222c1c185910b2a1e043fc488b85e61edc09e9319069e0a9cb3881e487070bcc3db888b0a6a0e0cbc28f2c87070bcc2f085d7027a0e0cb40842103c90e0e6268de50f6e0bcc30186db05520fb444586bb19e206f412385e30bc2175c2fc8345041a08b4111822b1f4610842088f7f2cde0e0c31c872b29965b0c228939aad874edc3fe87ff0f8624649e1872f0e760b3c4f98a99151211c4006808eacdf253c9db87ff12324f0c397873b059e24f21c1c7b719e20bcc301888b1bca3134116822304563e8c2eb85e108423dfc208820d068a04bc1f68535094e1aec0de8383276e1ff43ff87c312324f0c397873b059e2a6423896f7011d0e0e3db943b0c0614d425386bb048e178c2f085d70ada2bac58487af08e2444457b939b115a0e0c5db8506a737293409e8add258a5b0c031966f1eed3dfea1d812f0c0614d425386bb0ada24245758b09129e29343d7847122222bdc9cd8f7f15ba4b140318fc2a73728344a78b090bf22adc0108639001a18747564fa38456088c116812f0c0614d425386bb0ada04f42fc81e90ca2106c4848aeb1612253c5268a0d0f5e11c48888af71f463dfc55b80210c72) (ReplayFast.packedGroup 6 0x52ec0f787fd07061edc5188a2309261ff40fd85850c0604642ff8597a7da1d7417597268927124c1688a16892728a44c880fd0e76124c83041fb83de1ff41c187b70bc617fc9ce85970cf2222c0fd8a1d1462264450b8f05006624d479a8653145a408e11a86929e6b3cd47d1cfa3228e462c162900e9f473e8c8f282c720453e8e16182c120e53cd62ac8f351ea24344160903507ea413a7a8d1a107ea46fa79ac3fd07ee454c8cd82c1205d3c161c187fd03f628c40f7899105d2222c50b800100b2046435d856d106e1cbcb624837906e3bde77b8f2705823b8a77bc2c705863b4241bd3691e2907ee44585ff07061ff433c800103de01643db8597273a07ec4dc8acb153a00dc41b8ee50ab23aac77b82c726d13b9609e8ed7038e3c141f98f089daf3ba41f98eec9d5704f47bf8eca906f3b4c14741fb911617fc1c187fd0cf200040f7805902321aec09e8eab13422a340fd88371aa223bc76b82c3038a42aa76bd147058a23c241bc1fb11163aac54681ef0ffa00041c180590bfe19e409e883703a2072c846909f1bcb0b147eb4837951a04f477b939b151a3bdc09e8ee51e060b147bf41fb91163aac54681ef134215b43db87fd02321aec000838300b217fc33c85971bca0b9c39785572786243c48c88370ffe07ec9da8b1b827a2c6a0fdc28f01ea2744ae6805d1da61fe44a08071147e06d4107830503f53b4e78f82c11e193aae2ff83830ffa19e400081ef00b21edc2cb939d0cb23aac2ab85592d9d3aae2b681190d760b9c32c877712321ffc3fe81ef00020e0c02c85ff0cf2222c7558ed3051e0b1416391469bcb0b9c30185ff0ebe379432c877712321ffc7558ed7137a2a8401b8d509daf0b9c39a8ed3933600dc9da4eab91de3d2401b899a9bcb04f45468acf0e6a23bc77b81d10396427a477c13d1aa25a24876488b85a20bac1c187fd0f6e07bc2cb81190d761cbc3ad82cd0636222c5188991146627049e1890f123a046a445c2eb0ffa1edc0f78597059a0c641a28301261e15642ab872f023202fc2ff83830cf2000402c939d0bc6222c477916f13422b2c53b8a3f025e0b9446d87f90f56083c48d8941286a02b4145801513f123be09e81d103964254baa908d211e3f5c356945291170bac3fe87b703de165c16683450aae1cbc08c85ff070619e400080590d76178c2b696632cce0b949da87ff1232222c9e18aca9117195c32c888a83df180c3fe87b702321aec1c182470ada17fc17a85930b12044c05a81ef04070b34168831d0eb907be2ff800107d219e49ce86030eca07bc54a8a17151a59bc147916f1e6e153c7a441ef8c06129c2ff8679273a07bc5188ed71d5507be2ff867900020fa49238603094e4e7409e81ef1d5623bc8b7968b158907be16e85ff00020fa430184a7027a28a44af8a231fbe1cec28b8773029624546f4889b1bca12e208cc7fd07061edc123856d0c0604fc00085ff027a07bc17a85930b12044c05a82670cf2129c1f48343050e0aa415282cd0eca080c5188a2912be288c50b8a2f13d63fdc7ef873b0a2e0b7435f81770231080e2ff86030eca00041f484a7273a04fc09e8ed31d563b5c10188ef122a45bc3f78abf158a25c44fc8ff71fbe145c0ba80de9daf17fc00083e9027a2b2c581916f03a23f7a755c5ff00020fa409e8d511dee3aac5658b031fbe3f841f98f349d5719647554ed3a73a2a34b378fa322de3d1a101c5ff00020fa416c820311de45bc3ba8eab8e762b12477c5ff00020fa409e81d10cb23f7c562420385b235448ab876b1ded07be09e87fd07061edc2f18603000217fc05f82a704ce0d2c17581ef0eca161402c8679040628c45758acb11de195c445c6931611080e00083830bfe04f43db80bf054e099c17586030ffa07bc3b2858500b2080c1a585e3111624643ff93b70ff23aac2f18da11269222e2ff83830ffa04f43db80bf054e099c175860303de1d942c286790e5e080c1a585e311b6222c8728a1c9117178c32c86550d262b1a0f7c20303de04f43db80bf054e099c17582d506961ff41c1856d11164c6ca1d939d08362c0c5148a95213a252401893df1aa21ffc77b89192425222e101812f03de04f43db80bf054e099c17582d506960d043fe83830bc2175c2b6860300023d44a5d8585160628a45728a950f563b4c017842100a64ed44008ed713be03d4a6593b12f4a222c258876b20693b5e2f185e10bae15b42fc812900e6038c064839115ae2bc41e2956515613b4e2b6813f027a42744a4803104324f7c3ff891922ae3b4c07a89df01c6031c0d48a7f140a0c0c14588e89da73b4c2588ed6a13b178c6d04f51840604f43db80bf054e099c17587fd0706000402c8f51225259bcb36803703a2072c565909d0ed6427ab36d66d1ded59be54e8659151959b609e93692737071c1618ee6a6d33c0c1628ecea4271dac8ab4ef7827a3bdc0e38f14a2af1dcc78882c31e4544a67a885ff07061ff433c813d0f6e02fc15382670696178c50e8a3121cb194c3498a2c9ea317fc1c187fd0cf2000402c8203027a1edc05f82a704ce0bac1a585e31ea228745118a171aa200cc49a80ad002e28641b0921322ae0b0c8d04f518bfe0e0c3fe8679000201643db8203027a02fc153826705d60d2c2f08f51151a2a4401b8f471e563e8c25887292af23cf27a8c5e31aa2))))) (q (q (q (ReplayFast.packedGroup 6 0x6ac0d68343050e0ab415580072b0226dc4aa87750a3a51ac48a48e9937208cc08c89970bc215b4301813f027a1b844d487b5268a26dc48a82950a2a1fbc4458617035606b4155800701be25522cbc2330232265c2b6813f027a0d240d586170c5e18c44db899d0a32222c2cb89b891170a5446086c126e51ede08c8997027617842eb86030bfe04f40b989b90f6e19cc33a858b29761614207842104561b844d489b103ca1b141768765133633c439d82c123dd1ede08c899702e626e417189b3027615b409f80010bfe04f4062960f0b16160c4d087b7136211a41a0834b06924cfc0d588610c2e222c47289110eea1ddc39d824d13363d4417682ba911704fc45a820513251ede08c899702e626e417189b3027615b405e80c509a20aac2c189b10f6e0b444cd873b23ca093493b47b7934211a44dc86030bfe1cbc3b2875d0eea0c7448b82d3044a59ac4c9413b823204ec2cbc58d01890ae617d813d0cda07ee11781e682e716343db413b823207ec3db8583057204ec536899713de0ba4097817102e6165c168811914da1eac2b68603027e17fc397875d0eea0c7448d943503ee081451a4597868a22ca09dc2b90f6e160c2c585ff03f604ec0b8817302ee050c14786791462264450e812f11160c742cb88b386960b32445c6030bfe1d74168459785c6178c18e813f0d2608145168a1108d24f5a147c6030bfe080a09dc6030bfe0a3c09d82bb04070bb410142bb800217fc33c80591e3d04ee01781c5027627aa15cc7b70b0607ec08c86030bfe1d9415c89ef141a263c4f98a0501fa1cec815828f849a0a3a15cc0010b0617fc30187650b1604640b88173057219e402c82bb0286165c50b42bb94a6284c0e28d50857305cc0b88583023215b44598a6d132e294c174888b05720aea459c58b0b0605c40b980010bfe180c3b2960f0b2e2a744cd8a95151a0b8c459824d11d2407481584c30a92407a474c0fb133522ce09787ab0bc615b40008777121223c448d802f006603dca1a893d0b9a07dc9a480711471165e2c185ff0c061d942b682d70576093416082c309a241f215dc5ff0c061d9415d85970f56222c4d8873b0eea37ac135488b8f5604bc42c8911260e236c163810a8b2f26e4581812f01fa22cc6cd9310857b117c1e8844085770aec15e902a8a870c04474441188364e721c1c13f04460812147c13d141a263c1478909058200bc0e289f313d60bb4166834503c907ee08c813f03f60e0c06280af09a244221c1c119027e0e0c88280c5098602cc8914383823217fc2cb86790706031409f84c3016244021c1c1bd02320b04126838314a600bc09d41fb8232180c09f85ff03f610442a185971e5a0bb43db85830eca40047f882c30ffb093452947b7823203122cbc1190925150e08c813f0bfe150c0e28a131462093436291051446162c33c4543823204fc2ff8efb0cf2124e2c580c4882304fc7fd802f0bc2175c09f8001084201640de8ff1070704642b6824d14da265c17493b50ffe246446d82c30c8e06e44138de928f107ee08c813f018a13442618dbb224d04ee1768f2c8233180c2ff87fd023207ec2c2859702750a3e50688f1131d07be0fc976c8277124c0fd858503de175c168813b08220e0c3db854311161cec4d8828f01ea3c544ef428f83f61614208854311161cec0f789b10276124c08c86bb051e1944478428f805e04f4147488b8a8607bc0fd858509260b4409d841107061edc01786032976175c09e8a951336222c477840f051f0a3c7bf81cb1fad23be09e8fdf038a4022445ca95000203dc78a85cc8a8707bc0fd858509260b4409d841107061edc0008603297617fc09e854311162a544cd803101ee24f42e695cd1b4201cc0e283eb1fbd222e249813b0a86222c057914e8f6f26f45828aa101fa1cec2a14383882207ec2c282d107061cd43998a948707124c20882e70f5604ec00081ef03f61614168860329761ff43db81190db60aa435d83830ada04f43b9891b0a8623bc54a899b006203dc49e85cd1b42072c0e28fdf081e43b26d0c0010bfe46042a5887507d645da477c02f0c061b6c09f85ff027a0c24445976f1bae427c0e681d1020a50d447789b102e619d40188a05129218bcb95488b827a071416090b28a8704f42a14411827607bc0fd858505a2124c3fe813d13722a7458180fd08222c4c3a18543a02e07147f644118ffa1edc57581fb0b0a2c0c0f782d10c0652ec54e89b901fa532c2458af7092604ec018894f005e046436d85e30bae1bdcab687a3186e0d146d080ce827707bc0fd858505a2124c30194bb0ffa1edc08c86db0bae15b409d89b915d62a7458182e501fa0434a658eab0fee150c245874310062bdc58986f70f4630dc180811d13c904ee09d81ef03f6161416884930c0652ec2f085d7027a266c4d8873b1d56222c21084111fbe3c1479ad74123013c1616081c723c93aae0fd84930bc2175c9d884211dc504ee7828f3503de07ec2c282d10926180ca5d81190d760e0c2f185e10bae04f448486510caa40bc54a89c901ee3aac09d8fdf038e40268048549201540be000873b15fe277c07a8eab2046014a79acf0503f616142eb8f350e761cd478a8b049e6b07ec2c282d10bae2a543998aa11e2b0ca43d24f0589260b9c08c86bb0ada5b12445cef71e29124e0fd85850c06) (q (ReplayFast.packedGroup 6 0x4e743708dbb07fa36848ff4dbb823200042ff8f391b430fa42c480c49aa31944a4480010bfe583c6a883fd09a23ce26a8c13d0ca207a42c789910bfe0004b0785e31aa21fe449a823518561a5c43084d123fd354679c84d31e5123ee09e810d0ca207a40e3948902261564518824b049a04642b685e907e623ec2c1858f145226441e893b514421ffc48c93c30e5e0b0c3998a1714660c74ad348fb8c064e743708f2e8ab3046447741138232156408988ef8b1a1fee2ca80c48ab333c42ac810d0ca2046400085ff027a1fec2c3854307d207a48a081c714251fee08c8a59021a194409e8a6d0ca6196453487fb1425156608686510232156447d8cf114b223bc1fb8a131e0619642a18a6c99e3046424948fb8ab2043408c81c7142623bc249c593092523c6bad8f9891df04f432881e9023229642a18a6d0ca629a43fdc22f03ce0be417685cf0b0603122e7ca53132e29b430185ff14ca1d9407e873b2055156608686510ab2173c2f48f03038e5224a7887bb899e4e722f4c65103a20fdca4445cf8ab20434328854302250aee2a782ba8a87000409e859500b2015417d85428ab3164408942bb858e2a52089c10d0232180c00085ff05761b840628113022a164c2c48f2d273a0fa42ac94f123360ff478d455995962afc50e86c5038e452a2a0c55907d10aee2a082ba8b2f071c1f992a715962b14434873b0f7515062c1858b0bfe0004b07810d0bc6175c26884cb098615043b58acb1606165c8dd854d2039165e1f98549233915068d291c3239e0fcc2a48ac4857717fc000960f0576150426891c28a833cec2c184ab021a180c2ff864109a2452c8d291ef038e165a15dc251049e043415d8643038e160c2c7858b0bfe0004b0784ab0bc6175c2b686030996130c2a091d3237646742cbc7650566592a2a0c643038e180c2ff869f0a82471c94f87648a8b01542a1c22d03cd15068d18643038e0fcc05892a72d8e268443487af025e042c94d87ff037258240db42bb8bfe0004b0784ab021a178c2eb91410996130c320913d22860fcc34f940a821b04642f185d7000217fc08681970576583c2c5858d0b1e160c26884cb098602f42a0824d228e450489e91430a86152c80145438bfe19e4339822f049e0934bb789b116062b1436083f516023c0c2f482af03c628146e781710a8515068b9915b22fa15148ca8549158a0fd42a045458bfe462433c86030eca1d7417697268a8326c44848b02857704340cb81190c0617fc0628113022a164c2ca8f2d0dc219e48a3824d2311065e08c80010bfe065c0628113022a164c2c485951e5a29649ce83e90cf243447864197823200042ff858b0b1a163c2c18a59132e04ec1478a130cf201640b9c0371e1904ee532899714da180c2ff8a530eca03f439d9016821b17fc09e810d0b26165409d86730cf208bc08988aa827704342c985ff000216241f486030b1e129c9ce81190b2a1b8409e813b022607a42a2824d032e49647a3906f038a152c514413b821a1624301858f094e046409e811303d2284c0e29662821b0464062813b0b2e05cc08c854114da0ba42b6858b0b06173c1478a13038a0aec08687ff1232236c39782d0821b02bc08645cf94ca29b430185ff14a61d9407e873b20e504ee0b985ff0276162c2c18679051e04642a0859702e604ec2c18a6514da0ba42b68a5301fa1cecb7344118312246209dc59702e604642a08a6d02761784301813f0bfe04f4370841114be23c411588ef03ca1fec1a481ab0b9e19cc52c87b50c6229ac52a86bf06c248522e7c1190c0652ec2c2840f0b9d23be08c8a5f0c061b8453685e10bae17fc01784210ce61ed447748f18232150452f86030b2e05cc3708a6d027617842ff867514261ed40e288ef94d61afc48447fb827a08ac3fd48c1827a1fee17681e48b9f299430185ff14a61d943fd8fe08a83046405e81730232180cb83854102e604ec08c85e30bae00042ff813d0b9e0314b07858b09961edc2a2824d032e48447a381c507ea52223dbc2ab0002016402a822b002a4cfa2e7c1190bfe124c33945459e3e07147a894888a83165c0b9813b027e04f411985450b9e0aac626933f03562adc00a86170c5e253c587846f0a320a544a782e10ada04f42a0871511f64c1c9da810f27be00bc5658a310cde07a22a0c7ad129e0b842b680010bfe09343618aeb2c1e162c2c18acb00aa2c0c0198f1b2612130c2a08f1c8b9f046405e4545827608cc08c813f027a151430b85ce8a8b04ec1198119027e04f42a285cf83560aac05e45458f5604ec1198597023218bc31887b7156a173c4608915122e24643f7888d0a8a124c56445458ffe0b8409785e30ada119c45f88ef07fe0434200854515d2160c58048ef805e00cc4a687e9000e00544c188e98526037a460d34511b62ba4397858311d22c022e7c59705c204ec0b785e30ada173c28685130a362bd457489832082162c1558b0115924cfc0038015129a230446d872f11d31cec1688a9a918300cc48b89190f8622343ff808f07fe043410c864901fa4fba3dbc2e10ada230444589190a32147428a87ff12de2aa4155858b267e2a8c00a810f127d165e09d81190ada265c3db81731372165c30b862f0c6226dc4ce85191115165e09d87b702e623a42c189b10232265c4dc82e30b2e08cc2b6813f027a) (ReplayFast.packedGroup 6 0x95c85cc2cd13e542de06184c90bf20e3485b50a38012003c49f42cf9e521c6c39087230bf20ab415482a3055e0d241a78343018602f426484d30da65cd41c690a3059e42de2ed850701a90b3eb9a86030bfe02b402582cd059e1d9486c875ea14725a44b3895d000217e41c6896f213a08e4166896ca13f16e43ae509da0aa423c817504fa0820352167c2cf209e29444f78a5314aa003c72f902f1ce205dc1378eb29ce304fcbb782c31ce140be09f902ea09f413c4f889f513e608e484cd08f1cfa39fc1cc8e84a11f56bc837c39f0742466282ac13d1ca2428c1cf90a8a09f04fc09e904f142e29c45448143001e3944829ce5d04de3932827c13f027a413c7ed800f047228640a19696a09f04fc72f8143142a08e4817ce6102ee3a1272fc13d1c9e397c7284fe993da050c5084fdb93e2003c5394f05821a3c141aa4f5194420ddc5134f47933a26b41bb89a49e770b6c07a952e9e73223448b4f2f92ba05644b14f29855e0ab439182a3021a008c00e848306aa3c5606a8f058b76033a774c13f2e613b5e08e97090f253aae3d7821f21b53aa62d385ad15f5177636182950e2103a607485b10bb604342ec8ba70b7e16dc2ee8603095230de059925c8bbb04fc2ee8b3781ae034418b881a81d3379409280e91bca000447d80828bbb180c2ff87671d5503a60008de50b76020c0f8807d044e16e42d7918f186e180c2ff8ed70ece1d74159831905e206ec2ee882925124aac2dd813d09ee033c0748ea9016642c459b8e8c9d53438c59b8ea89daf16bc8c782d11dae3aac83f84f7058249942a58a949daf16bc8c782bb1d560b0c27b8a950a92417a755d18f23e20aec8144de59d56379428092309d5737942fc8391246137966f28deb827e081a6f2d18f1bca07e47e64de5948210dc7e64cf18c0633c26ebc3ad06a9373e30196009b7f039c1aa4dbb821a17e41c784ef1bf936869ed91929aa30a84191828499e3149ca5b4c378c92463a58dc0af202923ee09f80d11b7e035a477c603094a16bc25347fb8c0617e427983910b6212a23f0c13f027a001c005800914aa27bc2e9c6330359173e235857d01161dd448887e08b2f0434302800100aa163e05b934e81d704f409f81ad021a000400a82ab01d606ac1aa822b08e6015a2acc0010bfe101c1f3847900a915160008a9501ee17322a1c5f908f611f431a40f181e202fa267c13d078e0a3c2678e531caa0e6424944cf827e04f4147817d210a0e84249cab50c362aca147ca09141618644fa4203803e04f44c1896f12ba187c72c800d12550466115933e822b2b6c1bb8ab482270f94094410d8bfe04542c6858b0226046433c80010b1e0164b07810d027a080c147909321320fdca4484c316350a3e10185ff022a16342c58113023219e4086813d051e42ac261942e851f04542678113023217fc00081152c1e162c086813d039628741fe83f7216d080e086813d000204542c5858f0226046402c8ee7098602cc7774113822a130c08941fb89fa30da08cc5ff022a16342c186030405044e2ff8001022a583c2c68583021a180c09e876502262a5409d85431bca423208ac1190ff6046408a80c4832f04f40fd413b827a151208ac1970c06043400085ff027a164c2c4939d07d2129c09d90b9214242dc6a881151dd23f6c79682c10a9619e4562962b217904ee09d86030b12129c2ff8593021a04f46a881151e5a19e486e80b11fc904ee3018589094e17fc000859307d24e7408c86e1021a04f409d90d5219a12c455f8d5107fa3b5a09dc6030b12129c2c981190dc204ec086813d07e62b2c5628abf0d8a43842a58fe8832f180c08c810d027a03142c48fd7094e4f1a09dc10d023200042ff813d0ab2124c0cb813b0b2616242c78a59273a0fa484783f3212504ee08c80c50ab2124c08c8583051e04ea249c10d0232180c00085ff027a124c2cb85930b120fa453284a7022a5ca47ef45978232124c06245458ba6150e09e90b32dd63fb2249c10d0232180c2ff813d0b06163c1478a530b9e1d9416082c31fd90a3e08c858b0b0629b42ff8493051e19e2249c1190b1e265c2c58a59021a000409e82ed1426016432c80371de10bb6000813d03d20bb42a241138c0617fc09e87651fbd043608c8603000217fc09e810d0ca2044c2cb85430926071c50981e911de160c2c5858f2c1e296402a822d03ce0bb4529876505820b0c82a83f3099e40f2477c13d021a19442cb81190a86124c0e38a131aa207a22a1c597021a194408c80010bfe04f42c885870b1a150c52c83e9273a07a450981d11dc9124e2cb811911de124c52c48ef8232165c536810d0ca204f4329865914d2284c11781e903ce0be4176813b0b0635422cbc113021a0464301824d0b2e23bc2ac8cf111f61b846a885e91e2123ee2cb8113049a134426180b322f923be08c88ef0b2e044c1268119000217fc67888fb2c1e368247dc1190c065c1c8b945978232124c47d8d511b76043432888fb0a8600bc3218113049609342b68603000217fc09e84ab0b06163c02c8055045a079c17687651b9e0fcc2cb8acb2d8a26826e7c4d10b06044c12684cf24360aec81c4dbb8226093400085ff1b76583c26880af20a536ee47d8d518232595247dc10d038e044c12686510232180c00085ff027a07a4a4485591462194c51688fb1aa2))) (q (ReplayFast.packedGroup 6 0xa2c0ac8274a8f311bc5fe406f88c201ba3f2c1310af61f9266ec46f08da2d4c11a8cdc830f186c0c3964091db4d74006861d11d951ae2d680652e194be615581a88fc3585c03283110fc138062318e008887118cb0b92f9088515462de855108b200ac1f45439861a16ac090542f80160a3428d80dea79f0d041a58208a78f16c422b47a3864e1e8a9dbc4c127394ece33996330ced0cf635486ad20550ce6afe93cf1e0d0cd619a8339067a57e29d8c7e30f861fbc45d833901bd4e7e15682d2a7371acca9c4d8985d236229bac7a908d24d529b9c12f0b02545446d5369846618c4ada53498a260d8499953298c5a4ca298dc3bb26814c5614a8714a6231b4c39652e986960d043d2877f0d254aae38f8354889f0f142278c0aa53f0bf405e528b89f6128a93ac66b0d2549ae3728792a1db1b4c3944f7f9efe3b2c7eb81cb1fc935961a490ec97fb017c5f9c213011917762ee8bfd17e215bc5f94bfd8ae215dc5fe45dd8af615fc2ba8d648a2b14542ee5265825a11940309212a4b3122c2cd8c4ea42716ac9d0521181ea169c63e51ff8b16462623d8354a2fb11fc5ce51778a620abc394406f8b4601ba8b9c37709c9456e3d79438a18f1bdca3e4f318b4e54ba783c4712bfd3bae7758f3122c607447834eeba18e3bac0e590909e63071c0e28f30a2af11bc14995369e570fb432c83610cf60db479551298ee65ad448a51278286448e42c91039066075227ac6b709ea12a2876c34b05ee0bec0aa81a8a1cb0bac18c82d2a1c71aa4aa850e18d5249d286ec0b30162407286dc16902d6054c0a8831f25d1436605980b1204d43560a48367048e574a0d7d375035e114c59e504f8d4a4e24a69416182c24a2c0db425785460abc78a82568e4b14b438ec47506a9095e38e8257021a17e415682a905460abc827835508ea11cc392836f021a030c26a84fd01a9246e851891b12554346797817724d609348eb4f2fa26609348834f05843e085c5164eb78bfe00041f58ad71cfe57424b2c00112c9294679789688e3b1c74782493b85ae0b8c54e47e1a73e048238ec71d05520abc528893b12ce1f84007893909062952528c2af055a414c2f3871d04ae043400085ff0bf20aa475b8a5d21aa0e3452a8a51090a11fc534863907ce0dbc52c861d1d263a5c74e83612ee60f4452f951b14c9294615782a9055a414c75b896721aa295428d82a314a2117438e82871272434410e928700ba57e286ac2af05520ab48298eb70546294438e813f069e0d0c241820521a324e452e813f000228d403f815900c6389a866c13f069e42f61a18204a0a70074241802292770abc15182ad0e3a24ec09f813d20a608ec16750b992ea003c55350b7a25a06048455053855e0ab438e834f068604fc10282a31276414c00085ff216e0e4c241847b075a01fc1f390b90e4208ecae850b9827e00244ba8fdb12c542de09f80010bf218e424290a300fe25d44b1892b1fb7018c7be493b92d23f6c00484831275414e7978159001e002451d8483126d39b65409513127539367308e6d049a393275bc257027a399238ec257021a04f415682a905460abc4f7871d1e0a176c06a8d971ccb396c7328e888e4b179c23a84770c721c92732c24d1d6d1c7615682af12ba0aa44f782a304ae0d241a783431e0a3ca4732871d20a6120c82ac93313fa04fc000813d040a27b403f80632ca63dda829c95d1e5227c42fc838d13ea002c499847f06de423c11c90b89ccb0ab4157895d1e0a3ca482782a313e2095c09f85f9069e0d0c392820520a618e44fa84851cc9414e4f689fd027e00042ff848308f60eb4499807f07ce018cae88f7d04de3f32782c2af0546035482782af05463c12827c2af0546148c06a4f2988f211d44998971801627d238dc9f9141224cc00085ff00ae27ac33b80350cae387a12bc2570e361c8c08682a905460abc1a189710bb6035406780c30992141c6fe812892e304341aa85bf019d1dde25086e08e432a9c2418942859f5a5c0ba81812205095e09e82a9055e0d241a782cf04ae24ac4ba84650eee25c4390895f03ca014405e491b801a25ba390c2af04ae0b3c4ba892b08ca1ddc4b882ad12ba0aa44b382a312d23ca438d87210e46180c09f813d0bf2050c48d86e1262a0e344b7800d20a6415248dc2af0552246a3bbc2af055a25741548967054625a435d877712371b4c061477792560874099813d050e0d241a789850f560b8c2be902f12be079c0f28651005e1ddc48b891b0f8650d4045830b00ba4a1c4b1502f87da00042ff813d037a050c01a865900ae19e4778425784ae0b3c79487210e4600042ff813d05520abc1a4834f0186134c36983cd08f6120433981e700ae4baa73fca7f14ca08e454a4e7b82ee395a738c50106a920fe09e883e84af549c12b4e5182ee3942732c00b1265398e73e83991cfd361609f8d849cbf05dc73183991cc9395672a96991ca520fe8178e5084af04c41678f290e361c8439186bb055a0aa415182af050e0d241a180c30da642dc12b90a3107e29cc52a8ab7127e1eac10e8e5f059a2a2272fc253047240ba41fd0a3021a02f406185f9071a180c2ff851b213a0b3408b802f209e1d9441f893d151e11949d9483f9ce220fc72f81771c8520fe16282c11cf5095e4f889ef13ea2834499851b05c6002c06f87ed107e) (q (ReplayFast.packedGroup 6 0x42146d5880d10b20fe488141cf8aee0a2c289846706c22d545ac815903aa370441181cf10192d5616f814328892d365bc8b6716ba22ee0a1815903a9223618787a9051616640998833111a11bc00688bb19ca05640ea8b4d039e023c3ef8845296d2d3623785130266166419f880d0fce15bca3c8d250b6a30a245dc133061e1ea414582df265d22361458d1905be050c5cf884104760952419c1330aee11ac01a88231066142c68f82df224d20ce01a846b026622ec45f87c3111a5cfc04583ff19c6017403183cf0416346a411c5770a26208a13ac27516c6345465e8d0f1a26343409987a90aee119c01a850b104722ec446840084eb09d46628cc319922d342bb84670f5204cc9a4427585220b7c0a1882304ea33b46758361217d208e5b98d2d1a6211bc006803508024e1c04742758f520c4c13a8b6d16de144c2bb846706c2511213ac3130f5204cc9974185830a34f46638d2f19de2dc468887a905be050c01a831302660a448914185829e0a2c66881851982348c6948ce716d2119c01a830f02b2003404787df108a09d20c2ccd1030a2d5400680211971061616f814303aa0564681818516bd075684290890732421a0c2c30f0f520a2c099800d173e21644118833030a07540ac803519f133461458cd11abe354c5bd8d1d05be1ea418780350266449a65cce551cbe39a40ac8cb90286339a5dcc46b10192c865dc8b2116f52ee600680091771557e189946aa1df05d40bb8e76a1bf37ec85b8e6a9bf705d40bb8eae99431a54119822f02a21a3c3bc8c310d2a0d3c396852906965f2406146cf8d420934aaf4663a1be42fc25890ee818337ec06086b50d2a0d2c1a786cf0e5a1784331878a8b2b1de434740c19bf6223c65086af186203041a482fd2c761cb2060cc31111e1e1c2c685950181216e1a5834f10b5198e3318606af973c24776cf37038e3bb26fdcc910e4e1b3e3678ca18c0e198c3474c91869e1a52612c7a906123094bce4c8d991a15c42bb8ca0991b32442b78c8c84a7050c12947898b4a1ea418786ed1bf64d52333c5910cce1e22be4c2a90daa099abe3c3150f255f161f3855f0e495f0e2dc9490af8311f41aa57bf888e0e941c557bd88060d52baece7506be393cbb7813f1cee06b41e38177073227d2b92c6b12e4959962d885b5010554363549424a9231ac4325975c8a0b5434282860f0d6e55e4a8e94912cc92c6613292f32e262c6436f53e187fa07449f08368af7700ac6c6552b89e613041aa54598d3654aca2c4c538432314a3bbc6b30eae1dda15fc517057d5ee623a848300f95ede35787170e1213c4bdac50306a95ebe22283e6ae4f0e3c1c695752e4d5996af78dc52c6e4d84ac7951d2ea259942aa8e0aaf5b1ae4af557ab81c65552bd2c4d7272d593607180cea1c3191487053d383225c4a98ac4792c99024630f8519262a02449e950db8bea436a022d2f304ca132402280c497331a745cc4b338c222ccabccc2012bb95e562a792c6aa6b1904a9a5793879202acbc8c47f0ced52a601394a8af0b15342a7916caefb0fdc95d545d886e51749ce57798b6a37e2aadc02b2ab513e630784f92eef12a4bb9c4a52eab0e44b1b85b10b0657bc1aa555d85ae08e4aae9741909e0b22b9fc21705be0cfa984c57b00620b9498455b385a63694ad9815481ef03dc08557358432160462957318632362a81fc2eb207d138642f88a309c15cae3a893388d8b16c4239835484b31b1412c9344ae5314b439455b18c1618ecad88636ae4f16dc94851fb86b247eab91c0291b195c163049704ae431a6c0bf466187fa072c330571b8732529e21b837ca6ff0d6c9bf47238d621c8c26694a6ae331adc25384a50aaa13a41aa55a587fa5692b26c0752c99530634d870f29815c360e281b6ae130a7414297078682099ab30c6452cc15bde11880a4add709bca0a52618d4e1a8493056e78586191c9b8536b848208fc9b556d782ee59fe9fe9425251237a4b3f815e84f7095c13d8708ad9f011c94a55f98c8257e2b65c82b0b260d5c9d38155008e0bd408b56c38d565522b5ac38f2b0a034407383ccad3313f4ad055fbace657ec25f9672ad2f02bc7fe568b84d25c8ab3cc6a70d4241eaa6ad67902d1516ea2d839929a9516ea2d9042ad1302cca76566b818602fc0d3966aacff08ec0a4567381c659c2b31c3fd281558160ba9662836706cc06180bf2c0a59aab38c023003a120c1e1566f81c6129c25280c3017e13dc17a858904ce0a946cb566dacfe030ab35c2f504cd599e0bb966384de4daa46bc3a111ad59560e2957ea49f1aac350924ea5031aac3509280ab5f21acad748d784de235a9b5d36b0291594e29a92b4915f190c457564b8a6a1ef2b20c1c526e158ce1a5834f04cd51fe21b947eac1319041f996a4aa6b0fcca9a55618166437aa9cd3fd2d4a21c4ab047cd8f9a21c41cf953906f958060c0839f0292203c43887cd119a0dfc00980110c461894287829b01ba345c47387f0a4371aac350921aabff02cc92d4f4f8d4e1a847a746cbaa561b2aafcc1d1281d574e1cc9379254156be442932cab034a5405f5227a44e129aab2c39926f25aa2aa8c525017d54e60318010aa3706d484b526b8b4a49aaa65c233053e0b4aa5dc6510d25314e9ef803118a52c8e0f58b2303c915063278540a967155c35c94b2a96f) (ReplayFast.packedGroup 6 0x1184a8a4b6b8f8a4c9412a835b06ba2a2c19485c10c961de433a8c3d0d621b6c001972505520bac1698229046a2da603f812896cf00346294a8ba92216142da85628f8b1ac43bc86db264a192c33a847d04aa0d641ae8b650bee5c9423e864b0ef21ac406b87c50ebe0bac81f868915151f1615483230df24ca43e287a696cb148c5b194910dee4fca5b1c5850b5e0d525b0c52d07852aaea48962f0f3a4d7a12ad3250c961de433a847d0d621b6cb92825529221614555871f0c5a189c1aa87c50b6a16bc06b4b5b8af212ec9b38770962f2fec6088bc917be2f8c187946a95574c9412a97250ef2192c358875f05d62d6c33a4255a64a192c3bc867508fa1ac436d972504aa16142d983550e3e148c38c8aab0c0e04fcbc04255a64a192c3bc867508fa0aa4358962f05d60c74169868904aa5bd438c8b1695732ae41aa42558bb209525adc47d15152d66169903f0636034a58bc3550dea2ae608686069557192c613958a95171a5453ac3450599299e2bc91288f8b192c3bc86b10f8a16cc3af82eb261d1f1615485d9292258bc1918799207e4c041428689032a18e21a8c3510a3a1f12530d3991a9d296e13f827905a5295e30796d2947b193c2b083e28e9f3b540578f188e9b1d3c3a64a2b8d6e12a2512d39d06de11d42654a1f837a302250dc3992a71281e13280c48f7307e43dc9466906b089418f88348ef71de43bd842894031f2c6f492b10026036486a49fb87525c9a4fbc0b11da1223e0e381b69083248c45384e48feb11bc45b443d86ee118421e47b582da06aa3c0c88f0fea4d1236ac46f0bfb16945aa45958b2a17f42bc857b17e917f62ca8bf10b02359a2cac5770afa15fc60044ad88ce11ac5bd42af933e242455c41858bee0c5cb2d40c18daa2c5c0c282d10b2a0302139c133117d0306060835706ba21020c2c0c106b60d5c30086d50f6a05541ae83590bee2d841e182af0b1a17f44fb818506aa161c3c0877b2b861a5c7f08169046a299c5038a2b0042050c139418596c20abc060835906ae0f0c0c28021039f08d4bd0418596c227dc35d80c106b60d5c300835d0b1a17f415787b5030a1b540aa8359039e286c4fd84ad1ca927ee2cc835d06ae27ec0598e9093f70d5c1ac8181073e28044fd8ded1bde216250dc0b3240527de060835706ba2d84420c58d0daa30c4061458d8da6163426a46018b222d6a2fecb61055e0614060835906ae0f0c36a87b502aa17dc2fe86010d2a08a411a8169004223a23dac22f0cda1a5a300c5fd0c02050c530836114b518065128361143d17f6500836113f512b61ab8359073e0e8485a42558f32324439541cf86ae0d6484c418581820d641ab8b6107861b542fb8a8b14ae061453a8239039e30c43da967102a627dc0b582cf1d62394472641cf81820d641ab8b6107861b5452b8a8b030a29d411c82d70da62aac15786bb06b20d5c1e18a5714ea0a241ae86010bfa0d6c2fb815313ee05ac16781cf0d2e19ac3368781154a286c1aa81430b3242846d88255214e42946d984ad108257d20e7c9f7045208d451e802102b239820c2c0c106b20d5c5b083c30daa295c54585f705464c04396818502a627dc0e7822f045208d450d8169147a00840a181b52a3642040be8e4e839f0a8c5ac418585461b541198697030a19b413f81ce96c32c5c36ac2f705521b5439685e11b7219b4157815104cd2d7e86f88e896ab1ea49aa40c1818204f45aa8b5d85ee5f225aac0c104ae2c5c9888b5496b719ac2114b59850206125abc12d10b12d5606282fd00021a54347866b2d065e7a5a9ca6f14ba2714aaf8a3496a33fa40a189c11466557c5104b4d828623a25a5c257021a180c2fc8f152b521c641aa4b47846606aa5a1c9c12bee24d20c2c6970f060b4a060c0c1030a1a52496c4610f5216a441148e984e639541d0839b218922ee10b82111969223e28b88e8911b084400493aa84e7394c85d817d210906160c28273069e2c5c395485b82260342424ce131c3a38640bb83991c2a2fa470d48338f524caa37ec5a30b4a32721a6c5130a362ec2157c2330d2909ce15486d50e4d075629882af0e55073e15681550355061637186f50df6184430786fd0d2a1a3c106822f045208d411986510cd63284447885b0d761c643698781125a4e741aa8599030a075413a81cf18b631b46418c8b18e632145a0828905be15dc3d4850b02662ee20e7c1d504e6317c64f8c77194e2d1c0e78c7084e70d846f98df704e509d6630830f061631aa139c57708ce16649a441d5968631bc6498c75191e31740e7c13305be4c8a0c2c5990d76053c106818504ea0a2c0e788330f520c3c4468ccf197e2d4c66c8cdd196e144c099815903aa09cc2b78cdb0b6a16c4040834d19ae0ddc7bc4273917e2034424824b04e5223618787a90b3215dc4468b5119a632d4099846b0a1622fc42494b6911b15dc2338361269204cc6e08159169521662338577269120ce6708cbb19aa337c5ab850b02b2119c1b085770266370c99941cf8b32073c4198d5919f622ec6934833851621641b0888d028633a45b5830b02b2370c419488d86c2119c0ea8db71b6a0564411803516c121662bb828b170a34846b08cf7026611ac16f81430a160c2c0ac8dad1019073e14585990f520c3c4468b4d0aee073c5ad8b6516fa056416f81430a16)))) (q (q (ReplayFast.packedGroup 6 0x24443b88c9b0b56308237ec6fd0b562d1499a8c988dfb307c45a8c128887110c5e78c81168a326464a8c9b0b02144c60244438dfa110c6578c690fc2308237ecc19139e3192221c6fd1346263448785131006305463195f716810cee3bc864b0ce617e4086863908f6364cbe1835484eb034c30b81850d621de436d864b0ca21aec39782750c52181c4fe8a03141a27fc50484630b4627744d1833b122e239c34242758d621de436d80d30e3e5d0c3258673030a5c9415486392bc217e442585d704ea10141aa855f29221ec406b42758d621de4b92864b0db60aa406986390bf2185c33982550ca21aec3978a8b155e117423f827513761bf42218c971836321464f8cab0b562b52221c4430b46169c60b44439556277464d8caf191231a459a837708852aae60c8c65192a273e3f08ca28dfb04b40998b3084eb2abc22e80d30c7217e454586b10ef25c9432586db05525d0caf0884b0c2e19cc12a86510d761cbc3af81d5105609d457186fd15562b343d58ac30dda2f3463989cf18ed2b0e5618ca695c7325c6568c85193e32ac65480430b522b56289898c955f034c31c85f91516549c55787790c9619ccba185d70d625c9436d82a92bc2212c38f861704aa194435d872f06aa16642d9875f1056075413a8aab084a00bc56a8c971836319c3f08ca895ab2b344848bd70dda2f32566ccb30dda31ea557c0d30ef2192c33997430bae1ac4b9286db05520954a48962f2dea0c742ed8dc72a4e10922ebc64b0d62175a545c0d30ef2192c33981850d621ec42528a8a9097378c423c3170509075618c8c3a81a71de4b9286b10db60aa4423872b03aa5bbc2ec884b2e5e1e9c19180d2953f0ca4041495186224992425c6b12e4a1de436d82a904aa192c42396ef0ebe075417982af16b1211e3bc864b0ce65c9412a82f30d621b6c1548719153e2544169879b2922161442395790ac5211eb9286b10ef21b6c1548255030a192c6a586730e322a7c4a8936505e60b4c3cd875f105652442c286c50636439481f83010dc6194435d872f0b3216bc5558847159a2abc2858b17025e15ec4258ad518b2342c6bd80650f5e118c9094ad58f521e4c4918927114e202445f84e50866118c0908c54909734d46b88cfd0f26212ca5b4aaf8a16268c487891d10062114451879315aa2abc0968121131a1394a5b843319fd2abe3d58bcb18ae2abc6204ad58f5634dc5f28aaf1a7d2b3617982a905a60c0435d8acd1346243c48e88030f2635b46258d0700ca0482566cd05189235e4aaf8d6a935f08844d7484785e60aa41698301159a0a2c56a87931806340c6bb8d7505d252dc423812f22b52b5649089231222211ca5b8bdd11b63402566cd3d185a33bcaaf8d3295572aac56187931242249c4888809134631ec6108b352872326a561ccad196632746588bd70a161eac557c46326e52aae6538c1918ca557c64a4a9f880a103c1aa855f0f32524253fd75f0ebd254635887790db6192c339818512a21d943af93ed0b661bdc9a749e793663d1c4ce861d24512776285898c93b3017c7df49d38a264d4a4e7c51326e526d653f8a7b135715bc88849a7937a264caaf89a4934715e43b8498d8f5615e44c6495184aa0abe1a2975e830b095435887790db6192c1ad835906ae0d740c28951055e192c3b2875f0b66158c2f185850ce6267e117869492a32d8423d9786855f095415787f586365d7a3c8c5ad2e161e42157c1850d621de4b9286db04aa0d741ac85f705e6194435d872f04ca0b349878345063a079401782af1056106405f8b650e160752157c9a7025a033c05a82af0fea2bb458a8acd0f5216b442c47f5921226ac4cf89a2830b1ac43bc97250db60aa412a835d06b20bcc35d97430e3e0614337822f0c5a0b4c3fa831d063640fca4892ef12a216bc28349a793b2279c4e989cf133f144c1b08b5a932b1eac233857d131b22dc488877092a327745618af915c62abc57e812d0b5a26323fad72504aa0bcc0c2822f0d621de436d82a90fea079401782d3060218b4343866f0e3e5d0c1ae83590c96194435d872f0eca1d7c2d98c3d27e65cbc3e2856d0b120abc4a889dd15862be45718ad5025a16ac4c6c7ab10b12546157850d12a22634096899e92a3242454f89e705b603d479847f584ca5c92319c1330a1a1fd20c2c6b10ef25c9436d82a904aa0d5c1ad85f70c9619cc0c2814d1b4a179431c847b084a16149f6831d292106163bc864b0ce61ac436d871f2e860d5c1ad85f704aa5c9415481850c6618e41e089511b8e10942ebc5d70b0a5bd24a8c6b10ef21b6c325867306ba0d64b9282a904aa1c7c0c285f70c6618e41e08b651056185c17986510d760d140f2802f009e10842cc8aab0f3a16c42da875f063226544848aed16162be44a8850b134d18ce12a87790c9619cc41586b10db61c7c30b97250552194435d8633116208ac98f802f009e10842cc8aab0f3a16c42da875f06320abc4ca890915da2c2c4a88513134f15ec6024995931a26d44ca87e1134d061632586730bee2dac31c88b104564c7c0d48421030a1e743af4b6b86ae0d6423d83c493770c9c61d49af8516056447647c5a5561a5212ac6b10ef21b6c32593250cea11f412a835b06ba1f1454585c106522dac3b293ed06aa1c649ad499f935626ec4d7899f134e1eac2bc87710b46) (q (ReplayFast.packedGroup 6 0x344298872d07260dbc3ae975f0cf21b8c39784a50c4e18e441a88b30bda4cfc2ca80150c520fec563846d08d518a6a23920487f70d841fd8aef0626290a313c8b3021a00042ff8693287a176c2fec3e70ac5177626a80c48baf144c2868ae0873b17e42ff86030ebe1c2c18b975f01a21b8cb8286bb0bf20e4c1c7836f0bfe180c3af872f264a175c2f185dd0a1a2bdc513865923e60e7490545e3959e2b2c08d892112224f0cbd889a08bbb15142bb857d095a02dc57545d787260dbc4e089e513b627a44e886590a1a16946f889948a8b119c0968ea926a628cc5898659132912be2fc8393071e04f41cb850d1dd6289a256c57d0afe26e210bc9d1159e27e452c8a1d025a3aa418a8291042e20ca235cabf13a2274c567443d8dc6035c13485f9071e4e7435884a5021a034c35d872f0bae10f43cc86f90dbe1b6cb95875301a2561407380b506aa177422e846b155224fc5568ab5156204cc3d6911088d7516c707854501fa03d44ef443d8bf20e3c23585e3095e2b844eb8abf095a2bbc28685a72f8e0fec9a989250d1e11dc1f88893087a2b42257c3610a2612bc4e88ac112822b3c09686d48bc749541cc922287f7119c1b08ae1128a275c5738aef0a1a04cc2d397c70bfa24941fd88e71a2d175e09f813d241e48148d1920d217e444c35692cf286511ae5518aa9127e27345568abb0aee04cc23585a70a162d5228bc94b0c322532232c7af0f5a2c1a154d39d04aa383c2bf846706c2288c5b3894484ab04f409f88e904aa06040ba910e84ab04fc09e83351d2506164fa89f913fe26fc4998a031416263c4f584670b4e1eb49844127800217fc22c96190415034e35887792e4a192c36d82a904aa0bcc0c280d3045e0b4c232831d2922049c2d884770a2e181c09f810d2f1a0d522e2c795023616944ed45178c4e589a093d72504aa034c11786b10ef21b6c154818505e60b4c232903f0636049c24285170c4e1a5228bc0d32e4a095411786b10ef21b6c154818505e60b4c232903f0636145c09384852a4e0c74a48864b0cde194435d860716460434bd0802f00961f14ba185950b5e17144ce89a9134a26f44cc89ad1c1e118428987888b8b04bc4848aeb156e2b74565892d1625145e12a86b10ef21b6c069822f0c5a56d2232c64b0ef21ac43af879d0f36110c38f86270d0e2ae2221c6950bce1caa19dc32706321d7a093c7792e4a095417980d30cde049c0008f2d00aa02d406743359cbe3952093c25501a65c9417986b10ef21b6c154822f05a6061432586070c4e1a542f185db0bce1cac3cd86fb29220bcc13284a503ca50b42b140d38d621de4b92864b0db6034cba186730e3e049c3ce87650ebe4d6c1a2825505e610849de42758b6a37820eac5b92de5049e35880d30ef25d0c32587b1024e52442dc96f4824f1ec435887790db65c94154825505e6192c33980d30e3e0614ba185d708860754093833b0c0e1834425862923f61bf413a86170ca21aec3978b630b5e1d6c415845d0a0e122419a85c508ca1dc42bd86850192145c25c88a1113a4e2c47389bb171a34244468bbc8a2f145c2898bba8d0b020434247719aba35cc69d8b8b135e3402342c12f0d7615ec342821f0fca23ac44f84b90a2633d44588b828d0b31546b18b8d1a1235ec18880610a261ea490945c58ca2160446d890f122a245c401889b11ce1fd44dd8685097217142898b8119e657dc61c46859ad2311469c898d17110cd635d877101920c6caf882d300ba08343428bf9181a303c5f78b2d17fe2e842d48513001a15e419a46858d0a238c47588e5123a1f9c48889cf134626cc23249cf96562c8404649b398222f8c18785a90f291dc635d808113661dc42328b2f181a22c45ef47718ee2268c2e18bff17ee2f743f08bc29367243c48b880311ce26cc4ddc21f0d0926ce5fc8be1178e2cb44c6c06128711ec63bc864b0ce61ac406981852e86175c3d884050bb64d3cb7a47b18ef2192c33986b10db6034c38f81852e86175c19d83550f621de432586b10db6034c0c297432e4a0aa419d86070c1a212c06b47b18f6216d4a48412788fe08b45ce804f01520d5416993ff084a049c4bb48b180c60ce47be826502ea3dda232cd5b1a6a33f45c389af1add0cee3bc864b0ce61ac436d80d30e3e0614ba185d708865c9412a86fd04ea185c17982a90ca21aec2fc8001027e0cec31c847b06aa16643ce81d5116201fc425846515ba253c5428a4d00c605647be48b1827a013c2e8479d8eca16cc3af44658e5e1e7448b88e708ca250c99a8ad888cb1cbc3ce891711ce20ac232821f0fc911964d98af312962b9c097846513b91f9623186848f3b268c6c4882b13511bf638f86170ef2192c33982a90ca21ac435d862b1162181c98f802f009e1084028879d0ebe07543f28909132624bc4d286fd13651f9656e8b09129e293437ec0632a25110e23986c5174e524213ac6b10ef21b6c069871f2e86185c3258673030a5c9412a82f30552194435d872f04ea0cec303860d0c52212c2eb86fd0ebe52440ea882b16c6117423f844301920c6c169820d131a26ec6528cb3191231ec5ea8bb50f52144c1468c9b0b521f924ddc9a31b122f424c6c915122e1fbc4738685190e2ecc5a4942f18f11bf630b86510e5e1ec44dd85b906aa117423f882b0887110c2e186fd11ca) (ReplayFast.packedGroup 6 0x3aa409689f3141e280c4fa89ff141227e4183850d0aee4dd2060c5f92672010c301870b021a00042ff843d018201ec23c85d30e32049c1aa467f8b621d9a2e9c043000210f42fc933903de030403d84790c061c2c086878b261e4dec2d883550b9714c4068443d808617e499c86030e1604342ff838f0e4a049e2d885ca818317e499c81ef008603040b78257021a00042ff820b0ba60fa409397c50bce11e431c80210e5a4c443168315087918b61b78acf15762bbc314c36104a9174e02185f90c061c2c2ff83dd0b974c3c3b340c1821a17e423b80c10e2e18b43c5838f0cd6049a021c5f903de180c38585ff0086170e3b382f1261d085e0ba8f7c808717e4301870b0502010a0b1c257027e04f40d586170c5e585c4f0404383de1d5c09e85f926722d7412b86030e161b8c09f872f042e010c0968ea902c6170c3d483152f8e249c48e88090242017410389a716a60bf4169820d0b96557c547979d13f9172e51c979d13d9170e3718001027a2a8456f8a6f137a283c18382d705fa0a442e182b9250628cc527808316a201940da8f6e8b872b7c096813f161a3aac401812100ba01941038a4e82c7010c0f785f92672095c000872f02c62a8456f89bd05fa0b4c11582251466293c04180650b85058e75485f90c061c2c12b86e3021a04fc09e83152f8e249449388e71012048402e8163134e0bf416994cb2b0a083411881ad0c2e1c5c3c586510cfe252c0308ad8808704f42fc933903de2d7412b86030e161b8c000872f0b9a276c4f4898b13aa271418485a505fa1e4c169891d008626fc11582250462270404189c31262018c2e1c1b51f0d010e10687a906125e740998d83008624c411a89e08b5304fc09e85d2842f17e499c80d103de1d5c09e8b5d0dc600043978107025e085c2d487a90b8616942e586d50b9a0c243c9891d0c52031236ac6e3027e1cbc18a97c701ea249c54788092abe048451c805d040d18a629882570da64c4405c88630c5a27144df89e1043e5e722e5c72f0dc6170c2d282170bf20e4400085e30b9a0b6c184879312424c1cac2810b0afe15ec4e8928513ad16a60f7875715f627a455085a7060e0b6c07a85a90b8f172ca9745a98eae2a8407a83070e5e0b6c57d85a7023a201442782c9100e229c37182598166138a10bc21715f627a45508adf1576169c18380f506ee143408e84e5114e201a10bc2170b86096454485a91399170e4ed8a930b5303d42f142598002143412c85cd13aa0c241bb88410f25096628685e32f8e03d44918a8f114e45ca0f7c5f92672180c38586e3021a17fc397875f0eba0c5c068853103de1b141c882592f6218a410b85c30b522adc57b89e515ba14341bb88412f8d170e4c589ad042e3d1c4ce97c70a1a210210bc5c3042d16a612c85f9021a17fc301875d26721c2c3af831701a214c40f786c507221b8c39781070b0218a436a82178b8e16942d4821715591b562fc93390bfe180c3af875d0e160c5c12b80d10a6207bc08686c50722041c314858105d204bc12c87a90dc61cbc34283152f8e2484493891110124f0c3ba81210d761cb4166975f06960174328813f027a17e4b6094a32eda18e4aaf805f035200544a1468593b6275431389cc8c53043436282570c0611ec5d5855f059a5d7c1a582eb0c521cb45b0836b0dc118a623d810d027e00042ff862d0cea0814b16842301060dac9ff945084b317e408685ff0c061d7499c870b04ae1d7c18b80d10a6207bc36283910dc62bec4f48b1315be169c09687ab059a5d7c1a582d505d60bbc5198a6f137a16043138abb08f631345d68a0f0522050c314825915de0dac26a970516c118a63288655161a18b4a7946278a1a0ddc230971d10bd178e75483151dad12be32b8659161111ae2f18a3e873b04fc09e8a09156628b45a68a68842f2b4c4ea8adf0a1a4d4a0f7c5ff0bf24ce412b86030ebe1d7438583172ebe19e406885310dc604fc000872f073a085c0f78561175a0b34b1b834b05d60bbc02c95eb2b0a4cfc102846b000201ec2f1820b095e15122f1c9ed146a284449b902f149912be257805f00c627522a2cfc31d8e0ff47d244af9262254caaf872088d7021423c84830e42273455d955f14750fee09e967a83df17fc2fc933904ae180c3af875d0e160c5cbaf867901a214c4371813f000204f41fd836f273a4e4439688630c4e21841db84cb016e02e42d88059059a0d2c10280ad00f62d4c82a8b5121d63ddc84581ef21350fee39785f9267217fc301875f0e160c5cbaf839d042e034429883fb2e0a0b342ff8679000217e417780592b0a37141e38a19156e267401b86591e890fee2fc93390bfe180c3af870b062e0344298810d09aa0b3417582ef0189085e12b86030bfe04f42fc8aa513a2287456582e70bc61aec431967b042d0e762fc93390c061c2c12b85ff0ebe0c5c371872f07f61aecb82839d08d6178c4e8446baebe0b3435d85f907260e3c1b785ff0cf204fc000813d06960bbc0d58059095a12bc2a2958516be26fa1fdc5f907260e3c1b785ff2672095c301875f0eba1c2c18b975f0cf2034429886e3021a04fc000813d0e5e1cb41fd84d5175a561405b80b9059a01641a582d5040a4cfc10b863908ee2d4c732846b0bdb21548d1446b873648b41fe874e87f717e499c86030e16095c2ff875f062e))) (q (ReplayFast.packedGroup 6 0x5c24ac286fb035202dc16b8a0f059626f22ebc0430c06129406b813f01a20a842ff81790ebe255c8768285068a0c0447d81630b860304096813d0e5e2a6c5888a4b0f524e6cb8495850df606a405b82d7141626dc165c2112f3a03d416545c384e6058c0608ea90086180c09f85ff027a1cbc47d80d701a20a840bc82850ebe0c041a083450b861de40f385d70cfe1b845ae86d514a51b8633f812d0daa28e450b820f05be046c4198927052220244f995f7267e005449e46d58582047440489270f2919fe5508a4f036a28ca2ebc5e30bae1b9455081b5149d175e54d81b51495170e09f804301ae03441508285068a0c040bc88fb04e6058c0608ea9025a04f48bb97090df656140d485d70f521b9454d8a4b14160b042e145d7825a2a845278b11141e0b043d685c3842254b4bce427382c60304754812d008604fc09e872f04e6170c26e88fb01ae034413482a102f20a141a083450bae19fcb8486d50dd6561437046fb94de1b9453546e1827e440409e90a703523a0c3708175141d1bae36a80430182058c13985c301ae04fc09e867f2e12034415082850682180c0bc812d1d5223ec13483450bae1cbcad084a509565614af580b703521bac8418fd90dc22a8407a89bc8dd704fc37590ff2212398487d86492a3e0e6ca9e46eb825a1b8455089bd141e03d40ba8e3c8dc31b9454d8a4b141629ac0f98c248dab04fc02180c102c609cc2e180d701a20a84142834102f204b475488fb04d20d142eb813d2ede4234ac281a91ce605d450786e5141519fe02180c1025a3aa40b182730b8623ec06880d704d20a840bc813f050a0d041a285d70bfe180c3b385350ebe137409e877903ce178c33f9143228e568425294ad228212ac95b913c8cff19fc9cd91ca8cff04f40e3939b214d178e51986e5145d175e2ff86030ebe137409f813d0e5e14c48bb8b5d21da1de425291cb03ce450c8539101038e190c5198a171422284c37581f3184a500a2e9c6e50dd22a1a2e5cb110dda2a0a2e1c0430c0617fc2e142738086180c2ff82730b87035c06882a102f21d9c12c91b283df17e41c7852d03dd09ce021810d0c0604fc2ff813d04e6568425d88fb01ae034452282a102f20a143b38a9306820d142af83550b86289c0f381e5285a111447891068b8706d4295d1430162400a139c2730977039c0684273808623ec0608273148a0dd425d806504162b4a25dcafb062a3aa4397970b023509ce021810d0c0600042ff88fb01ae0344041807b054211e40bc867f06a9058e06b804302c6453409f910b01821cbc47d80d1054205e41428301205203fc13942598bf209620b1c60302c612940218c3687f302cc82f4259871e14bc0f7416381ae17fc30181630ebe0304021813f0e5e0344150852b050a43b418080af04b109ce5508a3903f21e4212ccea90bc6047457d8b11100e143c453825882c7010c0b142498492092c41941ef821a17e4b1b95d70721030606089d713d2276c2d280430c0617fc39788fb01ae03444e182a10a560c4c0bc875f21da278c372850f24d6248c45384e3016647a2060c0430c0617fc0f780c102c61d9a0f7c0430c0617fc0b1875e82f304fc4234163827e2cda060c9db0a1627a43d485a500021cbc3ab85cd061203044f186e524d624844918927260e226447e8515138a034417b810d027a0a9c05a826713161aec3bc812f05b615ec45f93b50976117401783f906be10b44e840c193d200043ab85cd06121ea44ed8043027e04f412b8b5d138a0b5c06086ed138e0a1447d80d106820d144e191770d761de40f389c1036a3754071976f04ae04fc09e81a9137e050c087c1791c9d030606b872f13d2276c2d280010eae17341848793124a239c493813d16ba271412b850b0f52010c09f828511f603441a08345138645dc298877904e6079c4ea89c102c606d44df8b512135010e30180010bf21cbc371870b267207bc02180c113b627a42d287a9021e275c28585c30eae17341848793124e172c139c5b1021a1b141aa89d108ba11e42bb82731261170e30185ff0b85043e06089e913b6169402181ef0bf24ce4301870b0dc617fc08785c2887b02dc068410f8a521ea409e8b5d138a0434000872f0eae16c436285cd06aa274418482d708ee11e43c989e112622484494822102664c1ca1a810f0526262c05b89588183010c0f785f92672043430280c101a214c421e85b10e4a0d5423b80eb269e034429882570bf24c4431c9585044a4cfa21ec5f90c061c2c0f780c1063e17fc3b3812785e20b32075c13f088a081a060c0430bf24ce40f78603021a04fc2ff80c10efa0bc43b380d10b6214c4618872506aa11dc31c80e31ac903062fc86030e164c3c06085f9267207bc0218ea9025a095c371810d0c0600042ff813d0e5e1d9c2d88725071e172c1aa86c508ba11dc23c836f00f6082c1e795a10b1a049c07586170e2e1e2c32886770456079408c802f000e10f4be38921124a22243e188e70ba62f145218bfd1289174e56388b5147d10f65868abb159e2bbc3d7882281d7010c2ff86030ece16c4086835508ee117436285f926721c940f782570e161b8c39780d105020b4c11580eb2f3e10f457d8aa1161a28cc5678aef137a142c3d79210887b178c21e8a9101ea26a221ec43d26a6142c2eb8aac887b15ec2bb89a0824f) (q (ReplayFast.packedGroup 6 0x2c044f18a4b066e2b6a1b9c5ff000258c422e847308f611f423f854303a60dcc1d1c50f0a1a2ad21b9c4650002020c25d83a31602278c1b98ada8747000404184bb05520e8c4e689d513c224c44e1861906ee018c7d443a386e62a3c4a18a4115b22a9c081805f0c323d821b9c337147224dc08180611ec90cde096831100ca4e847b2853d0a723eca154c9df15ae2ac457f82a9148d06162f385db08ba180c2ff876516062c3ca7e859b0f5a143c36e818508e611ec23e81d3066d06164f2812d021a2b2c2b8925915d6135451281d315ba4ee452641078086035c09f832301a20a8414286f905be05e42ed845d00a2043400085ff027a1cbc3a8875b06e60e8c2be83ff030a041c2b183e701d6156423b847508f207d40f48465087a279454e8acb242228c221ec1070b2a10f42d389d713a2273449889c100663caa21ec12f0baa4dcc3e3976d16861964bc743ff8afa179c2ed845d175611cc23e847f03a612ec23283370a2a04b423583ff15d210f456d451593ae24c42bc81330d090ffe096846b07fe2b9c21e8ad888d72aa451d8aa7127e15e44a843ff825a18641ff8a43148210f62bc862687ff04b418887e115a2250c2bc805f27410cde4f28b0f156e2b745848a4d055318643f041858afa035c06882a108ba06144f28aeb13722c3c565812d0b4e15dc06087ad117229b447e8514830b15f406b80d1054210f40c285a70976278c4c589d108ee11d406089e1139a271432986191115061621e87ab0bf258dc2ed845d021a04fc00085ff027a158c1e783e701d611dc23a847903ea111431a81852b0a06b415489d1159228fc5638a8d14b204b41888295042a552a154c43d0f5604fc09e85c312760aa41ff8653005e1dd40f4891908d622fc19b8dd48b871eac5358a5f138a295435f8b5687ff24ec15486530eea3ce41ff42a98f5627845838ab315ce04b43608858830b180c36d80d701a20a8409f813d018258cc98c95851342267497c82a9030915f6287850b15d112ee2d385a313a910f62bc857d157d0e8e2ed810d0ac6179c2ed810d0c0600042ff80b90dba13542018a2507cd0dce021875b0ea2035c09f832301a20a8414286f905be05e402884892b4255e41b983a3087a262c4dc85a7136e138c45188f92ae202e44cb43a38a1e02dc4db43738bf258dc22e837305b60e8c2d380f5060e047440388a70b8e138a1d1c12f08ba278c4f287ad0a1e160462785a313aa11cc23b847508f2082c4e889e1139a24c402e86530c3200cca894373825e272454d8a9d0b4e1eb42878581189d0b7e021813f0dc6035c6a880d083eb17fc23984770ce505e60bc80d683a704fc0008205040e089c03e4187827e04f4b964179a8e6010c191810d027e0a1406887991b7d0146021810d027e035c068832305420a143cc805109760d52028c04301ae04fc19180d105420a1437c8af50dc656140bc8051030e0b2c0fa933e830f5dbc09f813d035a280c8778e4f02fa425a028c9db064604fc14286e30df22bd40bc8a45062211743d6812d000204f40e982d303520b54501829900a22174a1a87c3120a0b2c1b98af3030e2efc16f97b915590dcebd095b5128e2ab40068bfc859717e431d84812ac5074e52281d303ea280c16582df0d1a558a16fc13f027a09640fc90b684b304fc09e825902fa06047b642cb8002026c03d427383f244b212cc13f027a3dcc0ba8f7a83eb0d2c52289db027e00042ff813d299608c411581ad15e6251c03d8a270a86017c560867700ae195c01a8ec483a70d2c52285f92c6e09a44ed813f000204f40e9816f299608c40d6894700f618d402f83931c4e4f5471641d3948a17e4b1b89db027e000409e8a03030e1a34345958908ee11f45568ad301060dbc19a80651c61061e5018af50bf22bcc31b861b1d5d05e622e8269027e00040f88207106a0814113822900ba5ee403e8a03041a251c5798aad085e0a641d18519001a50040c341639f3204fc0fc9106821f043cbb740a3827e028c102410faeb63e02051c0a3027e000410382252f720082060c603027a0bd49c9826680a304fc10882051489010e08780c100a22bec18a82731d52010c39780d701a20a840bc86d51525043e060805115f60c540b182731d52010c30185ff2ede09bc53e80d1054205e43af8a93021e08f4531410f827e0a840bc8a93027a5c2405a86d9135a2b842bd8f3a80a3058c13980c11d52010c301813f0bfe04f439785c301ae23ec06882a102f20a143af876706020d041a28259059601448bb8b5d0d761de40f3810f03a607d451a8fe92b0a4cfa0fac1f514a6284c16c80af1a9107d60fa823d142d07d6096820f0491074e09e909109ba4252087d76f025a04fc09e8a3314de0b7cac281a9141e050c6d7810e80a3034412c976f1d520434301813f0bfe04f433f85d7016a1bec16b92532b0a02dc01781a90dbe1e2c328866300a2178c10781d31062247440181212bee0174bc9811b12a5014633182b906e601440259563078e07d440489270f2a18b45074663949e1b9452541f5824204b409e95f703ea254c4a282490cc5175e33f85d701ea26f437289b68cff2a843728a9a8baf401c26e900a85974e6c021813f01ae23ec0b185d70dca293c06882a102f22a843d68603094a17fc3af895721da0a141a283010b860304096813d0e5e) (ReplayFast.packedGroup 6 0x5bc010836f0002016430185ff027a24bc4c889a1087a2672173c72f008615f42f185f90c061c2400d81730002016426c96370bfe04f41f3863309061afc32c892f132226944dc8eeb006a0b9cbe584370df5196600086bf00b200dc38f80010d7e00dc02c872f0f1251dc32c80af1e3d1e262ff800107ce1afc02c872f126a28b451086eb0ca61d6c79b871187a228a201bc7f9006e24d2319c01b02de519439780430bf2180c2be870904ae178c00d81732c6e13640008059036a1a342f3816f0c721cb435d862d0b021aec1748773122e239c48792f70bf205bc31c836f090e0ca4b1b95cd00ba026c1698263073a18cc5138a2100de2862319c0370caa4d74551462d8b020ba4b62417389b205bc12b85f92c6e179c000847308f611fc31c872d0d7605cc029846b0d1a06d43d585812786246448887ff27be16a65138633144105ce194800102e5136619480010bfe07d4339867508fe05ce1c185d68037178c02183290bfe05cc00d975f0ce9006e00081730eb617e4301857d0e12178c02183292c6e1cbc00d847308f611fc34285d685db168c31341b5827a07a43168adc8037180c25482570bf258dc22e8001027a0bb402c8789003625045638ac11596268456294890f5e19543fc859b1dd63cf426c93728037095c00080590f1217fcb188603095217e4b1b81b50036082c02e85a9132226e410c84af006a0b9c2e745a98ff21c445168a310442194c17485ce8037095c00080590f1217fcb18813d090e006c4fe898f13d628141e887f92f95006e2d4801b01a91e262fc9637090611e436085c301aa0054b7b41b5827a252c4a7892f129224d432980372f9651dc2a58f3c82e7178c0218329027e00042ff872f036a120c23d867300aa1afc3758933055205ca375c5ff0ce604f40f486eb132212bc3b8c0351e891bae2ff8673027a07a43fc86eb0e3f28c4388c4af1e891bae2ff86730dd60174ae646bf8bfe19cc09e800100aa07a44a08ac715962684a4486550ff23d120dac5e30086000409e872f0d7e11cc23c81f500aa07a4ae6805d00f21bf44a08ac715962a344d08a3f291219543fc81b51e191bf609e800100aa07a40b986fd13222f644dc80350df51bf609e81e90ff21bac5188a9d095e3b4c7bf46eb827a07a43fc84ad05d21bec5168a170dd6194c76946fb843212bc2e74173827a07a44a58937129e24f44978935036a194c0b946eb945a26443fc95528dc324d4005895e8d7f17e4301857d0e12095c2f186e30d7e11fc06a86d51412280c4fc89fd13ea263c3d785a3095a04bc31346d5827e04f4118801503511b062fc9637027a026c04c8095267e07a42e146bf8bf258dc02183290bc61a1400085d68c6728642d186328d1b04f44c88f471dd51a1609f85ff040a081c1c18225295219d42e1462d827a2bdc5188441156d178e0218329000211dc24285950baf01fcae6427b8c0617e413d44bb8002121423b807f08fa12041b785ff07ce17e4b1b86032d0608bc34582330d1a11ac07b85c30baa28645528aa7097628ea2eac13f027a2d7a2e3c13f027a187c4748ead038e39da2e1c13d140627ac4fe844113e9165609f8229040915f602185db2e5d15ce01a86570ad5156607280d50a7b0a740614539827e04f41558515803e06b2285ca2d0ca628c225dc03500c63b94762446b827a251c49a8943127e11061bb8eea88234bf438a43738606557219bcaad07462a9c551899d1432168c63e432d8f86224c473808b08820fdc68b426d84da590a15ec2bd0ae2521a16fd3c30b021042154c225040906160c289c300c624c213bc47b07cd06160328061126d05e612b813f027a18bc5a34107827e271c4e18159020e120c23a89311fb62752083c9e12ede04fc2fc89cd0c7218741398f7a81ef1214240802081470ddc9c04051800201ec23c808280870b7c2fc81792c6e117402880430c0604fc2ff872f01ae034419182a1050a1be408384a901461d940c294fd0f5603dc4ef8b0114ca04b42d3850f2ae20a543608903123e22fc4d88579016e2b9207bc45d027e00042cd857304ee03dc287850b07460aa4bdc84830fee081c4a688032bee292a07bc12d0ae6166c3d585d51172496440088fd055255c452f80b7132e0ba407b42a98ae62ba453582e3016e03dc4db427793c6271428782e32ae21b04a2540a38bfe0004b18832308ba0434301813f027a17e4397875306e609dc23b847508f2082c232836f0c6a0e8c02e807b106a0e0c10280a300ae19dc1a5878b2f3e1aec154859b066e0cb44e889cd126227044df843d806a0ffe0068848866f15d42b889a0865b04b445c93a111fa0cb4183871115350aa64ef8a95158a28a490889b084ef0dcc00085ff2c6211740e980830552121424082b900ae09dc4ef8ad7156225245628a2906ee018401a8ec084ef000404184bb04ee278c4e889cd13aa24c43d685710266189a13bc3a304ee1eb454d811502063672154c4bb000217fcb18845d0552120c19b850f1602278c54d8adb1592040c1e89050866f11940008083066e277c56b89492ba20184b3a43378002020c13b89d113aa24c44e183d100c63ed2154c4650002020c25d83a307fe0aa413b89d1139a27542b883d11c0a189a13bc12d04ee2a3c55e8103060e15c43e44277825a0cdc51c8a3f020609da1ffc0010106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7e452241738036176c22e80430ba60c84a45805d025103f6ab185f90c061c145078a0b1266280c4ae828f13ea1b940058eb28037010c086813f00020ca42be86e30bc6006c37c80fd2b9a031c13d82032ac6414c0b9842f05da01fc10283830696045c02b847b0872282c4ae828f06a30a6c1a8443992360cda1cec13f027a3a7473d8e66866f04fc09e8e5b1bf639aa176c42f20a6558c2fc963708ba04342ff813d090611fc04a809b06de045c45582f50cee0e7436081b5043e0bb42178336840704fc09e85f9106a080c24182312729080e09f8001027a17e403f84750c6a14520b9c20300ba17e4b1b845d0002414c21c817300fe12b4505893314123ca4110948a82e701e40b944ad80ba1174000807f08ea428c1d1894d129624fc28b821f2a9d10e609e8095013622ac21c43a3852e0874046948b0fc62bd43f783a301bd080e09f813d0bf225d423a84790c6a007c0d6895d21be080a220c473087b3ca438d4439aac617fc042848308fe11e4390836f0cee2b6c4fe8a21082f003c2e342ed801e2ad430d954e836b04f44bd896f0882257a0b9cadb12ea2b644fe82990c360d4207ec57d00361be42f185f90086000407e8173059618d441a841682e705cc07e80430652000409e81b505da0e0c0f4841506de105e23a85d685db06d40b980fd0036178c02185f92c6e04fc09e82ed08e611ec20a80c7003e06b42e1891b066f20fc057813d1efe3904198cf5114310bb6194813f00020dbc23a83b905da08142eb42ed827e04f40d685ff0cee4e74086872f06964c3c17684d30f150bfe504865713d50bb62ff86770d7e12bc01b86eb0c6624ca0dac0fd0036010c2fc9637000206d423a83c7018e414c41a85d6806f0b9c01b8990836b05cc07e857d0036178c02183290e5e06d4ad094ab2b9a031c3a8875b04f601749cd813f027a007c0d685f92c6e17fc05e93192c6619d410284270dfa27e4129c5d5154506d600d80430bce043409e81b509aa031414e80c72cd906d600d8043036a08de06380bc836b1aec0b980fd0bc615f400d86f908ca010c19485f92c6e117409f85ff027a1cbc14e80c7003e06b4129826305a608dc05f820700f21b6433a868508d61a340da891b2e6a16049e189110b51094e09e80fd00860ca40b98001070607a43bc81f50bad05ce07e8043065200040298055070611cc96295cc81fb010c07e80952b9903f62be801b0df203f43a880430dc6178c0b9847f0bfe19cc3ad813d03d20bfc06392ea82e717fc000847f08f20f9c33985f92c6e120c1b7863508ca176c22e810d027e04f414e9239036a07a4063868d030e04bc2c081ad0b86158c244817304a62ab455a8aa70a1e5ada129c0af213905ce1b785f92c6e117419b945b04a903f62be801b0df2120c23f836f00860ca430185ff095203f43b294fd0bce043430186dd0bb903f630184a90afa006c241847f06de010c19485e7021a04f4ae680c704f6026c169877d09aa59b200dc57d0bce180c09e85f90e12006c3a88b5d095205cc07e848308fe0dbc2c680c481fb006c3a8875302e6180c254813d0bf215f43848b5d0bc61cbc17680fd05f6094a07ec5ff000258c420b833108e626944a18ad9151e29e456b8a5d025e08643d780fd06e5105e5168a151322285c49a8a1314521ebc1108303025e03f4aae43318bfe19dc0008053027a3dfc17383311dda105c2a58f3d038e3bba20bcac5152a2bfc32b8ed286633c247818f0b0a9639fa176c0430652000400d875102e6573430184a9027a17e42be870916ba178c09f842f00fe08141a5825384a60312173c2e70062142a173c92f006a26820b9c0432b9a15f4021801b0ea21d4c2f1817284a7095c2f3810d0da64c442c6878b2aea0edc20a848682e717e4301870904ae0ca417e82d301360174106813d16ba1b8cb1b845d021a0004bcf80d5005e02dc0718173070620ac11581db00fe1e2c23a86bb0e2e094c17684170266022c3ef87c3108a0b9c3d78331149252dc5404417a73a250449f862912890bb69ce8ac1155a18a457042e7a73a26d417389ab158a18a455842e7952210e452f42539266282450189f513f227fc50281330f5e166c42c4173813608340008603095204f42fc870916ba58dc2f385db08ba015c239847b0842105c03f88c9044a1aec38b839d0f5e05cc4998a0313fe281409989aa82e71ebc09f813d02e60954474861d28b6094c1cd8175222d094e0588ea482e724fc5398a19151229540998252803717e4301857d0e12095c02183290bfe006cae680d502e60b9cbd8876485cf176c0868605000217fc173847f08f20f9c2c742e78bb60434302813f00020b9c02b8117069602dc102934f088a01fa173c5db021a181409f800108e601fc102834b022e101c2c741738086573419485db0c0600042ff838305f20b4c116975f00fe11143b2882b0b2e3cb200dc5f90c0615f438482570bc61b8c02196370bce000409e872f003605bc26c817305ce07a40178055090611e431c89e70e5a04bc35d862d15ee2c245658add156e1ebc25682ec85cf1cbc021857d0bc617e43018709003605cc26c816f00020164173847508f218e421e83ff0ff2142e01b894087ff05bc01085f90c720dbc30185ff027a18cc2578d5507fe2502257c4af0a1518ce09f813d1df63bc40ba8e1e887b) (ReplayFast.packedGroup 6 0x6c2ed810d0c06087c1ffc75d2736158a10fc3ff014209dc07e848508fa006c021800105721df410f80570a2d09de11484ba843f121423b85f90c060b4c19083250e161a4421e862f043e09da21ec13d05962d7436980c487ff03f40508481090a11f423b801b0bf258dc0868603027e000409e834f0692095c15082ab03ce1c1410f82cb00ae170c196878b0a2e00dc77a8f0102ee3d0a196c3490686555a07ec0fd01ca006c0508687008611dc24282030ef203f461885f90c061c14196821f0efe1a2c169832504ed0f9609e976681fb010c00d80a108ee121407e8202846f0a7406a42038c0617fc3af831b088103f609f80a1090a1a2c23b85db0086000407e8343040a01fc08940fd81421dfc345804307ca0b4a050c5f90bb6010c09f813d01fa095c1018483014218e436a82310352026408941b5836a25d2050c3ff0036010c07e820308f2120c12b85f92c6e179c301813f027a1cac396870b046e1df419080c705a6061c11680a104620cdc2e143ff8036010c07e820308f211fc24182570c0604fc2ff813d0bf21d7c3ae867304ea1b0404c816f0c720cde86f8337211605f487442038086006c07e82570bce180c09f80010bfe04f42fc82030c2e1cac396870b0642031c11b857d0ae61d7c22097b12ebe11d402a8037030e0ffc0d6843d12b915ce021801b0bce03f412b82030c2e17e4301872b0e16031c09e85728afb010c00d85e701fa095c10186170bf2180c395870b0642031c09e8473088215ce5ae931101851106301813f000217fc3af875d04ea1bbc03f83318696081211bc5ff0a1615ccba542038086006c07e82570bf2179c30185ff027a080c1988405088215cc33a8b5d0ef21ca411b870a8ae7180c2ff86710fea1d7a198c20308f611cc1f6801b01fa095c2fc963700020cc4203844100a606f4235857d070618e403f85728afb180c2ff8d8b04561d7c17d82d28ae704fc7df923f230648a421b827306f111ae09e83412d99110623d84730036176c021810d0c0a180c00085ff088201fc09481130636163c3b344418086006c07e82570bce176c0868603027e17fc2fc8325040a05cc1a586390dde1cb49cd96b88663080c23d84730086006c07e82570bf258dc2f38603027a07a419881730c7200842e1872b0e16031c48d8eae8663010c2fc96370036080c239847b066204f40f4846b0bb60434000807f088200c43468117068204a2220ca33144e28b45108a19142216941108f5100c63802198c13d03d23ccc19882e7827a15ca101c043003603f412b85e70c0604f42fc82030e161cac394850b088207a428b803705ce15ce7798f0f038e3d12173c5f90c061c2c5198a27142a1bb47a6403785ce00dc50e4517821a180c2ff81170efa0bbc3af44418bb6000409e85f900ae015417c81e7068a08ac11181290c7211d403f420381fa095c00d85e70bb6010c0868603000217fc09e85f90642031c101844108ea007c08c86390e5a142c0f4805505f24c3c0948767273611142b1450b8bfe5cf2220c0430642080c1c185db00022da21cecb5d0179080e07e80430642006c2ed810d0c0a180c09f80010bfe19dc10183e7073a01fc102834b261e1d7c3b3878b0da64d3a1cec043064225fa101c0430642176c094804301fa095c19080c708ea007c2ff8677027e0a1400d810d0c0604f42fc844504065c1431c81a90696591a101c475003e17fc33b800100ae04fc09e81ad0406246c220839c895f04fc28544419cb238742f48eac840711d423c80210882257207ec01b008617e4301870501fa0cb410f8203095d145656d861b15b1142e03c8206895f17e4b1b813f027a43c49189135095e09dc217847308ea0dbc31a921724da0e64421817706fa1366a148146895f04fc89a813d21e20c94103838302e60174ab1926d02ee24cc504828f13d611ec2b989f884ef000403f8276865b04fc190881a84ef17e4b1b813f000217fc7e6918f246244d40fc8a4514820ddc21b8a3b04ee492a10fc21f0b962bd2101c20305561b52101c5ff000211fc23c83e709060dbc2fc86350c061c14b1b82030552026404f84ad05db49b491f91d7230648349148fbf1e82192421b86a72a81080e2fc86350c061c1417640fd8bf2180c00d87052c6e010c07e848308fe18d41b7820320a60aa4176ca0f1416280c14784ae855304fc09e90df027a133c87440fd8bf2180c00d8705008603f4101c20301a9087e2e98afb0dce29f2101c3211dd105ce09f8325055103f62fc860300361c14b1b845d000217fc397905301fa11d423d83e7040605cc50789331412280c4fe89f90b4a0884372878f2462492c4928437065905ce00d90530406558c2fc86030e0a04fc09e821f161a2bcc4a589810dca087400481731cba05dc737421f8036414c10185f92ac6180c382821f0c3613640b982ed24d905ce004817289b3254c4a384af8dca49b2101d563129a260c5058009066d03f6829801b01fa080c256c3a3160e187455a43a38c36187c55942038036414c07e891b2ac617e430187051d66080c176c97b13121b944c14203827a396409f8e6902e239dc2fc860300361c147598d8508ba010c0b98af5129a2a0c1908285074643340fc866282e73acc00d817312a61b944a341739cee04fc7348eb31b0a1174021817314fa0c8414290cd2916)) (q (ReplayFast.packedGroup 6 0x14841aa847b09021814301813d0bf20244339867727661dfc591807f068a04a2048c12b003603240868ba901220d2c13d82030f16145c05e427b81220d1400d85bb2cb9024600d85bb012208de194965c812304f40f4801b0b760434290835508f62ea40008091040601fc0da803705fa045a0dac13d03d204fc7638f0f05ce2e4477e412b803616ec086852106aa11ec2408ba9000217fc09e812b0a1619dcb199319068604a4048807e8257006c2dd810d0a420d5423d8ba9000204f4095805708d65a040d2c32d025104ae00d80c90bfe00040868ba90b7614841aa847b07ce180c09e812b00fe048c04896332b020a54aac94f48257006c064810d175216ec09e81292b9a0d041a1820304ce045c08ac6d9017d03f601a82e6814700d47728632812304fc19282048087033400d403f8bf2111c1c6401b8036043407e83551b9e010c04880fd003604341aa812b0c0604f42fc803f071e0e44af783b10a5e14b40898705188601cc2b183ff022a1eb4b3680a30d7609ec4bd8979125625f411b8980822b17e43018043012203f400d810d06aa04ac01f838f0a5a1c1429795ef0146260a01fc043012203f400d810d06aa04ac37185090c0617e422083292b9a12ec38480c7007e028c29384cd022a1d440da81a5156906d609f813d06a2185c0c381ad036a0e8c14741b5800217fc2ca868f0d2a08d4335855100fd04560218441065217e4301872f012203f400d810d06aa04ac25d8709018e0a5401f80a3099a149cae686e30a1204fc2ff813d0eca158c1e7811505360d4406e8617275a061c0d68903036a2adc4fa957107462954b198694836b185c09e86190c3e282450686952ae258cc4f7411580ba2bd455a8a9b161e0b740da80dd0fd61fc497b87c3022a12bc0398a4b129a11bc0058bf2822b2ad456d811508c2168c21f41b5827e04f42fc8293052e29ac50580bb2c66087c0d580070c2e18d4a5d81b4852b0b3417782eb0179069609e812f2ee202f2097c10d05fa02ec169811714d60834049802f22ae2532051c0430bf2180c04880fd003604341aa812b09761c2406386e30a1204f4b3686bb0db61d4459c8b0115d215bc57a859b0916028a01fc0430bf2180c04880fd003604341aa812b09761c2406386e30a1204f44bd803f0a4e59b44bc86bb0db61d444be859b091615bc051c4e309722264452403f8652031c4c187ad12f6573408683550a1217e4299896f09961334097821f003e061c01f81a5014621d431a82d3052a25d497489670b4603044c286270b022552097c96f130604fc09e85f9004618ec4ae861f213a095447484cf12ce099c1fd80bb263258cc16a82f7040a1a5409744cf827a3ac4126839b2455028e4b78007003e061c039861712ea1184051421f827e04f42fc933f035a08cc31a412f9306258c4b7895512ba26044b5821f025e11b41829316897714c437c80d48883010c04880fd003604341aa812b0c0604f42fc870b2672031c29487192cd910f64aa895f006224aa1ffc133026224aa196c001045a088c03f427b8036043407e83550d1e133406941b581b60d443f68b0f136e24442c087748257049c07380d4824f04fcbbf40fd8086180c2ff85b50b8203f43ae831b024d03b609f91351bca492a048c0910692006c021810d0dde03f407683548123095c1a4801b0086043437780fd06aa0cb429984cb0121028648d893312e22572048c04306921bbc07e801b021a0d546e7810d00860d2437780fd068609ec30185ff0122158caea409180860d2406a829d04ae0244050801b065a4bac14f85f90c76008c1c7834f285a06d434a812b12360ffc41f80b31d490cb602183490dde03f406a829d003604341aa8527018508de2b78471222104ae2fc863b004604f44ae89ef13ea0a3c499800b1d6102863018b24812304ac050809082570d2400d8043021a0cb43c586ef0e4603f41aa40918036095c1a780910d2e17e431d8043021a17041aa85270ab102461a483430086043430185ff01221e2c19686ef0eca09ec9ad4091814208dc12b95630d7604f41a4834f03ce180c2fc86df087a0e442208023092612b47828257050e12ec26780910e2a2bcc5598ad913022404007846110f604aa267c50f0a322ab225dc5f907222bd455a8983022a003c74b409189762a9c52e8a212172050c04844bb850e1c5448088e710f60d3c1a1813f08c6585c1028a3b148a258c007812a8927095c143895d13fa27ac5058a09051e118c10d851d0821110600d85272a6110f600d8043021a16fc391835487ff558c09f84cf1cbe124a10fc98112be19544c241b580e658fa0cbc2ff13f103f630185ff0b6a17043b340a1853e035200dc10d0002006c050847708fa121424080fd043e06d41a48257065a065c3c580570a2e00dc1ff82a501790ffe00f85f92c6e04fc09e82cb0b86246c13bce15297e384a0dac0a1090a120410f801f04ee03f423e800108ee006c2fc9637267e10f41ff82b900ae06d428b85c3214600dc71043ff887a028423e85ff000211dc1f3801b0bb6043430183fe887b087c07e85ff0036010c301843d0ebe0c6c1fd97b1017910f6086878b1b724a7a10fc0a104ee03f424284770bb6010c086813f0002087c21e878b068208145b4443d8142121423b801b0406010a10fc0a10bfe000423e847707ce) (q (ReplayFast.packedGroup 6 0x17e400d809b0a4216ec29285230a3e043408a8d97012e18d40c380ef854a03ba04bc031022a025c00d85bb013614940868d970bce147c09e86950d26069c069966c822b00c4039801b013614842dd85e725221494291851f008602ec11a869504f6030a05dc6030bf21c1c1c6813f027a18d408a409b806201cc021801b0b76043400085ff06aa120c23f84850136026401f836f07ce02ec09c825701be079409182d283cb006c08686030bfe1df43af875d05d61ddc2b141398c0604fc09e85f90c6a1c1c08ac1ad0552283c4f88a0b051e1b9c93640bb8bfe00040188073003616ec086835508fe0f9c241836f007e026404a809b090a180c09f813d0bf20ca4b2e972f0c6a06b406484fd0ac602ec05e96450eca0bdc16985d10cee1e2c35d82a90925036e4b2976e817700c400d85bb021a0d54241847f06de180c08b82f501860bf436e84d48063006c06480308123222420040899272544c5344031803616ec30185ff027a00c408a80bb01122d74b2281388113024409f801f027a045413d81ad014200c417a82470086180c00085f901120d0c1a2832904ce1c1c069851708d6015ca7980db13e20a3c6c240db907e12b41364089812204fc00f813d022a09ec0d680a100620bd41238043003616ec08686030bfe17e410187072c8a045c094875f005e017411b83550a12022441f829303ca1a3a044c0a112ba27d449980db08de4e3c0444237805e4d0409f801f027a06b40508289052e0a4c4fa834d046d0a5e000847d0572015a149c13f003e04f40d680a1025e12b4328826c8407024409f801f027a045413d81ad0142080c21c9341003616ec0868355051204fc09e81ad008627d44ff834d046e11f44fc83611d290a2609f813d035a17e441f8e8513ea0a3ca688e6284f717e4bba978284db04f473b8e591d5a59a47214237827e04f40d6895d13e2282c147829b04ee39a2101c01b0b7613c43d341e580020ae43358056825f007c101891b095a361473641158062045417e8091003616ec0868603000217fc095979f0186172409783290ece556402984070ef211ac02b412f803616ec08a803105fa5e7c06185c90a3e04ac048810d0c0617fc097878b00a653e43b384d509fa5cba097c01b0b76045401880c30b920244094803f0a3e04ac00f8043027e000409e86bb0ef2132436985070dc604bc0d681732dfa01fa097c0c3003e17e4158863b03ca246c41f812f12d225ac11c8966825f241c55a851b025d07964ae8b3b14150456048801b0b76180c2ff80c3022a1b740958139846e1d7a095c31b0529045600d85bb021a147c1aa86030bfe014c3ae876506520a52029c51f025500c605e80010062014c02a810d027219c408a93f88273006c30185ff2c8a1d7c3b295cd0272410405f4139827a1064239832d2d0100c6048801b0b76043430185ff017a591409c95810a3e0d54018876502571284aac8ba309a900c600d85bb021a04f405e81392b02147c1aa8091003e09ec01880430bf22d7417b8db90c76099c328834302520794101891b095a39e409581c51cb1079600084770b2a01fa09cc0bd022a006c2dd8031037a09ac05e96450122007c13d80430c0600042ff875f0eca0ca409c965d0db64104aac81a588ee11f41f341398bf218e40d286f72ddd037e09f813d0bf2095c29181390e5900c60f280310122007c021801b0b7604342fc8a15143224d4370828d0a3611bc06f80bd04f627ac10e95810f82147c01b835508fa069431c8c4681bf007c06f89eb04f602f206fc651126a2864237851b051a1b8400d810d043a56043e080df0a3e00dc3f8835511ce11f49ae8a2c84d7006c08685ff0ef2034c99286750a3e5f020f2c1e5017900c6048801f07fe010c3028603027e04f42fc872f12d225bc49589550062257c0f4865103ca259c14482e104da2c8c46083490efe25ac0d48985060625743d588db043a09aa136c20d0456088c117895d14a223b44c041e5827a07a400d85bb021a000417986ef03ca0d14b198223045e04a4069962f0a1601fc26686c4806325bc495846f12aa007c1ff8031017a09ec4ae891b051609b213dc10d027e04f4152821f035258cc36b958084db35fc136427784de1fca136c13f05ca0864018808f1c2a09b470b4203827e007c09e85f90c6a06b44f889f512ba24cc1478a09266a23ac9d6942e834b04fc00f813d0bf218d40d681e9034a27d44ae89eb12660a3c4c7800b006238720d2c13d03d217e431a801f027e246c782883f025610f42568e691cee3ab40e58a2f143228b450a846d04de553a095c13f027a09da048c091003604ac06480bc81230694048812b0036032408686030bfe030c08b91f529250696048812b003603242ff8001021a2ea42dd852106aa11ec1f380bd2ab24a52048c12b003603242ff8001021a2ea42dd852106aa11ec1f3860300aa015c17c80910dde030caac87668123000400d85bb021a14841aa847b00ae06940ed805505f2024409580c91752010c19482d3056204a40b9807e834b000400d85bb021a14841aa847b00ae015417c8ba9027a0692048c5ff0002043400d8ba90b7614841aa847b07ce120409e809100aa015c17c8203034b11ac0d281e68407095c00d85bb021a180c2ff850b1b8e51f4863831b09fa5ae2048c01b0bfe00040868ba90b76) (ReplayFast.packedGroup 6 0x80e81281e58162473208fd5ff0d4209343649416822b00c409f800100fa081c060c1112c45026e018813f027a026c11581ab053e568a04dc09b27a2024a04dc05505f60ae4019802f027a24cc06082230136079a060ca0908e2088401889bf0e5e27b402f808b0fbe247440180c10ea61d444f98a050b42040c08f40c18236283a04dc055057228244998031137e00cc017801b021a04fc00086510ef2026c4f68383040e0d0c02e807d0e5a544c5d4828e81372824499805f0ad50156019802f0062043409f8001027a1cbc0958355013611f4b4184770902015403e82f903ce1944343820701820d0c29c95e301260b344df893313da28344fc89f30426017c16e85ce8183026c0198001021a04ac1aa847d00aa0be408a813f006211dc03e813d2d06079c10386870ca200bc39780c10356578c04989bf126627b450689f913de084c02f82e30b9d06160578e2a822b04340958355027a00cc000847d2d06079c34385ff08ee0f9c00d860304ae110c39686f701a655643ae409b821a04ac1aa80330062006c301813f000217fc08a846b013604cc239807d0bd60614b2e8a7e830b04fc09e8543008608ac29c81aa813700cc095811508d604341aa845d005e00c400d8001027a1cbc02a82f903ce08341a7822b044604e4b2e80c1013504e630185ff2f621d7a04dc1e5000201ec30195630dba026c0c2821702722b2452c861b0405085e23289e1160e252c5348b09025a0c4414c808b05c6590a09cc6030dba04e45368a6b0ca6186c7de41398406186c4a68139161d080e09e8f951ee609347e04185946a29245268937027228fa04dc6030dba0614ab1810d00862ea404d41e5937e24cc4f68a0d13f228244f7805f02730b8c32985ce822b17fc210867281b7045400d4033806604f40f486710266006c06d81e522fa58e409c41e581b600cc09e81e90ce204cc09580310036043430180010bfe085c23981e507ba1d743b2831d0f4e0e0c03d820281b74c7c06d4217827e0004018807d040e00cc09e81e90ce204cc337801b0bf218e402182570a461cb406986d701b504ce00d85210265080e239845903eb13b41aa41e5a522109206dc13d03d200cc338812b01b620ac019412b8036180c2ff85af213d036e0958033027a07a4338810d06aa101406d82af1181036e00d86030bfe036c3b24139827a07a40198671021a180c2ff822d08fe23043ce83548267006c08686030bfe11ec6c9909f06a904ae00d851f018900ce09e81e90062006c08686030bfe00cc15c822f1e5a2304455834105e61e743b2875f070604ac24283550a4a3144067412b8bfe180c3af87650f3a00c400d810d000201ec09583e703ea0d5422c84ed0f4d04ae06d801a806704f40f4801b0c0a180c2ff85f90ce60bec5918345006616bc2dc82cd0ecd04460c289d51286017c52040338c0618142fc813d03d217fc33982fb16460d3c285801b021a00cc083c3550b920376292966c806704f40f4850b0c0618142fc85ff0ce60bec591963304560d3c106834500624ecc00081e500f61944086845d2ebe045c06e81070066044409581331262252c49c812d060e1ebc101413380620614328801b021a04cc09c830700be264c51a8a4914820b841488ba91a9a187451d41398062006c39789e1138a1ebc05e83730196271a095c139026604ac4f089c3138a1ebc182820385220b5c9818680827324c407a892e825703d43894111939224f402f8a38806704f40f485ff0ce60bec0868117068a5d7c0f2811102563af47b88f6f0582266c49e8033151904ae09e9633027e085c7158e291c6e0b043fe4111827e04f47aa8e2302ea3d4a083c9bf126627b44fc8a0913de27cc4c7805f05ae03d42bf80332aa503762f38031000201ec00d810d00420ebc5d483c10e5a03744df893313fa27cc4c7806101ea3d9206ec5ff00020f9c018807b003603743a887a70e06041c75b800100f6026c0c281011ec903762ff801b0c061d9c06dd5590189026e09f813d14ba145486890e8812704fc09e83368123096471840438bf218e4010813f027a010c25690df21d1010e2fc8639000201ec4df893313da0a3c4ec4031813600c400d80910086024c2ff8001021a16ec04b847f07ce556406495808087026c048809304ea00c4021801b0b76043430180010bfe04f406d8355090611fc242809f06de0f9cae6955901921d7c05d8b5d0185036e00d85210a4a148c2f3809b0122024c13a80310b76043430180010bfe17e409495cd09d60d0c1a2875f0ac602ac1f3818724ea18d204dc8750061025e1aa85250152029c1188d968127024400d85bb0c0617fc09495cd06361d9a048c01b008600c403980710136025c09c85250a425554049812b0ea61d4401783290a421494291851f0a12043409f813d017e030c088804d009609ec16981ad050e09742788db90ca2080c06d80dd046e1fb455a8ae901222b2206dca5101b508de3d6813101ba1fb49d688890512003c30f82371b0a29da144ca731512286445d830305b20cfa11bc401001e187c6c28a7a8407282c4fa89fd12ba27e45028c8d08ce1674489412b8272006c2dd809b09d6149428f803100e6043430180010bfe02fc095804d0bfa1d920f2c13d05f617420d3c77f0ba104e600d809b021a149428f9580822b149428f80c2812f)))) (q (q (ReplayFast.packedGroup 6 0x37401b810d17520dbc2db8603027e17fc05e80c50a4a13541aa84a108ee19dc05d87650ece1e2c1938330817704fc18c8331059900de06e810d0036005408185b7006600c405d85ff08f211dc02880370cee06d206ec103021a006c00a8ba9006617fc06e80ef022a087c99f90c702f20d141a581390cee1e2a0d4c13f027a089485e81a8843b426c0fc908a842f07440e291868267270402f893481df0374086801b002a2ea42fc813d01de047e23c94d681df16dc5d483550a3e149400f82312b8e59ac07787b481bb006c00a85b7021a2ea42fc811501ba148c396835508ee18e206ec13d021a006c00a811501ba040c5d48033006217fc2fc863b023e04bc09982fd0cf250f40214133821a045a097c103002a00cc0868603027e17fcac882050cee0d043c5833a823f04341a5811681bb16dc23c83550a3e037208ac10d0692045a081c031003600542db810d08e602ea00ac0330062006c0868603027e00042ff8015040e074c03e834106320cec02c878b017603c6242979081bf59440444055827a3dda027c13d1ee202247f48a34802b000401880830036043409e85f9009e016400a8055022212141e4823501820d5434a851f0a461494b35863a80ab00540278059000200c404180330036043409e85f900aa3dc40448f591f0228444e18a390206071c0e28a471f2e3afca1681192ab2158c1c68481175d005600a80df000200c40418f9881bf005402ac0010062020cb2f4015809e0164018801b021a17e408880c101be005412b8523218e1cb4195863904620b4a00ac031003600cc027810d00b2044406080df00aa17e431a813f027a00540d640558bf218d4025810f00aa014c1f280ce81bf17e4086801b009e0164018811101820e3400080830c0617fc09e834106960d2406f82f70eca1d7cb2e86350f6a043c078847f16c61494b1f40f1800217fc1f395090231037e1a4834b0bf2043400d804f00b200c408880c1009600cc02980f10a46037c3968639002b005406740f186920d2c09e85f90c6a1ed4087805481831484241835480b3006c30185ff0b5e5dea02ac13f00aa09cc8c14055827a28e47f482392151013e00080310106006c2ff804f00aa0fac05b8b6308fe030202ac04f0bf201541c680010062020c00d810d0232597c025811108fe016409580bb86aa02de29280ce80b3000404185f9071a0464b2f82f1059a0d0c1fd823b00a728d452e80651389013e02a80010062020c019801b021a17fc1f38053016e1e2c33b80bb00b25e6c02740bb8bfe04343c58677059a0d0c1fd834500020dbc041811700ae5e4c24294e10a3e135427b85c8816f0004018808300aa17fc1f385f9071a014c166834307f60c741a2836f0066006c0868603025619e43ae85632ab202dc08b80c300ae14941aa8485013e037c05d40b786de00042fc8059036a033c27e80370daa51f4bcd8639021e0bb2029c033000217fc1a0834b06920bc417582ef0cf201640da803701525e6c05280c5006617fc33c801b021a180c09e80530eba0a5486380150596043c933923f0bd243a202ac033006202dc1a582f105de04cc02a40b78036148408682cd06860d141fd80f1016e0dac8ff84f709a902de018803300aa02dc06740f1800200c40418033021a0314061811701e2015c241933081e3000401880830036180c0268d930222129cb3b40558002020c02c9347009f044401b8ec6806700c400d810d0c0600042ff8055045a00cc5d4852109060d542d785b902561d9c17d82cd261e0c6404180ab002e033a025c9c714f2019451b4033806200cc08a802301e2047c0c3403380660154025804f022a027c078812f0036043429287b706aa04ac15c810f2a1504be00d810d04ae148cbda957a81e300cc02a8115013e012c00d810d027a17e407886390c6a00542918355073a04aa08cd5d101122902078c03300aa045400d809f021a0ae409583550096147c07841158066015408a8deb012a012c00d86030bfe04f41c1834308d60c64193833b0ef21d9c98c9041018904560198055045a00c400d84d70bf204bc1e480ab0232045431c8479041a024c4f6420d8126058e4fe8065137d04be0198055009600c400d810d0002014404185b706aa147caa84119809e0dbc11681bd027e04f42fc80ab08f20e3404d4115827e04f42fc81ad0232095c31a409b9c6a3ddc7be8fa51f5a05d40a3942928910156018801b0bf201542f385230a4a148400f809b022a18ec08c811f853e033a08ac1f1027e04f40d6899f0085026e00d80550a42149400f85e70a46147c2848033005e04fc09e85f9013608ac0d6811917b618d41a182b90d2616545268651126e28ec5218963146a002c3c0409b8c0604fc2fc863b0136088c1c182070d2a11ac18f832700ba1944383812e821f12b4147409b814224dc51d8a4b12c627b410e846f05321f02044c163021d015600d80550572026c2fc810d022a2ea431a813d05f618e411581e70ef230bc12b90c71026194401985b706aa371c5ae870d02de10bc30b802f037a00c426b8603027e17fc08f805d00a237f422280891cda07c4b9887670a6a0834797821725be46ca10bc24d047246349729248841b04f4869909b215a08e4972411f8ed200c400d810d027e00042ff813d040e0cac3ab912104163504101811f2ac1) (q (ReplayFast.packedGroup 6 0x401881f10096020c021805500320054019801b09ae17e42ed826b009e11f423d847f0c720084049807b13d5013e02a813f000217fc09e85f907ce017c02b809f09060e341b78fc31f0e071c04d404b808607c400a80330062006c08680010b6e0d54135805108f211cc02b808900be3634b3a404380ba0054019801b021a04fc00085ff008607e402585b70b5e16e48909491223e037c89784ff09e603b40ad91248097010c0fc808b002a00cc018810d027e0d54135912f038e2704099806508f22882021c08b00ba07c400c8015006600c4086800100860d54135804b08f211cc02b8133042e06d2025d76f011607c42fc811102c6120c24281770c72460a021d76f011607c400a80330062006c2db85af0b720164a48816302b205d40258e79008627040328a208087044402e8217036a050c029809d207d006600a80330062006c26b810d000217fc2fc872f02de010c0f8804f0bb616642db85af0b720164041912129220acc5cb9745011e044411880ab00320e3406f9171230e459421b8ad91442195c95d40df811604fc0fc912f223e44640e384371441023e5cb8089027e01547e18f871efa36540e381f703e606e4519882704920512027c04303e200c4086800106aa0144044804f1b1a59d40008d8d011204fc04780dd816645ea047c0b32249022e09f813d0439013e018804303e204341aa8051002a00cc1358001027a013c23c847300ae017c09982e7042e43ac0e5909a80bf07c402f404f8062010c0f8810d06aa014400a803304d6006c000804f018211ec088805700bf01547e18fb50bd206d2027c04f0062010c0f8810d06aa014400a803304d617e41c680dd00be036c32b808f03e20444032847f13a1017e0188033002a010c086835504d6013c06e81f1027e017c088847f157a195c8c381f9225d017e0188033002a010c086835504d6013c06e81f100a2017c23f8abd0cae3f0a02fc031008607c4086835500a217e41c6801b002a00cc135804f2a4e085433e845d090e250c213802f01161f9c475805f01be085430b868281bf2a9c30185391f7e186456d84fd12e5017e09f813d00bd03762fc838d03e201444e08a19144201947da8fc31f5a037423f893501be549c7d240df87360e6419c40dd86de28741f98fa4809f00c402181f1021a0d540288015006609ac000804f01ba037c9b48477090a0dbc088805700aa01ec2a28a1c81bf07c4028800113c228b456380df08f2015c07e894a81bf2b64032808e81bb07c4028842b08fa11fc5168111011f01ec02a404f802a00cc135810d06aa010c018801b027e00042ff813d0bf23634890804f08fa1b1423d847f071a017e2838beb29ae06b2027c1f100a2043400085ff07ce2ea423c847706de015c4f0894b158e017c2a24043802a00cc018801b021a00042ff8043009e3634890855f06aa09ac04781a51491023e0868355000217fc8908a11011e29043628479147e24dc02b86570ee1023e33e810d06aa270c09f80010bfe04f42fc842f07ce11ec23f838d126e04442838beb035a001c00f8f0701961f7c51b88032871013e0188043138600cc508801500361cbc02785db0b3216dc2d785b91482524452783152e8a292410d84630f2a24943e188e70d06185c047956f0cae28fa047c13f027a06b400380370256176c00a877b005e023c49b823103560d0c06e404f8066010c5088015006204342fc835504d60144027848308fe121423c8a3f149229041c6865701b7036c91684372481036e09e807b1ee9013e0288a11027a013c215811101773ddc03dcfc3038e3e1a027c9371422000402b80fd147d010e018810d027e000410382250352081418c805906aa5ee404c94d6806f04ac1788058802b006c00a80372bd203bc1a182a10176010c077834f06860054150829f0692006c6178033021a17fc2fc878b009e01ec33b86950c760374060407b827e081401980310036043400085ff00f6020cbc980dd1b2d01ee0868ba90b6e008cb1f80ad082636ec228404f81de0d24086878b00860d3c09f8343040a0054150829f003600dc61780330062007406f866b2ac6013c2db80db06a9013e000807b027a0444049804f1eee3f2c12689ee81bf03bc1a78343002a0a7c0218349003630bc019810d0bfe17e433b86950c7614841aa80dd859a0162021c0ef069e04fc1a18205002a0a8414f8349006e006c6178033006204342ff813d20a60b2c02880dd0f1603c40218677090211dc0508111012638944f780df13d9010e335847b0085037607783430036005415095e901b903be00d80152bd200dc61780330062043409f80ef068a0d2c1428503019613c41aa81070f1602ea083c345027e17fc09e868b01e219dc23d8543003e11cc0d681d3008503be00a80330036043430185ff027a17e407782d3062e01643af87670f16041c097811502720e3423984770ced04e66c984810ced04be00d813d0942032cb3641158bce0a0428341038b5a0482077c015006e006c065929f002a0d0400d80cb01bb00dc05dc139017900de00d8603027e17fc09e9633053a5c2481f82670e060bdc3af4015806e043400d80150b6e00cc000810300ae11e41aa85250062033a03ac13f00ea081a01bc10d003600545d4813f027a00dc05d9633025e0814bba97068177006c01980150206) (ReplayFast.packedGroup 6 0x474c2a791ba825f152c2a691c682571a7c35491ee82371a8435392328233191c3249200822b18ecba48634821f15541aa4107806e06840ce82d281df014c1b580ee82070a0c06b40fd8b0657bc61f40f787325064429837e81e312c41ea40ef8bb6113a076c1312761037ebd480d281b70a341a940c1899a5e2a05dc69b278102de105811881571824bdb40a78282437a051c6472d85028632290e2813b41bc73140318062055204dc5db0229025617482de8123190cb6a408f8c861982045c315020501ee357970480eb1a9c94040658d5a4982030c52921d9017e294931080b311d445640558b625e9a029c52723fd013e306959e8097190c9f5403f8e2e1abc36d82f72e1d00de13087832c2100cea7c841f03c21794b019369264200c60a8939d06de1ecc9b4867a8037071c40a882d028e052c0dc956b052208441268251060a215a00bc60b13f500562918354801f120c0534007800e00c400a86030036005c291851f0dbe00cc2ec826b0a42179c292872300324c5410f80a1001d006603a801e801f091c13d821f0031001e01880150036005c29180330bb209ac29085e725221494284810d000217fc01b8a111496258c51d829b000e28fc211842d07ba00bc9ec893708de0864a9b40078036005c28f8037148615dc2908a3b06c214944b1852314960a6c00a86bb0e460afc003800f043e27b201bc031002a180c00d80170a46147c29286df0066176413585210bf200dc152821f003e061c1189496806f006c00b84ef0036005c29185210bf218ec29280150066176413585090bce1aec347810f006e27ac4fa8a0b12ba2824107829b08da104201bc0170bce176400d85230a4217e431d8015006609ac3478525021a365c94882a88063005400d80170a4600cc2ec826b0a42179c9488525006204342fc838d007e012c01b863b1b2e08342fc863b1422292c4b18a3b082e27b201bc01b006200cc00b80150bb209ac29186030a3e1b7c01b85210bce04fc09e85f9054a08c40d597450c69012e00d8017006200cc00a85d904d6148c301851f0dbe1b6c3be8037007e01749438761016d00fe00d80310066005c00a85d904d6148c301851f0dbe1b6c3b480370a4217e42f38525007e010eba38634807f091c94884d7021a00fc6cb82a5030d00fe2fc838d027e000409e81ad007e020c0f895c308ca043c0218ead225640c48734043827e04f40d685f9071a010c4f58a191446257c12a88e906c2003cbb2975c808704f42fc838d027e010c8628e592112425c85d81c903820e6c4e68aa712de20842d5948e8087071cbb790311ced00fe09f813d035a0f24027810f1f0a3ef40e38f72806f14842fc838d0bb2179c94885250a4604fc000813d00fa007c13d81ad014200dc088804f1c6638a40e38e24806f04fc09e85210a4609ec0d682470bce0066ae1810f04da3a1200bc015006600c400d84d7000217fc09e85f9003200dc02a8017007e0f9c9928043090a03dc2408057071a0dbc02c8eeb0096014c8b797cb0c6610dc4fe4053957a27440308940809704f477585ff00020f9c02981d10396012c849405993822884030893480a717fc00083e7027a3bac77297cb086e2af2021c015006600fc992801700aa00dc02e8031021a0d5402c804320460442021c13f00a500fe00b8055006e017400c80150062006c086813f000217fc2fc847d16c60d5489085b902560164a4886010d1e00fc1e48053022100fe9ff83bf0da618ea00bc055006e01740218019006600c400d810d027e1cbc01f83550b72081c4f689c3148229240888a4f1e0a118c08d892511ce23143418a3b0c2e186c0498a4b002e095cabd86ff169500fe02a85db007d015601b805d0086006400a80330036043409f8001175216dc1aa826b08f211dc23980570042081c4f68a11147e292449b8657006a18ca025c6412ef900de0218019002a00cc00d810d006e2ea42db835504d617e423b863908f2008409f804b040e27b45248a3b0c3a0242025c47306de17e423b863908f2008408684451bfa012c4f585d51431012e2fc86390042000402b813d1dd601540258a0913ea24cc4fc871b073e00d4a89404b86de18cc8b7804a80ab0dbc2fc86390042000402b81970096028c32b894a80970dbc12940378086005401980310036000401b803f0b5e16e402c94910096020c18c81d2809704fc09e82070176284201fc0430032005401980310036043409f80010bf20d54135803f08f611fc010863900fa024c10389ec807f00042fc804b00fa5ee401f8099012a18e402a809313d501562ff800107ce17e431c836f00aa024c4fc40558bf218e402a82ff0cae3b9455983fd04a901568b78f44809717fc00083e7021a04fc2fc82071422290451f8a490cae036ca4d838d075e030402540378086006400a80330062043409f80010bfe00dc1aa826b090a03dc240847d00fa0dbc1f38207009500de00a801b0bb616bc2dc8059006e524453a869280a70c64ab4404f827e04f44f58a190122096419a404b8002015c4f68a11147e028c49b4043800200c40f8804b0106010c00a8033003604342ff8055009e0d542d785b902564484a4880531f6a3f0c7c381c714421c4450e40538ed20054a488001006207c4041810d07da108c63f8b9700aa02247e18f871f6e071c3568f3e809f))) (q (ReplayFast.packedGroup 6 0x2ea42b384a70956147c1aa847308f20dbc0a2919b06f60e6ca6b8e80828b017c0868603000e04b4a588ba90b6e159c253851f06aa11cc1b7847708f212ac26b842f05fa0814168832b070221bc43992b12536220c4859003203258341eb89cb254e05141fa893d15324bb4a89412d85fa001c1688569035a0c9c00382fd035a0c6c02f842f040a407c19e92c280bf0bf4102800705a20c6402f8569035a0c6c0968ad7086210d41938d9b1b32407c19e88cb0be24b1c3de889510ee0fd4151848f06fd0a8e1bb8823093d06b6003856905a24074151812f152904b617e800705a204342fc831b152a0b5c1c683910a4239c409f813d075e0eb40d682cf107e281202fc31905fa081400382d10c0617e402f8307094e04b4186832b06222a3c54a854f07a2406c54687fb00a60e32188c6030952129c28f8007021a17e416b83110ff6375c1c6432b85fa001c168813f1fe20aecbb743118c0612a4253851f09560bf4003810d027e04f42fc82d701d21fec1c6817706aa0e4c1d79511035a1d14502430d8c0654748d5430993964512096c05f025a0a8c8a482fd000e0b4415d902485470bf480e82c72281051617e82050e8a17c4a05887707020f44082901c825b180c02f84a709560c6417e8205000e0b445478a95025a0512102c6470c8a45020a2c1450b3a0bf4465929728165444486929b08be0f442b883970e8e37748a0885f25da2242096c00705a22a5430184a7095612a426b82fd00021a7439e873715422a740fd956d0b7217242e68a7108ba0c349be8397025a4f6c8e1412d825a167421b853b0a9e366c9d1414585fa04fc87f80b78a9e3fc202fc48906320c4417e800705a2043429a85670b6616d42d785db0bb21fec47784ab00be40748a091ab0c8e0b1c5478a9306ee5444544869d0d460f0c8e1807b2389017e255859906320bf400382d10c8a017c57d8a9315a6276c3d4873f06120b5c39a812d086e10c457b80b70da62bd4a05951107e214649d040e985fa4514163902080bf0bf432284ab0b32176c18c8311000e0b4430180010bf203a4371870504ae0a8c02f8b61028a0cac3d582050b9a2a2409683770a1a137c45395f525690cae00382d1153a2adc1bb82d685470bf43228319000e0b4403d80b7028a0a8c54e8b1305ae1cfc19542a3800e0b4417e8145063219141028aa10e620cac8d9420585fa001c16b8739065505165478adf0e6a2b7205bc007021a04fc000878706820d2c1028083016d03a625582fd000e0b440748145151e2b7c39a86ed0dca2b7453c8adb054601820a2c2fd0d46191418c832b1bb2376c3de951107de0fc40a2432b86ee5442074c13f01d2442a18cc31123450b3e09f813d035a0b3c5024317821a4d049ce8521231104ee003813d02764232188c2fd000e0b44188831706324094193c2bb063b02c48a1431b8a92153c80f43198c0657aa18bc2fd000e0b44301901d22820b1c54a95eb025d0c4600386032bd615a2183c2fd000e0b4409e8fd9211a0aec85242ff863e074a17ec00723d50bee1fb81cb0c82051c40a93ef0faa22149fd42f7838a1ee2111c4b10d95079e11182050682079a179c09125a24dba178c2fd2f3d0bbe35b97190ab6129a16cc64d2f2d04ce2228132852f0b6414b41af805206ba152c4c1021e0d5415284a885b312f41d3836c852f0bbc5d282d908920a5a177c2af0bf612941b783a505ce12a2171c2e32bcd0bb616f84c70b0a16c49a742eb8b0a162c251407180e237e2173c4bd021d0b96aad82e38be65d4216bc2d7227e5afc80342d785c60b5c16391b885c7406c161904c85bf131c25142d7858a0b048b542af89e6139c15782d709e6139c157952b27390b665d2810f07c50b5e1d2836e859b08ac9dd42cb86aa1304a1d42bf838e1ee215ccdbd03aa52d20fac4ff03e90ac615784c1147a1c741b742af88125ef2154c64d081e10145b19120815b02b43f48c2b069e50fa152c5af0b6e0f8a14cc02b2f5d0a5e9db8354851f10541474295ada2042a149c3ed01410a4626280d2851f0ee41b742898d720d545d6911c850f547427d85f50721065eabc84fd0956594c5154161910e065a08ec64903f205841388347103a0b6440f8307110a58341eb85a10ae20474405880501665d0207ec613094a03f4254412b8d5a04aa13dc1f1253909261fe824884e70ff41394275a39602bc82c4273aa760d92136d40d2b7109ae32181cb2d39043e2ad810e84cf103c202835484c35a8412ec25d058e0b0c80c425da64e401212cc0af22850956b58836484a702bc78b4249a5ce35f211dd13d047302bc802423781663f6211ad711093d037606e852a845f062c0c682d2845b071440b93dc801b20b441387d510d637a401d8365001a051a113c5f30c7a1c14b0a9424843f1ac43be86dc843b08ac9cf421b89ba4d5a10cd60f0a4e0d5210bc6a30c8a233a108c18111a9083e0bb81f925990836a14946283ef1a743239424825310bca61402381c6535c011823100d606ac1a18128839312ac9be406d804600740368227268d0706323826f05860d1a0dac4d728a90696263945c80cf19149374039838a021ca4c81f9101e20543ec87d50072019a0cbc86d2659061e0e8976882f314945b141638a46056e23f8b62828b168c1bb850d09c104e69678270826711341aa412f825e) (q (ReplayFast.packedGroup 6 0x5e140038f3480330064044804d025a0434003801903e2014c2b2805f00aa373c0994055809a04b40868007003207c4029856500be17fc00083e700fe11fc07a405380025992026c01903e204b402f8007021a00042d78565009a0f74029807f09d6056a029c0890031013602f812d021a001c2d78565003203a42ff829901110066096805f000e0b4400085ff027a013400c85af00a60f9c02a85230552379c08a4055809a001c168812d0032000402f85ff00a60f9c6c98a890b5e04f454d805505522d8c6f3847d0a8607a454c8a170c3204448544055825a006408680070b5e13ac2b24053800e0b44026812d003204342d7856509422a44301802509ae28e402f813f085e0154b6c8ba901d62a345508a8906aa0bbc1b084e70a4643ec8cc91a71a562a6a00cc00705a2013451c812d00be0434301801900a616c407585652bb20d52029c12d0032017c00085ff07ce014c296847b021e080a08ac1e9142e044484694a52155044604b914703a23c0a04bc1c7038a3c7a029c04d000e0b44547800100be17fc1f38a93025a00640f782fd0c062a241bb901b227e5534416886b00a6129405891ac80a70fb4255852901620da48d691990806043a00cc00705a2013451c812d003216ccb244019800e0b440268a93147204b402f82fd021a180c2fc87050cfe40a48a6954d105220b4944886b00a616c4075856506aa12941738cf112ae57bc8d38a8900325d3c8db4053827e442c09e90b1152600042ff85f907ce0e4454783ed236e0ddc0ae952115120d940ba91db234e3a341b593fe809b025c088804d025a000402f85ff07ce014c2da81d3063e035a026c0070222000402f85ff07ce013409d82fd027e04f452781150e821cfc39a8a4d18462d745088a3502864b348834111812e0134096805f05fa001c08686030b6201542b284a50222293c39a8a4d022a14a436983550f0a11dc16c4115812e291402682fd0c0617e4382866320520b1c8a64111800e04b402f85b1021a159407580f59b9e0d5204bc12d00be0bf4003810d0c0616bc2b284a1004a097404b8055175206b407580e989d60d5200cc5f90c7600640d4409785fa180c096810d000e16bc2b284a1004a0974026813b00be00042ff85f907ce364c1c682d7012e293c51d8735073229340748c23142203d429182671bce061c7d140f58bf218d43358114812f001c2fc812d0002017c2ff83e71b260e3416b83ed05fa180c08685af0aca1284012825d09ae574c086812d0b5e017c09d82fd0c06001c2b284a1004a097400085ff07ce364c04b83550a460bbc2fc83ed027e03a431a863b0cfa05bc07a84131f4618fc40881c721ee5bec96640f5821a04b42d78179000e15942509580812f001c2fc838d05ae00042ff83e7027e04f42f38407080a11f423f8145106e07a47d18399073607445168935040e017419c404d827604b402f82fd000e043430180010bfe17e42d9856502f61284012825d04320f9c6c9838d05ae01343d182ef09d21bdc0a28543073203a2026c00100be17fc096817b05fa180c08680070b661594250802504ba08641f381fb12ee270c0b190031f0203d4088899308fe013404b416385fa180c096810d000e16cc2b2817b0942009412e85f90432000402f85ff07ce364c1c682d714760e6c0fd897714860b1c15b8f59022211fc04b8163009a05e4525899311ee258a10cc10d000e16cc2b284a100aa5b645d481ad947e290c1b08a3a82f704b408680070b66159402f82fd0c0604fc00085ff0bf21294baa82d700a60f9c21796d9059e06b41b78a3b02f609741cc8647058e40847f880d112ae0d5423b87a11b922fac9fe869d204d06b600085ff08ea08620bdd003000e000402f85ff025a16cc02983e72db20b3c07f89c280a7001c2fc812d021a159430184a52eaa0b5c09d805f027a0f740298dcf04ce379c0a28fa3106e07a40e88f50828b001c09e82671bce3e8c41b81e9297904b602f82fd000e0b4409f80010bfe0fa409681ad02f605141838a9515e204ec15d82c7228643dc35484dd229a0a8c0038603027a17e458287050e161d0439a82691606308c5ae8a2914ca0c460a194028547017c2ff800107d6043415142bb800e0b441838a950276017c2ff800107d20fac17e810d20060aec5148c2316061cd41518b04861b191ca20430780be04b417e90250a9a4732167c3292b4d0a8e90f85bd05450aee00381c5038e20dc6668fa2854706b402f85ff00020fac00386030bf21e84ad396bb06460ca40fac531019d05ee2ff800107d6001c0868603027e17e40bd8449071e02241038725148e28e4b5d87430f42293a0d6c05f000217fcb1882fd000e0b44086813f035a05140bd81f5054506b62ff810d0002017c89085250a460fac5d485b72c624a4426b812d085e0bf400382d1035a407c801833d0c8e4a8a0d6c1ad152a0b1c18e41ad8002153429f8547233a450c1638a89153625b41ca8912828b017c09682fd000e0b4480d82d7235a153454a412d8c0600042ff92270951017e17e800705a2180c02f8145035a081409694b1059e406c15d913e859f180c253851f000e043409f8d411bfa0a8eb9b8089040e293c523874314710816003810d0b62159a0d6c145000e04348d581ad0ff6159c186414580be10bc003810d0c0604b4a5884d70b6e) (ReplayFast.packedGroup 6 0xfd4a6641e79eba4aa476a41d3ad12407a0d6d5af003506a63538ff0833f1a9c80f416382c641da0c3c14520bd058ea72816282f71904324900e81e31a949ac84dd27e2192482793fd1196509405990d9072a0e5c43888952562366c6cc84b101e20e0411a8369086a0af206fc6b10912037c15980d309561a9482880b320061924a05937107da2e520bcc001289d05ce801900f201a401c3539608825b4064353812c82c741440b18131a02204c40bf906c82c70004a27905a82bb1ae403f415b9fca3f64353817f1fad05667ac92a91da1006e320801a828b02cc814413f8d4e1a6c813413d849a2e3a09dd06d02fe4042098c6a7204904b681a817f2009049e0ba812184de500a08ac175280504460ba9542821b033cadf80d4820f1844b27401596ee1dac1f694810d990016000835701c60014269939d105e030c17a8014807f000430483572a4e134c9e583bb076e4e74ba1803f0b22199c1aa874d0a0601ea07ad4d728ca08c414f81aa806f00dc08382d30d122eda075c0010c221adc1ae9579050628ac38580eb0c0d03b611380eb8b661d6470640e980024f22070d3972b0a0c84142825b2b5a067a06dc5b52b090366263966e819b53dcb14814880f31accb7884a701a601e2063c00102d6181c0b7863d25b9024e2fa95ea81171accbb9929281070934b33407f89f65dda03ec6b32b1d01e62c3856680e712ac29a928a80e313ec6e693972b0a0c84142806f84b656ea030c0012675017e141975680ab0e64a9a405380024dfa028c64328e101362f7804d06fe123424b94af06c5013643788732562220c1b18491118d00660af83992b7900562c98047022d002e0008004800f143400340098b5e0052000c0530001001e2d1837700de22a4272400180aa0134005800100be035a000c00705a2000400487a11542013454980190cfe1bb412b812714e100660008019015e41da004c055024a0134005805101ad0006005804d00aa180c00085f90012014438585c10f3e074c041405180aa049402f40098dc6001c168800b009a015402e8603027e000409e85f900a21c2c382805f0642031c4b6806100e220d42ca893d13e6007454c80091cd6396c0bb833880c3001c168805500160144550804d15262a3c2d1805d021a000451c807f06261e5c492889300de2a24241852d06a9014600380010f4a592454f400b809a0154003810d0c0617e400580612d761c2cb6c85bd2b4e0ca402881f506a9018600382d1009a2a4c0058a7100f22a84376806100aa043403e813300e501f6026853101a901e62de87a080c3001c168800b153601844b5804d152629c43748055021a01cc073813280e7001c168820501ea2a52030c04d01b20352005c00705a201345498055003204fc000813d00c201e40398321147224f4ad380c704262a844b687a90626002c1428ee904ae0a744f9801d153619fc529800901c2092c72e400b800e0b440268a9300020184063896d0a22015403c8a390642569c55083130b4a01cc49e82130b7e017408686030bf21b8cb5d8725151211bc005808d0fbe03b448e88a30f26138c24485370aca2a52030c00705a20134549805500ba00042e685a700c2569c550831501162024493807d027e51d2030c00705a2013454980010b9a169c02a805d0c060c04191831f02422a840288809124e024c068806109522a540738055000e04340998dfd065e03d426e85c520b6153c91d409395422a4c2d3807d8dc61e5a02fc00105fe020a026c00705a2013451c807d0b6e16ec0e9831f14e20d0c2dc8aa10002173418a85af0bb217fc08691210b32015402e805f124e2024045407d800e0b440268a3900aa04342fc80cd06aa01f42428483013206a44f98639012501f600382d101b6013451c805500ba0434000807d127a048c0b980c90b2a365c4f9896d1532002419c86170125036e08680cd06aa001c168804d14725924550805500ba000423c847708e612bc49e8a990b9a036c99b87df1006022a06dca8d027e17fc09e802f006a4ecc0f38a16819b001c168804d1472592455080010a4a25b40668a71061e036a066c00705a2013451c831f01d5013602a805d000e0b4400081f1009a55b40668aa10b9a03a428485250a4625b454d829b0116581c40340eb8a3e149409f84f10a7a0a12026c1f100aa001c168804d12d6149406480e9821a000404180510b6e0d52026c00705a229c418581f100aa00640868603027a17e406c8131051a033c78a81232e2e2a843d480db06aa03a4075856704de056454a89f30b3e03d427e8707009a3f7c0f98797125250d416a81c3043a285a07ac007249649fc2a7907681b7006400382d1021a04fc28484ef09e213ac28f85230a42159418b8a9b15122a5437380db022203d481d921d0a9a481a088d04b246e153491240f5851a0e6c1cc827681b7036c88a839b223503ae00382d103e20154086813f01d2159c7fc8a9481d300042ff8299088a11fc03f405580aa37ac808805501d2014c00382d1027e28e40fc8ffc81d301547b240618b620182044c24d0992404a030c007021a180c2b2895706a9017e00382d1152a0064301813f0f2a1e5c39986e304de1b9c54e8ff71536018425340538032001c02982c1058641e202ac0af0031014e00c800720220b148c8404d800e01348049016809b))))) (q (q (q (ReplayFast.packedGroup 6 0x3d94812843704de04720b9cff52096401c80d8f5d02db1a9c137813882d740dc18786090bee17d417a9077204a3b7435381ee82c706a47ff40f58992034a076c4d32a4e4e741c99532802f005c076807900375a248124017a0ee539407a8163002e03b4828973b003640440b681f31fce233c41e9297253605ac0ca906102e641720cac4c7273a06cc1f6964b05bd05ae80f84c7273a4d041f6839302d505ce12682c32a461e34122416d81da41440b1973b01ea07cc8088fe702da407c82e93e3049a4a7446781f1102e53520b6c01b01da066482881632e7603d40f99011098e52549a1939d2cda0edc1f692970f7a4a6c29a82df09ee032c165835502da106c0f88f7f036d05ae0f9902b0576406a0a4c393292903d60b1801720a25cec00d814901e9056ea9384d3000200149ce847b0796178407396cf16390526a93939107260fb414c854907b2220443880b329a6406a07ac2a30035005e00b902907f20adc00d401781da41440b1801b02d603d411b848903e65cec00b815b02e64384b43814881eb05ac0b1905101ea006a0b9d689205505ae00d82b720b5056e1d5958d2c4a005c071801f0366140423c84ca82934ff446680b321b238f4810813f8e1e0604312412d841a510a075c13f2cf240a2063c2f51db902ee35286ad2051006ea7281d3003601e4076407d894e220ca46407989fa03aa00dc1d320ee40dc828812d00f2095c03e80bb032a07cc2f88877018e07cc12b835d02e6006c0fd960907325a94a5383f51ec60bd476d40c78be222141ae90212086418c1f981ad29b21acc7b0906705ea093415440bb84ae0d747f18fe51fda1a8c2f8886b01763f7402a96a9040e3b2a05dc3f30d46092a03cc12d00fa03b47f380bb207a1a8c80c90510c8a233c3df881704ba40140dd81f102d205bc0a4824d20721acc03c40bb80fa04b47f3819520a203b40f9973b119620ec46788170f7e079c1ae8205017617ec35980c70e1e0934367940f02921da40de816f0cf205ac1f682692d4a0b5c12240c7919e17c443b904920260e6411694a71dbe0bd47b340bba0a207ccb9d88cf102e1efc0f385f110ee01e405d80c720925c6c7b340c786ba0934a2c80c7095609a411884a4817707bc1ae805d02b612ac25284d720ea02ec76e40798992129427b8078840b233c2f888772006406c1168399294e05620f3d73b06ba4084835900d0586548c0dc81f1038a05a476c816f0292091c126965720ce002c9ed939b09ee154a0cad051025a07ccb9d82052021056e1ae81ef2b06079a096c07d01da41440968feb207641a40bc907107e6057482592a110d6012c80a41318aae4c12096c1790d7201f4076905102b604b403f81730d7241b4ad7804a817704fc9fe80bb0de209a4a2d816d2cb20bd49e789612c9901f681b807d02623f9c076819520ed07ee80d904505ae5c541f981c7209253fc95e401b9b4e36a480b907303e6006c96394ff20f9065682890792e76404419782690d46411c81281fb1a9e07c410b804f2d3e05a4aee883d1c8e05bc0ca82d3065a0e6c13187ce865f5cec83c901102da07c40fdc6a32a92409203ed05b20ee40dc09890512e7601f40fd9010865b41e483a82c32a1d07ee0fd82048263416c83b817902624142076cffd29ca03b20a1c41f273903b682d80ed167e050a195c7bf2d4d0c9e1938f6a81db539407643298a9217c4435889728364b0c1bb9518835b0fcc1ae85f103de58244428ed929b206b2190c329064241f2194c69d0d4240aa193c2f51dc50c8e35586a120f90c86355902686335b5c81241ad85ea3d82076c143035a3f9c82d831d06ba1adc18c82bd20ea4094abc84fd049a12ac07684a8863b41e435590248637405c355900286331324abc43178d6e01fa18ac6b72b1d0c4683a90252afa411a187c649202106b6a7281ac800300049e2404980020122183c0012ec50c0600093a885ff000498e42fd80025ba217ac00125510bbe000963485ab000498942cf80021b4215ec0010c0d06b60e981ad02861ad48288fe7057a00041ae86070c9640dc83683f320ca05dc80881c7270a0e6482342bd82861ad403f41ad835a416a00dc3f3003621ac44292a706ca4fa446384b3096a11842ce92fa835b0af40a186b520a23f9c39782cf206e404483a8d9f1b4606b2167c001289e41b215ec2bd20b50b1631d84810d250af60a1800106ba4c7426493db0eaa5d0a15dca610f7a135c29a82de85270e4c01140f58532134c149939c804703d401142b7a8120d5c27d82ed26c1008eb2693970b76008a0bec17d28050aa683195f91db10a8ea50905a853f0934b02429b8a924b1a050c645119622542a484dd209e127c1b080a0853302cc8154143828641da146d6d7205109de81486ab119e205c965824d09f64e6c83d425b87e6536212bc6450c8241ca0acc00102b1092ea3d928c846b091c3e7423189ae02ea113c8cd2042406c0bb8c1c843b0fd4950414382c6050a10cc001251d079e00081e68287050c7fe420780024aa47a942058be222149b084fb085e0e3cb0683930a6a5444255928a83f71a6c351907c8287050c828415fa58e07ec79f41439fce4bfcb9d81f3202241e40a182c32049050e467883d0f7e4ff494481b9204a09140a1815e83f71cec9b841f5862209120f9c6a72dbd022e27d808a83df) (q (ReplayFast.packedGroup 6 0x3c8212cc0990045095e07c803c81331ae4b05809904a704c4144424b815e4522122c02101ee006a04cc0990782535a11bd51f10ee5a4a088c39b0221019603296e4842f085c0108231a9ba006a0eac75d03aa1d92113c35d0015086e010801b015e46cc61a8219842e4732084c10914cd085e01082118162006a106c4d703770e4c0dd42078ef258420f9c6a722fd06eea32968b272d06ce34f91e680470084011801a82e7086c35293888047008cb1040258d720a3ca5980f1004904de429946e8047008c0d980af026e06ec0b986b9086e57ac8d1817507365a4c500886e82e7008407b4137815e008c0d98021026e06ec0b986b90a0a13ecaf584a52736468c25591e723ae08448f44137815e1ae4ac791b2804702bc011409f80424702011c021036607cc35c8023086e022404f9145026e0ef489e413782ee10dc1cc884309b2529a011c1b3004204c435c835d02ae450404f91bd026e06f40e391bf2c16002c144802308f6120499041ab83565aaa102c34b2c664baa0f9c1f3036607ee35c951d09f6038c0fd855d022507ee27d958483e700848d5913f2b9e022204fc1310d720d74005960b005a0a241e0809f29ad04c635c813083cf00b400541a78d4a1a7c8f6408983f202243ec806901fe040497240898c9220a4440808925d903ce07f80f317cd0486320825a81ef02bc8e04089820a5832010c08900423f9a044c0af011102462db838908b1022685680218602014c0fd802101121ae42b084a9094e147c090903681130084048808903e6069c7bf82050ac21ae425484a709fa12ac10381e71ec63aec7b486a701ed081e321906c840b3d7c82c864303cf2c9c1209470834f079c1ba802102ae07ec2b086b9095206dc27e82fd0c2a069c72341fb8042024482d41f380424092044c021012207cc0fd900b0ac21ae425384ab1d9e02247bf900f07fa4db20fdc1e70042024480585610d7212a425381b709ae12ac71d89cb034e40320f9c0212005079e048802103ce074c82d41e78042411a0d3c4eb034d074e2b094c8835b568451e84eb09ee099a09dc643119d0246059902509120242066c3b31755024605780210162429a042c0290c9e02141f383eb0abe379a042c029089a04cc6f385408043014c010403982de256a010c30101220084042803901620332042c021012202c404280cd815e061409d408583a6094c06680af233d00860488021007202c4bd694da807302bc7c6402183ce06b40588021015e5eb478e4021807202bc01097ad1d0500860fc8861077e0fb420581f30c8650dc17b808502de00820f9d7ad04e906b604882530122079c0588039015e4674ad094c5097e39f427b85610d724c1407181a71b2e46840b781ac83cf02440e980b103ce57ac8bd41e78d7209620e9c0af22790616ad094c5097a048627b82b080a3071c02840918122048405881d3030a048404880b103a602bc0db8f9283a706ec05781b71e3a00e48a141bb815e3a220dbd5a1298a135c2559586833f1324a624091812202c40908157033e56846c694c509ae12ac149937c812302c41ad81b70d6a182416a81bb2d32536c0fc80910faa02bc8e58f1d01c6190c1fe841d04920afc0429592812320b40fc8091015e472a0ddd69904b106de0d994c50992158435c9305298a568428f864f09ee0ae40d3c1790ac21ae4982864f09ee0a2413383c1034e535a0d9c0b129b904860588120834f5e6c33b81a7104906b632182be835337d48b44121824253720cfc0af0277472478e8f93019a450a090c121027605ca0bdd5f10ecd05ce05791b2827715842fa951c82430bf4a6e40f78c86598a066c1c5026d006e00c801a817709a4bd24019819a0c740669051002e0064b9d860f0c22061c2fa81211fea03dc05d4121a0a2061c7f380cd2e760c6200cd051002e03340c3801902e606a4b9d816b01ee411a00cc1871fce033405080170bea414409d95eb02d6006483f8645051900660b58177003240f480c8645024100660b581770bea067c13796d70c8a41341cc801910a64f520b5d6e103e61aac83f413b819a4144b9d8fe7030e04ec0f980cd030e3f9c828973b027605dc9fe928927ed04ee13b907e819b414400b80a11fce061c0ca817302d604ec0d490250bea411c07b907702f658241cc835f01ea41d412680cd2c0205bcafd8e468353184c7fe4195a0a2005c7f38187032a183c0b981a9204a1a84823907501ea4e6c83684d707e6574a0d4d0472c1241b407a9577062106560c39051002e02840ca8fe6833f05dc814901b044e0e64407886727fa0d940a383d3108506560ab8615032a03ac0ccc4fb2735065681290772dae05ec07a808320e9061e050906482e717d4af5903682d718447fe41459ffa184c823413ba04a1a9c83b41398a6a129496184ab023b10bcb769510802319242f88877284a22f46f487cb03020e7c9b78011284e529cb4240f7873217dc2fa85f103de21dca53821881e312f414440df87ea03da05dd5eb1fe5028600d80170126414400b860b0c1202ec06f9431206e411c82d8145014241e206fd0370c1a3ff43049077204a0c3c2fb85f503e609bc0f790110272086205dc0170c12047481b818720a2005c304860b017604ec82d80df01e102ee05d819e823b414400b860b0c1218340b5830f02e61cbc7fe901120ee) (ReplayFast.packedGroup 6 0xc341858139aa0208e432480af207603ac71f813920650c2e185864921f10c361518070861713ec35c80fd05460c2c039426d83a60a1a0e0c54f058e58aa0a2c26d2829034606890d2819b192432391c680ff0fd4b3040618d363a2a024c0491eca5884024c04900c201fa05cc38b0ab6033203fc2a3028a01fc05c90251ffa404483b81c120f1051615180af23d201fc0579149220e5d6ca0280af017247aa03fc04900fe184c27d963726c24e946e68e03079a11240a242c18582469a173c6770ce6077c332404980920a848e042af8d461a9c8e342a1815e414214bc2a1249902e605c807e813f1a9c04f4061852e0abc5d280610bea547417384a480c30e441ef8060813f1a6c8e1407f80fe0c5c04f8f9923d6441c15190252dba4524bad830c813f0c5c03f809f1eee43cc84582a321e2070484d409f862e027c03f833d1f9e1aac0298f871d8e0cfe3238136867b0c54b4b80af054640440e09076867702bc7b5433989ae128a19bd7290c6d0c5e309809f06b213ecb1b9361001611241f0928b0986382a18ac0af20f10b06057903a856f02bc81e42a18c8e45c2143c0af0031027e00c804901ed01fe0e9807f013d091605790a4813f0d640f3407f80fe5c8c0248019015e027c87f407f8d72184c03f41fb85824a7205cc6b909f603f405c40e1850e566c6058e0c81171acc2648b1880930a8c045804902ae02e4070417d9f2e1a9c7e340b989f61ae4a8e855d10b6129461a80b881c306641e78093051a0384ace80731f4904e6137817c81c304e412280e0817307ec05c40e58cfa121a070c1390d720124045815706b213ec61a951d094a157442d93a701c202e605c80e50363054c0d8815482730a8c1e7809302725ce48d1815dadba01ca09cc139079e024c0459217243207048ac413989f64e6c041828d00e713ec03985f50271024e04982b6827304e4254411d82a637fc0aa40498116012401183cf032a02bc85640a78c9219148ae40838c9219148c840678d4e1aac7ea40498332019c7cc804900ce5ce4305860f051a475c856808b119e4b84bad952080cf0124307828d0116183c2fa80670106029c068c64521e5029e27d951d094a14d4255811d2bd642fa041d6d70c8a49fc041927c80cf182c2fa80672616055c13184fb2a3a129429a84ab023a029c1c2920c80930c5c18a815d0116055c1e7835909f601fcb1b93a526c217ec9e384572bda4a2c2df92db01a20a841428341068a1e1caf286730cea01246e84315879e0c541e7828d09f64d84a42842f014202bcb9c92c300e6153c8d4415d866e0f3c27d963726c2115c2df815c866f0f3c18a808b02ae0f3c27d95c52c6e4d841da84570b7e4b6c06886f305420a141a292f92b610cd6320864524f10cc68f3869d23d50cbe8a5869d229d0cb6857869d21650bde35586a11fa50aee320864523c90a3603a8312823b047496140b787da5982045c0b70c26022c1e7828c82bb13ec15b82ba828b14bc42d41378586590205bc145016e04dc0ae42458c1e05720a2c0af016e0dd40a2815c816f0a8c122910d2dc604dc3229361085e02dc961424585ee0cb42fa824509f654742528535095657aca1292c3256210bc1c5839306ce444a196c32d09f64e949b0845305bd0cb612282f700e6444a18cc6a70d423f42146d36109f658dc22b85bf051a0aea189c3130d3a1a6c8f84313a3da1a8c8f740738be221ac9d29361072610bc1b3807325850c46020815086171a9c3509138830f05bca60408b830e380c1858c3501150c2e305830a8117022c320860b07e64e949f293608117061c701860b01160c2e9d283a92225022e1e781871c06182c1af84fb2c6e01fc9d29361011617ec22b95ed278e16fc94580d10172054c318830b2c061094bcb430ba20a02bc7fd42f78d4e1aac89d42ed87ea0a4a0c3c617186a061a165c1c7102a20b40a393cd111d0afe1ae82ec856312f415842a5897a0a9215dd6372d690aae357970084471a7c11142a9855621f213ac72f04e903be29380ee85471adc27c41a78d5a069a14cc409276d0a4e322970280470504011428f86261db2146c613056d0a260579106848b191489b4187a5ae182c1e7818709f60e3c1c98391085e58dc1e793c7251612ac12280af23d50916485887f25620d9c12242758d565bea10cc6492531073611688ce826f184c8834111a57e0f5a011c02300420416057801a8047044410c8275020a008c1ae825a820b07340bb86b900425abc0e2880f102a21c4442801b026e027c32493ef020a231c1f69409234504de0bb8399026e4e0a0e6c023039a0d7417a8f02839b1ae4af591a302ee1ae4011805d073204c4b05828908ba0a341fa821d270a219c0e881cd25122334a1995210c460c2ca1588e0851b00848a04111813e08648d980230d72044427d951d094a475c29a84ab01e205dc8d19733130e04c435c835d2c160bd41448f19088e13ec52b838b27363c941c994c11e4503c635c951d0aae13ecbdf80f084ef19248c142758222475a131d36b2cfd0976059916084b302cc8a44217a7fa4b0c43884990701044608897ad042d092e057914082230444010801b048b02bc8d1421b815e466a088c2170436008400d8023048a02bc125864904b20974744811123bd097635c835d0c9603d417f91e723d21a6c0f7825b85ea))) (q (ReplayFast.packedGroup 6 0x2214a8f91a6874f079405c836f074e479a1d4c8851a9d0e9e8e0807923d25eb434d973903490e968e38b99237d04fe1cf813e87470dbc8a441c9a98a0724ad0439d8c7a17ec1a04391862e0c4a0f2c36f03c90e3e05891ca86df041405c9689015e0ddc1b786b3071e067c83c86ab0c8e0d04723438fa94240da1b7c377015e5a2405c838f20ea0934350839120f2191c1b780531db90e461ad83750c9e1ae42b095a1298a0bf4aef84d703aa12ac306876928b61b341bf887711e50e3e81b838f030a093483c86472e2a0dbc76e81af20d90e3e18b818500a659e483e833f1dbd0e36323965487171ab4350925a870b1ab43538fb8850710dc485410d97820a0c086436facaa0714969436b83a20ff401d41378c8e1aac09b41a78a5e0f2a05cc0b90197032c8d940b9819602e4a7480cb834e0bea036cd8d2b42032c03642fb815e411a165c2fd2d1109763218fc283e71ab40f9425b84ba08760249164842308440bfc00d032601e2012c1c9094d0036006821100920dac8d9400d86d64524108835d001a0bd40bf85ef06d6096c35c836f079e0ac400c8025043a47a48ef869b01ea479a10ec0491e42468c17d816102de08b430695fa804b0d7417a94a1050e0874a5082cb004a478a165c69b004a478210ec5ef05220872143cf250d363c8a006c36b22920dbc0bf836b0422096c1ae82b1050e00348ef817905ea3a248d18f2123ae0fd40e29690801b08441ae836f05ea53c479081c70bde0f3c74491a3001a0e6c12a80f701f20062143c2b106de05fc2f7836b04b6084414382918d3647a2143d3771e42087414891e6843b1ae41fb821d10fe221c4428de911b21efc1659483275e03dc44785f302de1da415981f11bc6059a10ec3d9050e479a0bfc36b22920dbc108835d070a0bd41b5825b23d20e2c324817f23be05e410e438ba3d205fc01291de870b0dac1c29148871346841a08e86870b0dbc1b5825b071208441b5836f04b60ac48ef817907090e260bf91e885230a448ef425badba096a10ec5f110d6475c790821d23450e168eb80111d11096e1b783cf06d60334108835d05620e1400c88cf0f7e452416380f704b50e161b591ea86df0dbc1b591c08707191c8f54377815e40421b9c4c90dbd0abe15791c5055e1aac928427584ea1a9c8cb436f832608421b6c8652b71078eb9991c083b718440de81db03c6296c9fa436baea60412122c60d2391012e9f48885009504ce06984cd09a209142af8132825b07140964367a0da190c808432b838e0cac09d423182761efcb5e421184225d4c1184363a0c202bc8e94297816241e2108d75304210336b9c80cd2281020e041829685df0d6c17743618d5a1aa48f543598d5a1aa48a74353838a5a721a8d1eb0c8e452219bc3370c710d3635696c88697498c8e9869d239d0d1e8e496a523390cb619686a10d5643d21a1c39906490d061cd8325a7fa21c41bf88532a21064e1ae827682f318340bc410389fa2f040838103064a064a19ec35d05e9044e07184fd1a8a56142ad8112862f13f45e08d452ef2040a0e4c4d703910c3607197570336013c13e97b300390bbe32682ee83274f3c0c94043878a010a185d3892d250b9626380e3105e56042c9939c856342b40578fe6854b102c32686b9298a0a942ed82b0826700ac099959485c707dc3b5865c854752549a183b705320d5408784f705bd0a1e29a8c7e84ef00ac005426d898e4b52122c64d005604cc13383e6843712aca624073834e01cc81241d387ea51b20d5c24304820d1a0d3c0492d1106661fa8ece82bb1aac356920881ef07140dc40f1aa8e474a077c1f92a99038632091de817301248e64073816201ca049c20503560aa4b55407380925372032c1a700c901c6b4a92070d4e4672024c4fb009201cc038844b2ea20b8c1c585f501de1292038c07120a201c407b407380e201cc828807101ee01ce27d804908960b9405c82e280e301c403980f12e720a8c0ae4073854603c40388199051a02bcb9d807280e30f3c049807103a6406407891a90a9e0a8c1e78199062613ecb9c92c3085e03820e9c3cf0126215209ccb9b050901c61c291a3054601c41e7828681fb435c86790a52dd6395a078c04909f61ae425280f10956074c61a82a3033204e4828821b01fa008c122830d2492492c91f93511d4103f627d81d302721ae407e911e8437086c8284139833201241ac826d05ea04e432484fb0d72129425594ab0a6a0a8c4c38f4b00e61a6c7a6413989f604e40cc830d04da1ae425284ab01fa30d415190f9061609dc8c7918d26a239e2185c199009213ec35c84a504da0d6417a84ab295614d4151898700e63c4c34d8f10827309b409c819909f61ae425284ab295614d402483590616192418b8023130e0bd477343178c9213ec02486b9094a12aca55853501fa0a8c1ac8073130e0c5c34d82f51e010c5e27d86b901fa01241ac82f51dfd0c2e09c830b00464232185c4fb0d7203f487c426d8272012427d86b9094a03c48d141398332012427d86b9094a03c407e8c3505460d6413682f5061a04e41858649062d0c2e185804909f60a8c61a86b901fa1294078819906b209b417a830d02720c5c13b918f231a235c73c431789f61ae425284ab295614d41518073130e3d3a185c04909f60a8c61a86b901fa1294078819904da) (q (ReplayFast.packedGroup 6 0x3e64082800f00120044308804b0d560bdc7c582ef1f92071c2f781ae8097013c1ae80110d6e184402f864d05790046007800900ce587446787bf00a602bc025400f80123e6408280b9001e0044004804f1eb6016417e86110c1a019432785610d725314ad08053095607543b4806d0d4e0c64764877927c205f2036c8cf2b061efc7b083531d8501967c28f8907321a9c10d951080b3076c0bc82cb035a56840488059023d013e0048f99001259d2025cf571d760e347b5400980da0194025800f01720dd403880972ba2082c00d81e301da0b44078860d03365d5c027831f03e2082411486370c720e4c1e0941f06fa1f6c2558871020203fc07993fd1a8e162434c8009094903c60f180f081db02e41ba95d101d9040e8ec869b23b503c61ba95d123ae0e646ab941f0d3212ac25284a709ae14d4a108317030103b60bc91d70d720e64a0f84ab01a659ba04bc07100da019402580b900a6025c1a8902523d6452479082c7062e0714b6e9370812f05e4a6295a10956135c4e591d680e3019400891a280db080c032c105009602e400780652d1202bc0368071061a4192038c053015e0e648088edd03920cfc83c406d8c9a0d6c34c82bd0c2205ac07a967880cb004442a404b80ca477c032804b0022003c05c91a32382015418691d680970044032804b0172003c029969b234601c48a481c700da06bcb6e406d80a63c84ad0806d09ae55948eb406d809e5d5c0cd805300d901c68a48f2107fa5a948eb860d03990196082807100ca1aac353804b015e08fc1218053012e462c22d8f48812f0d7432795df20e101c608280650d561a84353804b001e08fc121941100e2040c8cb407186ba158432795df1b410196082805f80be02bc836405f801e014c05780b9002221541b38edd061a0ff4b5290648097004405c968900be0194038919d2396450c8dd843700aa09140254071ad1202e4008805f00ca17bc24e849b284246fc07880ed228101968e6807100a61a942f780b109361254801937d012e0e640d7806508aa4d348ed40718bde44f403880ed2341017eb448011001e02e4086805f233a472ca3f91ba80bf043409680e106ea574402f412d81c2027c8cd410da9d246748e582172286014c78e83fd068e066c02781f1049250dc1c996a280bf355c8e0817323d2017c8eb40ed838e06ba008c01103ca3e6206ccf230d3a3c9a05bc1b32399004605b8699001e0044a5080d8802302e400781e5016e004400d83752ba217bc05891bb01c603b408680648023003c0f280b70022040ca5081850625004605c81e5016e4734008869f21b102de0fb822503ca02e41ba95d1016e19440f194eb025902de05b80e181c24702112c00f03ee086602982e4842f472c3219142802302c4008900283ef079410141e9a1ba46ea0f2c00f2d120d5c057976b003600a417241db84ba3e1a0dbc0af06cd06be30896ac833f1aac91e407d87365a4ca0f830b10e612ac34c807c83030abc192415b86c247320a4d1bb0d52471a09fd1a90d52467209ad1c30d3a471a095c12b0695044635291cc81e35b6c8dd40b78be221dc0a4837c813f10dc10b4057838a3c6a01fc4372846501a008c37509a6549c0ad939d07264d3401f840b20520044827400f86de40941b78f99001e0e8c1b780b903ca1acc04f94a1016e033407891a300f2015a078ce8f01e2221403c8d4f1d1902dea508e89016e03d48ef40b78c8602da078ce8105063a3a05bd1a301e2470204fc1e5062e02e41b7800f03ca0e8ca50819f1d121acc8d1805787065b741a040118c8e190c8f2400f86de02e41ba800f00223e6c7c8963d01623e4c03c8f9d0d36547c43b805729c657441be4057898e5eb49ce80b71f3d004600783a306de02e409a80571d12027c3248437002204441d58391046e01e421b821923e104468f7807905060ea48f64011886e479c088801100f247a2008c6b90c921a6c11b8389002205e48cf41118c925c840788079234d03c621b839b27cd027e6ee8ddf2386466c1cd8079238a027c07880cd238e08dca8f83412a22233c163843b086621ac2fa84b5096608b41958bd306c903c635c81e30681015e1b78135001e0e8c05c80b11d06473c8dd919d0c9210dc1cd811107ea0fb41f98f1d071e08dc8e886111782041c0ed81f1044a03c432586b505aa5e4c0018056826b003c1d3412d86ae46fc263800b028600b2007c3a306de02e40f2800f1c563e6c09694e31f1a0c5c0298f9d1d7e1a6c0e481c5026a3e7a096cf9b062e0a8c0c28f9d1f2a3e7c0fb88bd027d003e02980b906de0e8c0f281af1d120604096800f036e07a41b5835b0c1a193415e8699026a47aa1b5c1c51e4107a679081c5072207a48ee81358c8e04d20f4d5b72cfa510a0dbc26123523c5c1c886472c81003e16891a1012e3c7c0f48fa30736021c665800f169d04b61ba95a1298a135c25581b702f2423c096837b05e710bc0d6412da33e04b478b41b7836e46820c0c05306de0e8c0f281af01723a240c091d70c1a0bf41c882f31dee0caa179c08723465694a4f836a84af1f5412b41af817207941d1836f035e0bcc1b791df075b102ca0442f383020a8c8eb418183024dbc17987cd101d06be74581af075a061494d8e8f0c8e4bc20d7c1c5038e385c0d78e86875b4efc0c28e8e875746a4141864500f2) (ReplayFast.packedGroup 6 0xddc8a441738c9e587c2dc82b8829b372ca7d414385fa568426b85610c9e1ae427a870106aa587c9bd8267056628f4217847707021d8c33b413d815a466209cd5cd019d04a62648a06824b0fd4a638b928173001411d4099813202e2082c04901bf46cc063c04905f5026608280990242539c35c812506ba372c9fe85f110e221ac06380af23823e648eb82f501be3c82063c35d20a241947b280df018d02660828099024b192415081e28133041400285ed29ce1ae41a08dcb024a3a2404c8f98824b372c0578f6529ce02bc04c8e46824300142f64105a9ce01248b2811729ce1ae4082800502410416082811783c60a84057830e820b0014a7381170d72041460481a303c2026400a4117a9ce012408b91650d7200145cb8121a2b20c941cc811fa28a02bc8064117972e539c35c8049000a17c44358885022e457c8b1932d22a1045e5cb800529ce1ae40828099172e3e1c01f9170820b45641a08e7881fb1ae41ae84c927b64bccb898265029a1b7c3aa862b057903867c08121228d035eb4480d1800a468a064c153020a0552062c1d702a1030e0029204817f0994a708b1881374ff494485f110ee501c10694a68123001442a407ba30a3e248ba84371aad010eb89819d0346099404886b10c125c3c38b84cd043e0b4c3cd807b0e0e026c02140ad815e40b2040cc090346047a002c0052f5a539a027c04f1f2101c632482a0809f0384027405183024502027cdcb228100560f68150800b0d5c00a82f529ce0014a048015081a00cc92395eb0d320fb4a508049009e0144062817300cb02bc6e58f5c80a3539c0029409002a103401992472bd61a64263934107260fb406b804fa48e414412580af0301011ea04815510564b2200ad4e7098e4d04a04847b009203f4028804f29ce50240ab84c726822cfc23d801501fa4d0caf585f5294202b402382eb0092164c05f80c900e20194923869907da030c06280d102520202068c0c505ae09ea062d00701a245aa061c04902f9013ea7380052812055c2639341167e11ec00a80fd268657ac2fa94a1015a011c1758593017e0324062825f00e2019492384d707260fb4027837f25c621e421792e1010207c49a592ac809f539c9a18b3f01fa131c9a0940908f657ac2fa94a1015a01c400a839302ae414402382eb00ca135c1bf8877015e030a023c071008e013a07ed4e7000a131ca0496cb105d035e9fe87bd10e214d419c837e80a30f2c09385e12b010056a7384c728124d0423d805100e20052068c293015e22148d88b992369030e1d291c280e3131c14c95810546049a028c0150432539a002c357000a0bd408b94e7000a064ca5084c70092055c028832d01a201c4af58065281210549a085f50d6e0fb406183cb0a420b7c29a93fd25121ef407e40c3832652849a1804f015a011a038c11729ce00140c9807129ce00140c980c309ae5284028832d022e131c0249495268657ac9ce8393076e2cfc2fa83ed085202b42c980bf00320324068814327fa07c4438808106fe10bc84894c32185014608b94e7098e012406b805100ca502420a9341034e5602080c32f0d561a848ca4051a9ce00140c980c309ae52849238117098e012459f828d00a20e4c9a040c3a92a502423d80c281af045ca738005032652840ab9495268657ac1db8b3f0bea02b409e806506aa011e2638047024a13dc06b8101027104f6a7395eb0d3252541db8393022e00140c994a10092491c06184d700a34a5c9fe9425253621c46f4837f027a0b5c3a796b300a1050e06893fd028621c41bf90cb0a9e430a0a1c7bd212607ec8524117a9ce00141ab82f505c9011e1a49581022e0a9c0624005a9ce131c00294090816050c00ac02d00010016023800529ce00540384047a9ce131c02383b92681011ea73940929ce00140cf84c706ae002c023882e833f131ca0484290b2620ba061d4092c5a0b7a002d4e7002a001406184032811030e14c94a1098e049cb3680c32b020d3cb408029081a541a093c049034e5252002c01502ae014c00240158562539c26394a12bd61a6459f93ff0546049c0cf8049002a06cc0d0419fa9ce0a8c9234071898e01249ce934108f60f2c2f085d92c3614840384135a49e04d2093c2b10092067c0e38127236206947cb412785620734a2e8e99024e48ba0e6c2b11f8e3f1414f8e32838f191415d83351d6a0a7c93b419fa37e490c74f829f248905260a486ad033d06860d0913e836702bc0504093aa7e188a002c0050602038c04941afa4be1aac8e641a19f0253ac8a0413da2ce39d409e913e80a33baca4c8e98802b233c3df9425118637a430b81c700a2526471b8e391b0238bc1718b77002a223c234821504a2093c9eb419b8d521ab48f2403188162cf49ce803105b20764ada4195824659320c0cdcb1f2105f615091aa82e7372c7c7415d8a92231a09fcdcb1f3104b61fb9660823f014c0f6410d82a6054412381bd002904160de816f0f7101b6322806c82030afca0440ff82ba04fa010c021032903ce1ac96fe81e309d4b7d40ed85ee5be204bc21100110036006800881230684864407191fe158a00ac69d002901b6354832880cf12c495b406588361eea02fcd7d25ea023a02cc4372585013e265931b06a9012e25f9580802340ec83f906920f61a746c3400f8d3600fa004c2b10012)))) (q (q (ReplayFast.packedGroup 6 0x262053c4c904ca0cca04cc003006e026402680030602007c040801502de044c14680910c8e0cec58f8819015e22f4835907d2be641fa04cc04d00060c04040801502de044c0018037163637d440c88bd015e4034af99012812302bca018dcb04de3da203ac11f280602ec6c3404d80ea0132042c01f06a10136026800523460264001819306ba0bd40268049003e00dc042809123723c648d5807f2035021614680d9010a04d2048c00306ba026417a8193009a470474485f110d60e6cae08f20809b01d4026408b814e04648a940758132000c00f81930105013600285ed00060d7404c82f50326055c026808b0092007c03a806102fa17c4057886b28b6570476a40758006055c026808b003e02ac00f800306ba012404c8157009a022c0c982f500ea17c4057886b28b6414419295c10d6e20dc0598ee080eb04042f8825b10d601d2026c09100060d7404c82f50006013401bd2f327b604a401b81df24a5013604c8003032601241ae801f018601b402680bf05ae096c05780d78166412a05fc5f110d6007c03a80af20a2035c72580bf1c91035e2f8886b07360326ae08edc80eb01d41cd80af06ca066482840c38006012400f85fb018601842f8886b110a02bc024900720a2049476a40c3803e02ac2fd80030be20e74435888500ea02bc82881251c2102fe16180b2817b191c15b40b384de500ca309370813302647cc8099003e0d4405981f90132007ca0e83311b9502ce04c914880cb02cc03240998006007c04c80b7a5e64f6c9cd812905f216bc929858900a6159a04cc01f06ee02ac04c40b38c8e02bc82640ab815e0c8204cc01f0132191c18a4099815e372c7b24075815e38ea036c35d0d6e03a2030c6a10d5648d202ad1b50d3a46e2027c01f026a013a026c69901d201d201bc265023a04a2003ce9b1d11000e039801f000e04ac13285ef01e603249798455000a03fc0308149009a3eec001806f01c602f470382810329000e00f812b04ca17bc064800501fe11540268fbb02ae015413296032e264bcc15481b1006e5844ab9970f0c120a0409186690cda0b3c0558beb00065ee2026d71325e6007c35486ad069a01b40d191dd073201341fa83f31e4e07840cd406d8d5a1aa4132801f02ae01547479603073606847934061803e001c09582650bde03cc06481af06b609dcb474007800e537a02ac2652e264bcc35782ab0131001e00f800701660d42003c259000e02cc180813e800f0154036801f000e4bcc03081e1248e06f400280b7237646748e991cb07e6057a05bc05500da007c00392f300c2078492381bd015e233c3df93e303710156036916d000a455400392f300c207848bc83f3003e01548c0409983622c641568bec80db007c00392f300c2078492381bd000a01b405988cf252e1efc44191c1037209847d183f328a60574815406d803e001c979806103c20014059913d2282453c14d914680cf4efc828400780ce001c8e64067a9da001e09080dd0132437403090d900ce580c2f2824702de1524323950d21c2559c2f882232562225ca0d951928061ba4003406781661524033956700da3e5c18391b08133026400f83628133007c14b407d84be07740aa4061803e5a2406b80612376474c78e83f52cc2407a030d0dd13ee007c06681d280ab5984805404380c23a3200fc0990d3200140ab8043009204c405f801f0ac2531425f805500fa46d434d8d45236d01f602a85ef00fa568426b94c50956193c1ae82ff02860c2489e4055af765a6435086a70bde464c0d58318803f055c04c8699008602fc024801f2366026402181570d3202fc00f805500fb47a434d91e680ab0264021835d02ae1a6405f801f2292012400291a3238202dc790807d1d120bd4ae88f9903f201548ef864b0bca0bfc0b792d923ad01561f9805506f2287c8eb407da38201241ae85ef00fa0bd4ae840b7816e4702060c86b110a049200fc0990d4e1a8493d8099008600141ae86a1242a03040ab924901860fb41f992730c960784b0185e505fe4c840e7823326d2016ca3480b5003d030e2f7819681831a842f780c1015e03aa060d249010a3d2a05fc4c901fa02fa05bc5ef010b0fd40cb40438132030408880990086030405b82652e264bcc34c85ef229203240428f988183010c1ad80990bde1ab4350925b04ca03040f980c904ee0e12060c09900861ab4350925b04ca5c4c97986990bde45ec0648fb7010b04cc06180c10109030e115864f06b60af40f59761059a087c37a875e808701cc06180432365030e04c86ad008601cc9114043813205cc0c092f303c2010c06180d1238245248e691df23ae0fcc1cc804c8187010c0c0817325e6078413280990bde1ab4061923b033e0324a0e81f10d5a17bc92b92551f6e0fcc1cc92e3085e4abc75382410289010e0c0817325e607841ba8099000a010c0ce811082e705cc04c968901ae45248e091cd23ae3c841cc81a187ea01320cfc6ad22f505ce002809906ea06040b9819f022304448f4419f800a0dd40c081730132067635386ad24b9060604c80b7071602620b9c265040e010a04cc17329ce026417e856102ae01246a2861482e7539c02480cb29ce1ae409880990ac256849ed835d0c9e0bfc0b980052f76135c2f68181033a07241cd80811d110676b2f81f9015e41dc17995248303) (q (ReplayFast.packedGroup 6 0x20e00383408103179c394959680ff001c2f84015a61a369400a407d800e024a03ac00726c501ce0038a1a80cb1ae409c817b019d0096bd6804900e601940048fa100fa063c01297131f5d0096003804900e601fc7d8806500123e8403e818f004a3e9c35c869b0be201d47d585e51d8203047c1407f809201cc03280091f4201f40c7810680fb01cc0128065009201f403f80791f6101fe02480730d4e3e3a03ec00700ca01cc0248e2d004a3e9c004835d00ea3eac0bc8b331f523ec41d0836d180e0fd42558ec101a617940c38fae80eb001c024802500e63e9c35c94ce80e75eb47d280650012380c35c807300b23efa039c0731f9a1a9c7cc4073804a01e4032402580923eb40c2950500ca01acad084d70ac253ec0038399004a361a032c0651ef901661a18007822e001c02c4061897e039cac0401580c20542003c01529ce06b421794c509560a9402480070bda5a34065407183160542037c29d2f4501aebdd8e030011019e05790fa800f001c02c8065804601c202cc06500b24042032c64720f201660578350800f001c00ac1b72d35001e02c809700b20054003405daa520172030c22f1b4a513202ec27d1b490056a4e818f1866515c2f281d900de56cc0c7801501c609f409180ce80b30a247fe405791ea054a01bc647006e233c13782c30f7e20f40fa957e807f21acb5440378c8e009a008c0e3002213f46a2855d10b5009e03980168033000c00290c0802f46cc068807100d6006400b802700a64a5c94d802300ae02c401b803f1eb1015e78e8f93007f0714a3340278602005e01381e9007e00bc0118003002e01f41078075013e018201fc03f28e2016402b403f9f22019475f40278046000c013801705e9009e02e8027038a0dc2013d4251bd2000c0a3808102ee0284810401980e201ac00c802700a6019a013c3010033009c359807100d64a5c94d802300323e6401f807f238d00661ae80d100e201ac17a805d000600641b58081a52e4a6c0119371277e3bdc03291c680f7409416391ea80d701c4011815b00e2009c01184c92af25b72034c2950971009e038802700f6014c18080679e420714a388f98804f0344038802300f617c4a12886b1bd2019c03491c7238602047c88027044e46eca0d806b07265eac7404081a52e4a6c03fc0ef20a101a6068807100f6019c0178023000601a400b82f500fa027c03a901e80fb0e1c0ac40178ad20b442fb8017016204bc8e982c7152d01a6001801900ea3e641ae80d100e201ec17a8067a52e4a6c0118069238e3c6c0e2806680d301640328f2080b34ff49449297253617c444287dd10ee07e4a38843700b2529ca6c92ed04e22c7cb8681c3037e01a42b885a1072e0e54181828b1b22363c406407b80e2008c1984075886e0222038c003056101ae0ba839b046a2e3a032d4251bd24a5c94d85f1110a1f540e294272a820fd401d803d2f1203dca4c814b02e210c404680f90aea0b84a2f810a80c3028482b40558a9e0b1c3a4966080a30d6c3269516809f1f5c3df804d807a011607c96b2807319142a792c0804b1a6401284a8803f2194ad2401180a601ea001c01f000602dc00280110072486c8d4869d234900e600880030092001401c9199000a000c02480ac8073001400891a3000a007c0088039011601340378003008a013c1ae80610015013e0028f5a808b001400f808b1b96026c8a94039802200e4002801f017a001411c40398602004400280391b963d6a01cc011017100de7938ebf01de3b42008c011000601241ae801f006e0bd40328045007203b409a8055020210dc04483208073004400f8003006e0114066835d05ea012401c8011003e000c0268037008a03341ae82f527fa21c402785e5034601447cc95672e9a529a027c011003e000c01b8045019a17c4442806506ba0bd402780e11b963d647cf97951f2d011602980378022000c024801f006e01148dc8f19227e46d480d86470d3a372c7c7819300fe46aa022c003006e013400f8045060201ac03d828c80d70114008801f009a000c18080cd06ba002c037806180f6055c9fe887100c209a41429403024605bcac281b528c901869cb964d09ae01ac1bf839329ad01160018037009a007c022828d022601ea022c011010a000c1ae81e7000600dc008804d002a0204089816f00ea05346e583991f3653047ce40399f1e372c89f4011803e000c0088065009a0d7417a803900c2002c03d8311051a05bc03880908023007c001804900c20044910804d007201ec0018049006e046c00f80af05ae035a008c061003e020c030804d0006007c03d8037051a0134030800301c6012c00f807b0092001405788cf0be24144970886b008a59cc0b794031bea09a4bd28010809717840254045834651941c980c8807301840268039008a000c1ae82f50092007c8b586ab2442233c970800b062201ec0b781a8808b018400f80830089019603e826527b6029cb0195ca808b0134001835d00720bd4030801f00160114080831102de068c032403980060184026801f006e040401c80af2e76414201cc01f000601ec07188cf0be24b8443580af20a23b3c80a95c1007237d203dcd452af213f406d8e0c80cb500c134826f272e13f403d406180a6026400180370156007c001804900c20c0403240ab81320874001409980a6) (ReplayFast.packedGroup 6 0x744b098b771ce6452c26493db01c61554ac0400987fa000c87b802101e202b48a2801f186639ca000c1050026002c0248017220e002404b800100225b72000c0972292002481280010bea026c3df91eb2a9a07c4aee80148003452404b8001004a020c74440258012515c0de809b23d61efc9df90248023012c03c40018002468a005c00b001f004c01391488017050404b800e8003002c04b80092942380c0188001006657ac00a85f52f3200b2005c005075a447c00980fc80135eb4004800b008e0044004400b80825c8c32585612b4200a435c835d0012000ca8b800b01ea531425581d505e25eec012804302f244cc02e801300a1010e0248615002a0d14052805501d6004c1e3810300860a1c04e8087165203ec5bf4055809203a4009909880a339840418054808300a407a800b0d72002402480111c06004c02091b7235e46d4080809d2e3e0322020d1e71d120a4404140298c960d7400495df0023000c007c013220d002e07a800f00220024701835d1666002c014805102de0b04024801323ce467c04e80c880530d7400780090c961ae4a8b804900220094014805303c21794b01807102ca5e4cb0582530832016c05a80d500ca135c29a813d016647f2014c04906ba003c00580090c962ccc01695a1035a135c27b842f07be116423b8677037a006c0148829253621c41c091f9017647da014c0851c12468a00dc01322790046007835d0012063ca2b800b00820d74004800f0016063c028400f8012000ca81400985620044011800f0012006cabc8d452d3212ac29a80f3223d006e07a8009001e0044011864b0d721cbc02491330036026407388d3223e00a42b095a1035a53140ea84f708b211e423a84ab0ed2535c366824d0225006e011805d2265004600480232a05003e00880230012003c033801a8023003c0048049210a004c00b400f85620024011800f223e5c8c77e400f8012008c00d801101ea04541ae82f5004a008c00491330d7202bc02a800f2215006e00d97231d990046004801300460d7402a8ef92e460bd4abc8d45223e009400884ab0a6a02f4730400982fe002202ec6a10d36442a028c1512b56054c02e816700a201dc0374061a4d25694759405183fe0804169404b8d6e1844028403780e617ec02c4029a23e5eec89b4013803a000c0578049018e004c025861700da064c03f80370bf61acc35b86b901460e6406980ad014e01cc21783ed09ae00a41f1855b0aaa01841aa885b01c60f1c03e815121b606f47f796e7200101f60b796f701ca01f2051c2d10c2e000c0248ff3207240ec130930d008e1c3c39383c71c7e0e7c6a1407f802602bc03f9699298a1324075407f803a02bc05b832280db50241368299098e100cac080e3024d012e00e80af20ca000c7018ffc802702bc8288013003a000cb4b4013803a02bc9868e030042004c35c97ad12e64194025826506e5012e06380af2cf200de02c90368027007470180af20ca02bc00e80c7016e00840b58013006e011e701949d031e17d4af58106806f02bc00e816b018e00dc12380b7008e0e7c7234047815e05ac04988bd00fe21dc04c88d306fa0dfc218843520ee41d480890791b3e391c0648da309b61c3ca0980d90586028c0c186210ed60a3c25b80be806f055402381bd04c203348024013814e0164b0480ad01a60e6404d809309ae168c2fa85fb21b60fb41f783f101d21f4445e949d02de12ac31286230946244c33e801305ce3912010c07903260c5a00ec0af003a0124823401d8562025c0578ffd015e008418e80af0042025c00e8b3f003600dc065804b04c240cc195806d0c9a40d2025c0af003a1adc04180e101f205bc1c994651c8d00de35b8fef200a008427e831b0136020c07c92e1037638ea00ec097015e006c01b90151fde09bc35380cb201a038406e816f1c76038ca3280530096007418083c1021e02a49ed8204806f025c057801b006e008cb9181631d9a046404d4037812e02bc1ae816b006e44dc83f809b01de04641934037815e025c00d8037026e014c7664037815e00dc83b4119902e1efcacc823d01ed03fe0b780c880ab012402a913e810303fc0c8860d066e5d6404094ee822f179c39440ff81fe5724bac95968117022c1c04115815e3be2089c0491c9a43f404190fa81ff063430680fe80c3178403040378d4600da088c0af004d03be07780268043000c0104107809257ea00bc003002e4232080d1af236a3c648db91992356027434d83f500e903feae48636800f0cc48ef800723d503f6bd6940907da5284899910d0d3a59847f8408ba572022a02ac02721f9001e0038054804f001c0134017800e005a00fc007003d003e003800e81ef001c07b40f9800e0c92079c007130d03be003816c81db001cb3140e9800e5442073c00703dd0386003826281bb001c08a40db800e065a06cc00728b1035e003827281a7001c6ab40d1800e0692067c0072a3d033600393708197001cb6b40c9800e5302061c007253902fe003874a817b001c95940bb800e4a9205cc0072d8d02ce00394208163001c95a40ad800e5a92055c0072d39029e0038d868143001c79f409f800e1ef204dc007119d026600388ca8127001ca124091800e4a5a046c0070cbd022e00383da8113001c32d4085800e06e202bc4ab26820e4c12386c300ad))) (q (ReplayFast.packedGroup 5 0x4c00a8009803a072c00883fd00122ddc012815700161a840148369017221a43e9929b11a2107401e8d7d2d66023c10982e9060a0b24428883911ce07f42388063271a177a014c6a103960ff435e84b500be023c46e88df0faa1efc01e96b305b60c1499e810a801700740e583fd00222ddc004813b019a03b405087d70f7e12d43b7803d1afa042c182800b0fed009600e8013003f009c883401180220076004901080230ff40e58011003a095401e839507321f4c3ea882d11ba35f4b59808f011a0b742bc82150d06239448887730e72024200ec01107fa0024244801d011e237446f886b0f7e0d94b59839705b6007a00ec09505d2072c1fe8029083a007401280d680530ba41fe87d310d200a200ec2e907fa0074014c365004b0e5c00fc57b00d10076174857b07fa21a494d801d2d6500460e583fd00120da405c88690fa64a6c468841d007a35f4b59808f05d216041828011003b1ce405695fd031223aa008c2e92786243c005c84d00260b22004c00b002e072c1fe800906d221a43e9929b009900260058011002e00741fe8009091212ac00f8699094a135c012937906c9009600e83fd03960e5c01288df011e00a43ea882d2d660ad45334029821200f2012c1cb009d007e1fe81cb019a028403a82b5072e299a00ec3fd03961a6c06782570199005e00980158002477a008c01500220084000801323c5005600a86b900220d7c00b80971866063c08340178016005c1fe80150d7200440108001003a20b443580c1254201840358ea2803b09ac746401787fa072c00b4015802200840058009000249e40e583fd002a3ae400bd5a5073621a412a929b0089005600580090002004401092790396025c8f88c33015649c401f882c8023002c0888009226e004488f96990026442a008c009226e1ae400583f501b60004898910b02c21efc135400b80264522004c00109121cbc00583cf05da0fd42a7887f11b20024001801d004e37540588039013e55142558513072a1a6425384a509ae16bc0458567086a15b425c8899116e1ebc3d580891ba5002600583f505da21fc95892a1110e1efc0008009058e0704aa680f703e2004c8ea9105297242aa004c72f0026000487b91470012025a005c48900160b1c00881cb07fa5acc41688270faa21ac46c803b007a5aa41b28369011e0234237857b072e1dac11084b9113a239c341401180160b1c39782d1005e0d7c00080490026009c8df9105012e00848f186a3018603340f881bd297247541cc80ad006a016401b94570bea00ac1e381692dee2dd2005c0010016004c8a3400b80260ff4397802f2282002404b908d21ee) (q (ReplayFast.packedGroup 4 0x4b444003a9d24734000c013001e00040a08097220d000600182b10002576c002400180020016009800f220d000604b8003000200240028b3f04f2064413f80c5020a004c00091df000e468a004c00327a6025a003c0091e41001600681910c1a0204038814f053a0cdc00281170d25001616283368007012406f800b2942001c00180052265000e00b80010016001c04988c3002a00441588003225a000c26397ad167e4d0489b9135072603fc0864011800200440058007002a005c002801f04623ff200ac005225d001e00a800b002e0044000801323be22bc0038f9901a247040c2807a800f0004a509753204a4704bd68006802b002c00b801526ee004c7cc80d104da4702005c00b0031005e00580170033004c8d14017802e004400594a10036006401091328033009c00c80230d5649f200dc01700221a84010801e802f002c00b92170d4e468a008c01b0022005e34c95ea8023006c59f8001230e004400b82b100360074001835d21f23e1c17a97531e1e40448b8812d2f5a464200ed18f0002461c0688093118622f4a50918d22e21c3c0c291910ed6504c02b86c68037002c00d40178016050404b9159000a43e2008c0132289002e00991d70022002c00ac0131e41004600b833d00a6004400991c080230e64a9a96228017) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41236 : (runProg 6 (evenMask 217) (s41236,get4 s41236 0) p41236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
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
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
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
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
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
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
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
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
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
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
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
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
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
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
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
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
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
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h66 h67 h74 h75 h77 h85 h89 h114 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41236 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z3458,(R Z7422 u77 77),(R u65 Z29 65)⟩,⟨Z1191,Z4288,Z7747,Z1191⟩,⟨Z1950,Z5176,Z1950,Z1950⟩,⟨(R u113 Z2518 113),(R (R Z6588 u55 55) u119 119),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3663,(R Z7489 u85 85),(R Z351 u67 67)⟩,⟨(R u75 Z1405 75),Z4498,Z7852,(R u75 Z1405 75)⟩,⟨(R u112 Z2073 112),Z5374,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2864 u55 55),(R Z6831 u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R u9 Z631 9),Z3862,(R Z7581 u89 89),(R u9 Z631 9)⟩,⟨Z1572,Z4698,Z1572,Z1572⟩,⟨(R u75 Z2233 75),Z5570,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3042,Z6969,Z3042,Z3042⟩⟩,⟨⟨Z1005,Z4106,(R Z7672 u85 85),Z1005⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z4864,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2364 48),Z5957,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3201,(R (R Z7107 u85 85) u89 89),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3506,(R (R Z7438 u77 77) u89 89),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1221 32),Z4338,Z7775,(R u32 Z1221 32)⟩,⟨Z1970,Z5206,Z1970,Z1970⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6727 u55 55) u119 119),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z395,Z3715,(R Z7512 u89 89),Z395⟩,⟨(R u96 Z1445 96),Z4550,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2110,Z5398,Z2110,Z2110⟩,⟨(R u49 Z2902 49),(R (R Z6859 u55 55) u119 119),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z749 u11 11),Z3882,Z7611,(R Z749 u11 11)⟩,⟨(R u96 Z1604 96),Z4742,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2273 112),Z5616,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3093,(R (R (R Z6988 u55 55) u89 89) u119 119),Z3093,Z3093⟩⟩,⟨⟨Z1030,Z4154,(R Z7692 u89 89),Z1030⟩,⟨Z1834,Z4917,Z1834,Z1834⟩,⟨(R u48 Z2405 48),(R (R (R Z6334 u55 55) u77 77) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R Z3258 u119 119),Z7128,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨Z276,Z3566,(R Z7454 u77 77),Z276⟩,⟨(R u9 Z1270 9),Z4390,(R (R Z7808 u55 55) u119 119),(R u9 Z1270 9)⟩,⟨(R Z2001 u55 55),Z5291,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u49 Z2687 49),(R Z6784 u77 77),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3763,Z7528,(R u74 (R Z508 u73 73) 74)⟩,⟨Z1483,Z4598,Z1483,Z1483⟩,⟨Z2167,Z5436,Z2167,Z2167⟩,⟨Z2959,Z6892,Z2959,Z2959⟩⟩,⟨⟨Z883,Z4014,(R (R Z7635 u85 85) u89 89),Z883⟩,⟨(R u96 Z1643 96),Z4789,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2306,Z5712,Z2306,Z2306⟩,⟨Z3120,(R (R Z7023 u55 55) u119 119),Z3120,Z3120⟩⟩,⟨⟨Z1099,Z4194,(R (R (R Z7708 u55 55) u89 89) u119 119),Z1099⟩,⟨Z1863,Z5062,Z1863,Z1863⟩,⟨(R u112 Z2437 112),Z6409,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3333,Z7160,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z309,Z3619,(R Z7473 u77 77),Z309⟩,⟨Z1351,Z4444,Z7830,Z1351⟩,⟨(R u48 Z2035 48),Z5328,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2759 u50 50),(R Z6807 u89 89),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R Z591 u10 10),Z3823,Z7549,(R Z591 u10 10)⟩,⟨(R u32 Z1531 32),Z4650,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2211 u11 11),Z5498,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R Z2997 u114 114),(R Z6944 u77 77),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4064,(R Z7653 u85 85),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1723,Z4825,Z1723,Z1723⟩,⟨Z2338,Z5778,Z2338,Z2338⟩,⟨Z3154,(R Z7076 u77 77),Z3154,Z3154⟩⟩,⟨⟨Z1140,Z4238,(R Z7724 u89 89),Z1140⟩,⟨Z1912,Z5134,Z1912,Z1912⟩,⟨(R u112 Z2477 112),(R Z6509 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3393,(R Z7404 u77 77),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3465,(R (R Z7426 u77 77) u85 85),Z158⟩,⟨(R (R Z1198 u85 85) u119 119),Z4298,Z7753,(R (R Z1198 u85 85) u119 119)⟩,⟨Z1955,Z5185,Z1955,Z1955⟩,⟨(R u113 Z2603 113),(R (R Z6637 u55 55) u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z375,Z3672,Z7495,Z375⟩,⟨(R u32 Z1414 32),Z4514,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2083,Z5380,Z2083,Z2083⟩,⟨Z2879,(R (R (R Z6835 u55 55) u89 89) u119 119),Z2879,Z2879⟩⟩,⟨⟨Z679,Z3868,(R Z7585 u89 89),Z679⟩,⟨(R u32 Z1576 32),Z4714,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2242,Z5582,Z2242,Z2242⟩,⟨Z3049,(R Z6974 u85 85),Z3049,Z3049⟩⟩,⟨⟨Z1015,Z4118,(R Z7679 u85 85),Z1015⟩,⟨Z1808,Z4885,Z1808,Z1808⟩,⟨(R u112 Z2378 112),(R (R Z6014 u55 55) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3208,(R Z7116 u85 85),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3519,(R (R Z7442 u77 77) u89 89),(R u65 Z227 65)⟩,⟨(R u96 Z1236 96),Z4350,(R (R Z7783 u55 55) u119 119),(R u96 Z1236 96)⟩,⟨Z1974,Z5238,Z1974,Z1974⟩,⟨Z2662,(R Z6736 u85 85),Z2662,Z2662⟩⟩,⟨⟨Z403,Z3721,(R Z7516 u89 89),Z403⟩,⟨(R u96 Z1452 96),Z4562,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2135 u73 73),Z5404,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u49 Z2910 49),Z6867,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨(R Z774 u77 77),Z3886,Z7617,(R Z774 u77 77)⟩,⟨(R u96 Z1608 96),Z4758,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2280 112),Z5637,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3101,Z6993,Z3101,Z3101⟩⟩,⟨⟨Z1036,Z4162,(R Z7696 u89 89),Z1036⟩,⟨Z1847,Z4928,Z1847,Z1847⟩,⟨(R u48 Z2409 48),(R Z6347 u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7139,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z283,Z3578,(R Z7458 u77 77),Z283⟩,⟨Z1309,Z4406,(R (R Z7812 u55 55) u119 119),Z1309⟩,⟨Z2014,Z5301,Z2014,Z2014⟩,⟨(R u49 Z2700 49),(R Z6791 u77 77),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u75 Z545 75),Z3769,(R (R Z7535 u55 55) u119 119),(R u75 Z545 75)⟩,⟨Z1489,Z4610,Z1489,Z1489⟩,⟨(R u74 Z2172 74),Z5453,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z2968 u50 50),Z6899,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4030,(R (R (R (R Z7639 u55 55) u85 85) u89 89) u119 119),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z4795,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2312,Z5733,Z2312,Z2312⟩,⟨Z3130,Z7030,Z3130,Z3130⟩⟩,⟨⟨Z1104,Z4210,(R Z7712 u89 89),Z1104⟩,⟨Z1868,Z5071,Z1868,Z1868⟩,⟨(R u48 Z2460 48),(R (R Z6434 u55 55) u119 119),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3341,Z7166,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3635,(R Z7477 u77 77),(R (R Z326 u3 3) u5 5)⟩,⟨Z1360,Z4454,Z7835,Z1360⟩,⟨(R u48 Z2044 48),Z5338,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2769,Z6812,Z2769,Z2769⟩⟩,⟨⟨(R u75 Z599 75),Z3830,(R (R Z7553 u55 55) u119 119),(R u75 Z599 75)⟩,⟨(R u32 Z1535 32),Z4662,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2218,Z5520,Z2218,Z2218⟩,⟨Z3009,Z6949,Z3009,Z3009⟩⟩,⟨⟨(R Z985 u67 67),Z4074,(R Z7658 u85 85),(R Z985 u67 67)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z4831,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R Z2346 u77 77),Z5819,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3158,(R Z7080 u77 77),Z3158,Z3158⟩⟩,⟨⟨(R Z1144 u85 85),Z4250,(R (R (R Z7728 u55 55) u89 89) u119 119),(R Z1144 u85 85)⟩,⟨Z1922,Z5143,Z1922,Z1922⟩,⟨(R u112 Z2483 112),(R (R (R Z6520 u55 55) u89 89) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3399,(R Z7408 u77 77),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3491,(R (R (R (R Z7430 u55 55) u77 77) u85 85) u119 119),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1206 32),Z4314,Z7760,(R u32 Z1206 32)⟩,⟨Z1959,Z5192,Z1959,Z1959⟩,⟨(R u113 Z2616 113),(R Z6716 u77 77),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z380,Z3680,(R Z7503 u85 85),Z380⟩,⟨(R u32 Z1424 32),Z4526,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2089,Z5385,Z2089,Z2089⟩,⟨(R Z2888 u119 119),Z6841,(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨(R u74 Z714 74),Z3874,Z7592,(R u74 Z714 74)⟩,⟨(R u32 Z1580 32),Z4726,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2249 48),Z5591,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3075,(R Z6979 u85 85),Z3075,Z3075⟩⟩,⟨⟨Z1019,Z4130,(R (R (R Z7684 u55 55) u85 85) u119 119),Z1019⟩,⟨(R Z1817 u67 67),Z4906,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u112 Z2388 112),(R Z6059 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R Z3233 u55 55),(R Z7120 u89 89),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨Z261,Z3527,(R Z7446 u77 77),Z261⟩,⟨(R u96 Z1244 96),Z4362,(R (R Z7792 u55 55) u119 119),(R u96 Z1244 96)⟩,⟨Z1978,Z5263,Z1978,Z1978⟩,⟨Z2673,Z6742,Z2673,Z2673⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3739,(R Z7520 u89 89),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1463,Z4570,Z1463,Z1463⟩,⟨Z2144,Z5414,Z2144,Z2144⟩,⟨(R u113 Z2924 113),Z6871,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z3982,Z7625,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1631 32),Z4768,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2287 112),Z5679,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3106,Z7004,Z3106,Z3106⟩⟩,⟨⟨Z1040,Z4170,(R Z7700 u89 89),Z1040⟩,⟨Z1852,Z4945,Z1852,Z1852⟩,⟨(R u112 Z2429 112),(R Z6357 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7143,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z293,Z3594,(R (R (R Z7464 u55 55) u77 77) u119 119),Z293⟩,⟨Z1325,Z4422,Z7817,Z1325⟩,⟨(R Z2024 u119 119),Z5305,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2734,(R Z6795 u89 89),Z2734,Z2734⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3793,Z7541,(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z4622,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u74 Z2181 74),Z5466,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2978,(R (R Z6935 u77 77) u89 89),Z2978,Z2978⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4044,(R Z7643 u85 85),(R (R Z932 u66 66) u114 114)⟩,⟨(R u96 Z1653 96),Z4803,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2318,Z5746,Z2318,Z2318⟩,⟨Z3134,Z7035,Z3134,Z3134⟩⟩,⟨⟨Z1114,Z4218,(R Z7716 u89 89),Z1114⟩,⟨Z1873,Z5081,Z1873,Z1873⟩,⟨(R u48 Z2467 48),(R (R Z6452 u85 85) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3359,Z7170,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z334,Z3644,(R Z7481 u77 77),Z334⟩,⟨Z1378,Z4470,Z7842,Z1378⟩,⟨(R u48 Z2050 48),Z5345,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2780,Z6817,Z2780,Z2780⟩⟩,⟨⟨(R u74 Z606 74),Z3847,(R (R Z7562 u55 55) u119 119),(R u74 Z606 74)⟩,⟨(R u96 Z1549 96),Z4674,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u75 Z2225 75),Z5537,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3023 u51 51),Z6954,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z990,Z4086,(R (R (R Z7663 u55 55) u85 85) u119 119),Z990⟩,⟨(R (R Z1762 u66 66) u114 114),Z4842,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2350 48),Z5837,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3179,(R Z7084 u89 89),Z3179,Z3179⟩⟩,⟨⟨Z1148,Z4266,(R Z7732 u89 89),Z1148⟩,⟨Z1929,Z5158,Z1929,Z1929⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6549,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3436,(R (R Z7412 u77 77) u89 89),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3498,(R (R Z7434 u77 77) u89 89),Z186⟩,⟨(R u32 Z1215 32),Z4330,(R (R Z7765 u55 55) u119 119),(R u32 Z1215 32)⟩,⟨Z1966,Z5201,Z1966,Z1966⟩,⟨Z2645,Z6721,Z2645,Z2645⟩⟩,⟨⟨Z386,Z3708,(R Z7507 u85 85),Z386⟩,⟨(R u32 Z1431 32),Z4538,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u9 Z2096 9),Z5393,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2893,Z6851,Z2893,Z2893⟩⟩,⟨⟨Z738,Z3878,(R (R Z7601 u55 55) u119 119),Z738⟩,⟨(R u96 Z1600 96),Z4734,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2259 48),Z5608,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3081,(R Z6983 u89 89),Z3081,Z3081⟩⟩,⟨⟨Z1024,Z4142,(R Z7688 u89 89),Z1024⟩,⟨Z1821,Z4912,Z1821,Z1821⟩,⟨Z2401,(R (R Z6305 u77 77) u89 89),Z2401,Z2401⟩,⟨Z3249,(R (R (R Z7124 u55 55) u89 89) u119 119),Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3540,(R Z7450 u77 77),(R (R Z268 u2 2) u5 5)⟩,⟨Z1255,Z4378,Z7798,Z1255⟩,⟨Z1992,Z5273,Z1992,Z1992⟩,⟨(R Z2677 u114 114),Z6747,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨(R u74 Z501 74),Z3759,Z7524,(R u74 Z501 74)⟩,⟨Z1477,Z4584,Z1477,Z1477⟩,⟨(R Z2159 u10 10),Z5424,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u113 Z2936 113),Z6883,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3998,Z7630,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1638 32),Z4775,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2302,Z5689,Z2302,Z2302⟩,⟨Z3112,Z7013,Z3112,Z3112⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4182,(R Z7704 u89 89),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1857,Z5014,Z1857,Z1857⟩,⟨(R u112 Z2433 112),(R (R Z6385 u55 55) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3320,Z7156,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3615,(R Z7469 u77 77),(R Z298 u66 66)⟩,⟨(R Z1333 u10 10),Z4434,Z7824,(R Z1333 u10 10)⟩,⟨(R Z2028 u119 119),Z5312,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2754,Z6800,Z2754,Z2754⟩⟩,⟨⟨Z565,Z3810,Z7545,Z565⟩,⟨(R u32 Z1521 32),Z4634,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2191,Z5475,Z2191,Z2191⟩,⟨Z2991,(R Z6940 u77 77),Z2991,Z2991⟩⟩,⟨⟨Z941,Z4054,(R (R (R Z7648 u55 55) u85 85) u119 119),Z941⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4813,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2329,Z5760,Z2329,Z2329⟩,⟨Z3145,(R (R Z7071 u77 77) u89 89),Z3145,Z3145⟩⟩,⟨⟨Z1134,Z4228,(R Z7720 u89 89),Z1134⟩,⟨(R (R Z1896 u5 5) u33 33),Z5091,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u112 Z2473 112),(R Z6497 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3384,(R (R Z7400 u77 77) u89 89),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z346,Z3651,(R (R (R Z7485 u55 55) u77 77) u119 119),Z346⟩,⟨Z1395,Z4482,Z7848,Z1395⟩,⟨(R u112 Z2065 112),Z5359,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2785 u114 114),(R (R (R Z6825 u55 55) u85 85) u119 119),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R u9 Z624 9),Z3858,(R (R (R Z7574 u55 55) u85 85) u119 119),(R u9 Z624 9)⟩,⟨(R u96 Z1559 96),Z4688,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2229,Z5552,Z2229,Z2229⟩,⟨Z3032,(R Z6960 u89 89),Z3032,Z3032⟩⟩,⟨⟨Z995,Z4094,(R Z7668 u85 85),Z995⟩,⟨(R (R Z1786 u33 33) u51 51),Z4859,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2360 48),Z5862,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3189,Z7098,Z3189,Z3189⟩⟩,⟨⟨Z1160,Z4278,Z7739,Z1160⟩,⟨Z1937,Z5168,Z1937,Z1937⟩,⟨(R u113 Z2514 113),(R (R Z6556 u55 55) u119 119),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3452,(R Z7416 u77 77),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3460,(R (R (R Z7423 u77 77) u85 85) u89 89),(R u65 Z30 65)⟩,⟨(R Z1195 u85 85),Z4290,Z7748,(R Z1195 u85 85)⟩,⟨Z1951,Z5177,Z1951,Z1951⟩,⟨(R u113 Z2519 113),Z6609,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3665,(R Z7490 u89 89),(R Z352 u67 67)⟩,⟨(R u75 Z1406 75),Z4502,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2074 112),Z5375,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2865 u55 55),(R Z6832 u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z634,Z3863,(R Z7582 u89 89),Z634⟩,⟨(R u32 Z1573 32),Z4702,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u75 Z2234 75),Z5571,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3044,(R (R Z6971 u85 85) u89 89),Z3044,Z3044⟩⟩,⟨⟨Z1009,Z4110,(R (R (R Z7674 u55 55) u85 85) u119 119),Z1009⟩,⟨Z1796,Z4866,Z1796,Z1796⟩,⟨(R u112 Z2375 112),Z5973,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3202,(R Z7109 u85 85),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3510,(R (R Z7439 u77 77) u89 89),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1229 96),Z4342,(R (R Z7778 u55 55) u119 119),(R u96 Z1229 96)⟩,⟨Z1971,Z5211,Z1971,Z1971⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6733 u77 77),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z398,Z3716,(R Z7513 u89 89),Z398⟩,⟨(R u96 Z1446 96),Z4554,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2131 u73 73),Z5399,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u49 Z2904 49),Z6861,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u75 Z767 75),Z3883,Z7613,(R u75 Z767 75)⟩,⟨(R u96 Z1605 96),Z4743,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2274 112),Z5618,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3094,(R Z6989 u89 89),Z3094,Z3094⟩⟩,⟨⟨Z1031,Z4156,(R (R (R Z7693 u55 55) u89 89) u119 119),Z1031⟩,⟨Z1843,Z4922,Z1843,Z1843⟩,⟨(R u48 Z2406 48),(R (R (R Z6335 u55 55) u77 77) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3260,Z7132,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z277,Z3568,(R Z7455 u77 77),Z277⟩,⟨(R u9 Z1273 9),Z4394,Z7809,(R u9 Z1273 9)⟩,⟨(R Z2002 u55 55),Z5293,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u49 Z2688 49),(R Z6787 u77 77),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3764,Z7531,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1484,Z4600,Z1484,Z1484⟩,⟨(R u74 Z2169 74),Z5444,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2962,Z6895,Z2962,Z2962⟩⟩,⟨⟨Z894,Z4018,(R (R Z7636 u85 85) u89 89),Z894⟩,⟨(R u96 Z1644 96),Z4790,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2307,Z5714,Z2307,Z2307⟩,⟨Z3121,Z7025,Z3121,Z3121⟩⟩,⟨⟨Z1100,Z4198,(R Z7709 u89 89),Z1100⟩,⟨Z1865,Z5066,Z1865,Z1865⟩,⟨(R u48 Z2456 48),Z6411,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3335,(R (R Z7163 u55 55) u119 119),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z310,Z3620,(R Z7474 u77 77),Z310⟩,⟨(R u74 Z1352 74),Z4446,Z7831,(R u74 Z1352 74)⟩,⟨(R u48 Z2038 48),Z5330,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2762,Z6808,Z2762,Z2762⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z3826,Z7550,(R u75 (R u74 Z593 74) 75)⟩,⟨(R u32 Z1532 32),Z4652,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2212 u11 11),Z5511,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z2999,(R Z6945 u77 77),Z2999,Z2999⟩⟩,⟨⟨Z967,Z4066,(R Z7655 u85 85),Z967⟩,⟨(R (R Z1733 u33 33) u50 50),Z4826,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R Z2343 u77 77),Z5784,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3155,(R Z7077 u77 77),Z3155,Z3155⟩⟩,⟨⟨Z1141,Z4242,(R Z7725 u89 89),Z1141⟩,⟨Z1918,Z5136,Z1918,Z1918⟩,⟨(R u112 Z2478 112),(R Z6511 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3394,(R Z7405 u77 77),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3467,(R (R Z7427 u77 77) u85 85),Z159⟩,⟨(R (R Z1200 u85 85) u119 119),Z4302,Z7754,(R (R Z1200 u85 85) u119 119)⟩,⟨Z1956,Z5186,Z1956,Z1956⟩,⟨(R u113 Z2604 113),(R (R Z6638 u55 55) u119 119),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z377,Z3674,(R (R Z7497 u55 55) u119 119),Z377⟩,⟨(R u32 Z1418 32),Z4516,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2084,Z5381,Z2084,Z2084⟩,⟨Z2882,(R Z6836 u89 89),Z2882,Z2882⟩⟩,⟨⟨(R Z694 u10 10),Z3869,(R Z7586 u89 89),(R Z694 u10 10)⟩,⟨(R u32 Z1577 32),Z4716,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2243 48),Z5586,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3051,(R Z6975 u85 85),Z3051,Z3051⟩⟩,⟨⟨Z1016,Z4122,(R Z7681 u85 85),Z1016⟩,⟨(R Z1813 u67 67),Z4887,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u112 Z2385 112),(R Z6041 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3210,(R Z7117 u85 85),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3521,(R (R Z7443 u77 77) u89 89),(R u65 Z233 65)⟩,⟨(R u96 Z1238 96),Z4352,Z7784,(R u96 Z1238 96)⟩,⟨Z1975,Z5242,Z1975,Z1975⟩,⟨Z2663,(R Z6737 u89 89),Z2663,Z2663⟩⟩,⟨⟨Z404,Z3733,(R Z7517 u89 89),Z404⟩,⟨(R u96 Z1456 96),Z4564,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2136,Z5406,Z2136,Z2136⟩,⟨(R u49 Z2911 49),Z6868,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z777,Z3974,Z7618,Z777⟩,⟨Z1624,Z4761,Z1624,Z1624⟩,⟨(R u112 Z2281 112),Z5658,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3103,Z6996,Z3103,Z3103⟩⟩,⟨⟨Z1037,Z4164,(R Z7697 u89 89),Z1037⟩,⟨Z1848,Z4929,Z1848,Z1848⟩,⟨(R u48 Z2410 48),Z6349,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7140,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z287,Z3579,(R Z7459 u77 77),Z287⟩,⟨Z1312,Z4410,(R (R Z7813 u55 55) u119 119),Z1312⟩,⟨Z2016,Z5302,Z2016,Z2016⟩,⟨(R u113 Z2712 113),(R Z6792 u77 77),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u75 Z548 75),Z3771,Z7538,(R u75 Z548 75)⟩,⟨Z1490,Z4614,Z1490,Z1490⟩,⟨(R u74 Z2177 74),Z5454,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z2970 u50 50),(R Z6932 u77 77),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4034,(R (R Z7640 u85 85) u89 89),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1649 96),Z4799,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2313,Z5743,Z2313,Z2313⟩,⟨Z3131,(R (R Z7031 u55 55) u119 119),Z3131,Z3131⟩⟩,⟨⟨Z1105,Z4212,(R Z7713 u89 89),Z1105⟩,⟨Z1869,Z5072,Z1869,Z1869⟩,⟨(R u48 Z2461 48),(R (R Z6436 u55 55) u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3351,(R (R Z7167 u55 55) u119 119),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z328,Z3639,(R Z7478 u77 77),Z328⟩,⟨Z1369,Z4458,(R (R Z7837 u55 55) u119 119),Z1369⟩,⟨(R u48 Z2045 48),Z5339,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2774,(R (R Z6814 u55 55) u119 119),Z2774,Z2774⟩⟩,⟨⟨(R u75 Z600 75),Z3831,(R (R Z7557 u55 55) u119 119),(R u75 Z600 75)⟩,⟨(R u96 Z1546 96),Z4666,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u75 Z2219 75),Z5522,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3011,Z6950,Z3011,Z3011⟩⟩,⟨⟨(R Z986 u67 67),Z4078,(R Z7659 u85 85),(R Z986 u67 67)⟩,⟨Z1749,Z4837,Z1749,Z1749⟩,⟨(R Z2347 u77 77),Z5826,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3163,(R Z7081 u77 77),Z3163,Z3163⟩⟩,⟨⟨(R Z1145 u85 85),Z4254,(R (R (R Z7729 u55 55) u89 89) u119 119),(R Z1145 u85 85)⟩,⟨Z1923,Z5146,Z1923,Z1923⟩,⟨(R u112 Z2485 112),(R Z6529 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3432,(R Z7409 u77 77),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3493,(R (R Z7431 u77 77) u85 85),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1209 32),Z4318,Z7762,(R u32 Z1209 32)⟩,⟨Z1960,Z5194,Z1960,Z1960⟩,⟨(R u113 Z2617 113),Z6717,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z382,Z3684,(R Z7504 u85 85),Z382⟩,⟨(R u32 Z1425 32),Z4530,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u9 Z2090 9),Z5389,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z2890 u119 119),Z6842,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R u74 Z715 74),Z3875,(R (R Z7593 u55 55) u119 119),(R u74 Z715 74)⟩,⟨(R u32 Z1581 32),Z4730,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2253 48),Z5592,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3077,(R Z6980 u85 85),Z3077,Z3077⟩⟩,⟨⟨Z1021,Z4134,(R Z7685 u85 85),Z1021⟩,⟨Z1818,Z4907,Z1818,Z1818⟩,⟨(R u112 Z2389 112),Z6149,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3234,(R Z7121 u89 89),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z262,Z3528,(R Z7447 u77 77),Z262⟩,⟨(R u96 Z1245 96),Z4366,Z7794,(R u96 Z1245 96)⟩,⟨Z1984,Z5266,Z1984,Z1984⟩,⟨Z2674,Z6743,Z2674,Z2674⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z3741,(R Z7521 u89 89),(R u9 (R u1 Z426 1) 9)⟩,⟨Z1466,Z4574,Z1466,Z1466⟩,⟨Z2150,Z5417,Z2150,Z2150⟩,⟨(R u113 Z2927 113),Z6872,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3986,(R (R Z7627 u55 55) u119 119),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1634 32),Z4769,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2292,Z5680,Z2292,Z2292⟩,⟨Z3108,(R (R Z7005 u55 55) u119 119),Z3108,Z3108⟩⟩,⟨⟨Z1041,Z4174,(R (R (R Z7701 u55 55) u89 89) u119 119),Z1041⟩,⟨Z1853,Z4948,Z1853,Z1853⟩,⟨(R u112 Z2430 112),(R Z6359 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7145,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3595,(R Z7465 u77 77),(R Z294 u66 66)⟩,⟨(R Z1328 u10 10),Z4426,Z7818,(R Z1328 u10 10)⟩,⟨Z2025,Z5306,Z2025,Z2025⟩,⟨Z2748,Z6796,Z2748,Z2748⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3794,(R (R Z7542 u55 55) u119 119),(R u75 (R Z561 u73 73) 75)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z4626,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u74 Z2182 74),Z5467,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2984,(R Z6936 u77 77),Z2984,Z2984⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4046,(R Z7644 u85 85),(R (R Z933 u66 66) u114 114)⟩,⟨(R u96 Z1655 96),Z4804,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2319,Z5754,Z2319,Z2319⟩,⟨Z3135,(R Z7068 u77 77),Z3135,Z3135⟩⟩,⟨⟨Z1119,Z4220,(R Z7717 u89 89),Z1119⟩,⟨Z1874,Z5083,Z1874,Z1874⟩,⟨(R u48 Z2469 48),(R Z6475 u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3375,Z7171,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z335,Z3645,(R Z7482 u77 77),Z335⟩,⟨Z1382,Z4474,(R (R Z7843 u55 55) u119 119),Z1382⟩,⟨(R u112 Z2058 112),Z5353,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2781 u114 114),(R (R Z6818 u85 85) u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R u9 Z619 9),Z3848,(R (R Z7563 u55 55) u119 119),(R u9 Z619 9)⟩,⟨(R u96 Z1556 96),Z4678,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2226,Z5547,Z2226,Z2226⟩,⟨(R Z3025 u51 51),(R (R Z6955 u55 55) u119 119),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z991,Z4088,(R Z7664 u85 85),Z991⟩,⟨(R (R Z1763 u66 66) u114 114),Z4848,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2351 48),Z5848,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3181,Z7089,Z3181,Z3181⟩⟩,⟨⟨Z1149,Z4270,Z7736,Z1149⟩,⟨Z1930,Z5160,Z1930,Z1930⟩,⟨(R u113 Z2511 113),(R (R Z6553 u55 55) u119 119),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3437,(R Z7413 u77 77),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3500,(R (R Z7435 u77 77) u89 89),Z187⟩,⟨(R u32 Z1216 32),Z4332,Z7767,(R u32 Z1216 32)⟩,⟨Z1967,Z5202,Z1967,Z1967⟩,⟨Z2646,Z6722,Z2646,Z2646⟩⟩,⟨⟨Z389,Z3710,(R (R (R Z7508 u55 55) u85 85) u119 119),Z389⟩,⟨(R u32 Z1432 32),Z4542,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u9 Z2099 9),Z5395,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R u49 Z2895 49),(R (R Z6852 u55 55) u119 119),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z740,Z3879,Z7603,Z740⟩,⟨(R u96 Z1601 96),Z4736,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2260 48),Z5609,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3082,(R Z6984 u89 89),Z3082,Z3082⟩⟩,⟨⟨Z1025,Z4146,(R Z7689 u89 89),Z1025⟩,⟨Z1822,Z4913,Z1822,Z1822⟩,⟨(R u48 Z2402 48),(R (R Z6307 u77 77) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3250,(R Z7125 u89 89),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3559,(R Z7451 u77 77),(R (R Z270 u2 2) u5 5)⟩,⟨(R u9 Z1257 9),Z4382,(R (R Z7799 u55 55) u119 119),(R u9 Z1257 9)⟩,⟨Z1995,Z5277,Z1995,Z1995⟩,⟨(R Z2678 u114 114),(R (R Z6781 u77 77) u85 85),(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R u74 Z504 74),Z3760,Z7525,(R u74 Z504 74)⟩,⟨Z1480,Z4586,Z1480,Z1480⟩,⟨(R Z2162 u10 10),Z5430,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2946,(R Z6886 u77 77),Z2946,Z2946⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4002,Z7632,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1639 32),Z4777,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2303,Z5691,Z2303,Z2303⟩,⟨Z3115,Z7015,Z3115,Z3115⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4184,(R Z7705 u89 89),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1858,Z5019,Z1858,Z1858⟩,⟨(R u112 Z2434 112),(R (R Z6386 u55 55) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3322,Z7157,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3616,(R (R (R Z7470 u55 55) u77 77) u119 119),(R Z299 u66 66)⟩,⟨(R u74 Z1347 74),Z4436,(R (R Z7827 u55 55) u119 119),(R u74 Z1347 74)⟩,⟨(R Z2029 u119 119),Z5317,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z2755 u50 50),(R (R Z6802 u55 55) u119 119),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z3813,Z7546,(R (R Z587 u10 10) u11 11)⟩,⟨(R u32 Z1522 32),Z4638,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2197,Z5476,Z2197,Z2197⟩,⟨(R Z2993 u114 114),(R Z6941 u77 77),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4056,(R Z7649 u85 85),(R (R Z958 u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4816,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2332,Z5766,Z2332,Z2332⟩,⟨Z3147,(R Z7072 u77 77),Z3147,Z3147⟩⟩,⟨⟨Z1137,Z4230,(R Z7721 u89 89),Z1137⟩,⟨(R (R Z1897 u5 5) u33 33),Z5100,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u112 Z2474 112),(R Z6499 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3385,(R Z7401 u77 77),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3656,(R Z7486 u77 77),(R Z347 u67 67)⟩,⟨(R u75 Z1396 75),Z4486,(R (R Z7849 u55 55) u119 119),(R u75 Z1396 75)⟩,⟨(R u112 Z2067 112),Z5361,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2786 u114 114),(R Z6828 u85 85),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u9 Z625 9),Z3859,(R Z7578 u89 89),(R u9 Z625 9)⟩,⟨(R u96 Z1560 96),Z4690,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u75 Z2230 75),Z5558,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3033,Z6966,Z3033,Z3033⟩⟩,⟨⟨Z997,Z4098,(R (R (R Z7669 u55 55) u85 85) u119 119),Z997⟩,⟨(R (R Z1787 u3 3) u33 33),Z4861,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2361 48),Z5871,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3190,Z7101,Z3190,Z3190⟩⟩,⟨⟨(R Z1172 u55 55),Z4280,Z7741,(R Z1172 u55 55)⟩,⟨Z1941,Z5170,Z1941,Z1941⟩,⟨(R u113 Z2515 113),Z6561,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3454,(R Z7418 u77 77),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3462,(R (R Z7424 u77 77) u85 85),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4294,(R (R Z7750 u55 55) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1953,Z5183,Z1953,Z1953⟩,⟨(R u113 Z2520 113),(R (R Z6613 u55 55) u119 119),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z353,Z3668,Z7491,Z353⟩,⟨(R Z1408 u89 89),Z4506,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2076 112),Z5376,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2866,(R Z6833 u89 89),Z2866,Z2866⟩⟩,⟨⟨(R u9 Z637 9),Z3864,(R Z7583 u89 89),(R u9 Z637 9)⟩,⟨(R u32 Z1574 32),Z4706,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u75 Z2235 75),Z5575,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3046,(R Z6972 u85 85),Z3046,Z3046⟩⟩,⟨⟨Z1010,Z4114,(R Z7676 u85 85),Z1010⟩,⟨Z1797,Z4867,Z1797,Z1797⟩,⟨(R u112 Z2376 112),Z5977,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3205,(R Z7112 u85 85),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3515,(R (R (R (R Z7440 u55 55) u77 77) u89 89) u119 119),(R Z193 u66 66)⟩,⟨(R u96 Z1232 96),Z4344,Z7780,(R u96 Z1232 96)⟩,⟨Z1972,Z5217,Z1972,Z1972⟩,⟨(R (R Z2652 u50 50) u51 51),Z6734,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z400,Z3718,(R Z7514 u89 89),Z400⟩,⟨(R u96 Z1450 96),Z4556,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2133 u73 73),Z5401,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u49 Z2907 49),Z6863,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u75 Z768 75),Z3884,(R (R Z7614 u55 55) u119 119),(R u75 Z768 75)⟩,⟨(R u96 Z1606 96),Z4744,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2275 112),Z5620,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3099,(R Z6990 u89 89),Z3099,Z3099⟩⟩,⟨⟨Z1034,Z4158,(R Z7694 u89 89),Z1034⟩,⟨Z1845,Z4923,Z1845,Z1845⟩,⟨(R u48 Z2407 48),(R (R (R Z6336 u55 55) u77 77) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R Z3261 u119 119),(R (R Z7133 u55 55) u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨Z281,Z3572,(R Z7456 u77 77),Z281⟩,⟨(R Z1276 u17 17),Z4398,Z7810,(R Z1276 u17 17)⟩,⟨Z2007,Z5294,Z2007,Z2007⟩,⟨(R u49 Z2698 49),(R Z6788 u77 77),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3765,Z7533,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1485,Z4602,Z1485,Z1485⟩,⟨Z2170,Z5445,Z2170,Z2170⟩,⟨Z2965,Z6896,Z2965,Z2965⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4022,(R (R Z7637 u85 85) u89 89),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z4791,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2310,Z5720,Z2310,Z2310⟩,⟨Z3124,(R (R Z7027 u55 55) u119 119),Z3124,Z3124⟩⟩,⟨⟨Z1101,Z4202,(R Z7710 u89 89),Z1101⟩,⟨Z1866,Z5068,Z1866,Z1866⟩,⟨(R u48 Z2457 48),Z6425,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3337,Z7164,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z320,Z3632,(R (R (R Z7475 u55 55) u77 77) u119 119),Z320⟩,⟨(R u74 Z1353 74),Z4450,Z7832,(R u74 Z1353 74)⟩,⟨(R u48 Z2039 48),Z5333,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2764,Z6809,Z2764,Z2764⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z3827,Z7551,(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1533 32),Z4654,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2214 u11 11),Z5512,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3005,(R Z6947 u85 85),Z3005,Z3005⟩⟩,⟨⟨Z971,Z4068,(R (R (R Z7656 u55 55) u85 85) u119 119),Z971⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z4828,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R Z2344 u77 77),Z5797,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3156,(R (R (R Z7078 u55 55) u77 77) u119 119),Z3156,Z3156⟩⟩,⟨⟨(R Z1142 u85 85),Z4246,(R Z7726 u89 89),(R Z1142 u85 85)⟩,⟨Z1919,Z5137,Z1919,Z1919⟩,⟨(R u112 Z2480 112),(R (R (R Z6517 u55 55) u89 89) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3395,(R Z7406 u77 77),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3488,(R (R Z7428 u77 77) u85 85),Z160⟩,⟨Z1201,Z4306,(R (R Z7755 u55 55) u119 119),Z1201⟩,⟨Z1957,Z5188,Z1957,Z1957⟩,⟨(R u113 Z2605 113),(R (R Z6639 u55 55) u119 119),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z378,Z3675,(R (R Z7501 u85 85) u89 89),Z378⟩,⟨(R u32 Z1419 32),Z4518,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2086,Z5383,Z2086,Z2086⟩,⟨Z2885,(R Z6837 u89 89),Z2885,Z2885⟩⟩,⟨⟨Z695,Z3870,(R Z7587 u89 89),Z695⟩,⟨(R u32 Z1578 32),Z4718,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2247 48),Z5588,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3052,(R Z6977 u85 85),Z3052,Z3052⟩⟩,⟨⟨Z1017,Z4124,(R (R (R Z7682 u55 55) u85 85) u119 119),Z1017⟩,⟨(R Z1814 u67 67),Z4899,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u112 Z2386 112),(R Z6054 u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3211,(R Z7118 u89 89),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3524,(R Z7444 u77 77),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1241 96),Z4354,(R (R Z7787 u55 55) u119 119),(R u96 Z1241 96)⟩,⟨Z1976,Z5251,Z1976,Z1976⟩,⟨Z2671,Z6739,Z2671,Z2671⟩⟩,⟨⟨Z405,Z3735,(R (R (R Z7518 u55 55) u89 89) u119 119),Z405⟩,⟨(R u96 Z1457 96),Z4566,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2138,Z5407,Z2138,Z2138⟩,⟨(R u49 Z2913 49),Z6869,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3976,(R (R Z7619 u55 55) u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1628 32),Z4764,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2285 112),Z5671,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3104,(R (R Z6997 u55 55) u119 119),Z3104,Z3104⟩⟩,⟨⟨Z1038,Z4166,(R Z7698 u89 89),Z1038⟩,⟨Z1850,Z4932,Z1850,Z1850⟩,⟨(R u48 Z2411 48),Z6351,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7141 u55 55) u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z288,Z3589,(R Z7460 u77 77),Z288⟩,⟨Z1316,Z4414,(R (R Z7814 u55 55) u119 119),Z1316⟩,⟨Z2018,Z5303,Z2018,Z2018⟩,⟨(R u113 Z2713 113),Z6793,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u75 Z557 75),Z3773,Z7539,(R u75 Z557 75)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z4616,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u74 Z2178 74),Z5459,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z2971 u50 50),(R Z6933 u77 77),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z920,Z4038,(R (R Z7641 u85 85) u89 89),Z920⟩,⟨(R u96 Z1650 96),Z4801,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2314,Z5744,Z2314,Z2314⟩,⟨Z3132,(R (R Z7032 u55 55) u119 119),Z3132,Z3132⟩⟩,⟨⟨Z1107,Z4214,(R (R (R Z7714 u55 55) u89 89) u119 119),Z1107⟩,⟨Z1870,Z5076,Z1870,Z1870⟩,⟨(R u48 Z2464 48),(R (R Z6449 u85 85) u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3352,(R (R Z7168 u55 55) u119 119),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z329,Z3641,(R (R (R Z7479 u55 55) u77 77) u119 119),Z329⟩,⟨Z1371,Z4462,(R (R Z7838 u55 55) u119 119),Z1371⟩,⟨(R u48 Z2047 48),Z5342,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2775,Z6815,Z2775,Z2775⟩⟩,⟨⟨(R u75 Z601 75),Z3832,Z7560,(R u75 Z601 75)⟩,⟨(R u96 Z1547 96),Z4668,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2223,Z5523,Z2223,Z2223⟩,⟨Z3018,Z6951,Z3018,Z3018⟩⟩,⟨⟨(R Z988 u67 67),Z4080,(R Z7660 u85 85),(R Z988 u67 67)⟩,⟨(R Z1759 u114 114),Z4839,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2348,Z5827,Z2348,Z2348⟩,⟨Z3168,Z7082,Z3168,Z3168⟩⟩,⟨⟨(R Z1146 u85 85),Z4258,(R Z7730 u89 89),(R Z1146 u85 85)⟩,⟨Z1924,Z5147,Z1924,Z1924⟩,⟨(R u112 Z2487 112),Z6533,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3433,(R Z7410 u77 77),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3495,(R (R Z7432 u77 77) u85 85),Z184⟩,⟨(R u32 Z1210 32),Z4322,(R (R Z7763 u55 55) u119 119),(R u32 Z1210 32)⟩,⟨Z1962,Z5198,Z1962,Z1962⟩,⟨(R Z2626 u119 119),Z6718,(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z383,Z3703,(R Z7505 u85 85),Z383⟩,⟨(R u32 Z1426 32),Z4534,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u9 Z2093 9),Z5390,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z2891 u119 119),(R (R Z6844 u55 55) u119 119),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R u74 Z716 74),Z3876,Z7595,(R u74 Z716 74)⟩,⟨(R u32 Z1582 32),Z4732,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2254 48),Z5597,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3078,(R Z6981 u85 85),Z3078,Z3078⟩⟩,⟨⟨Z1022,Z4136,(R Z7686 u85 85),Z1022⟩,⟨Z1819,Z4910,Z1819,Z1819⟩,⟨(R u112 Z2390 112),(R (R Z6153 u55 55) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R Z3235 u55 55),(R Z7122 u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z263,Z3533,(R Z7448 u77 77),Z263⟩,⟨(R u96 Z1247 96),Z4370,Z7795,(R u96 Z1247 96)⟩,⟨Z1988,Z5267,Z1988,Z1988⟩,⟨(R Z2675 u114 114),(R (R Z6744 u55 55) u119 119),(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨(R u74 Z497 74),Z3756,Z7522,(R u74 Z497 74)⟩,⟨Z1474,Z4578,Z1474,Z1474⟩,⟨Z2153,Z5421,Z2153,Z2153⟩,⟨(R u113 Z2930 113),Z6877,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3990,(R (R Z7628 u55 55) u119 119),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1636 32),Z4771,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2295,Z5685,Z2295,Z2295⟩,⟨Z3109,Z7009,Z3109,Z3109⟩⟩,⟨⟨Z1044,Z4176,(R Z7702 u89 89),Z1044⟩,⟨Z1854,Z4950,Z1854,Z1854⟩,⟨(R u112 Z2431 112),Z6361,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7148 u55 55) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3613,(R Z7467 u77 77),(R Z295 u66 66)⟩,⟨Z1329,Z4430,(R (R Z7819 u55 55) u119 119),Z1329⟩,⟨(R Z2026 u119 119),Z5308,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2749,Z6797,Z2749,Z2749⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3799,Z7543,(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1519,Z4628,Z1519,Z1519⟩,⟨Z2183,Z5472,Z2183,Z2183⟩,⟨Z2985,(R Z6937 u77 77),Z2985,Z2985⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4050,(R Z7645 u85 85),(R (R Z934 u66 66) u114 114)⟩,⟨(R u96 Z1658 96),Z4806,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2326,Z5757,Z2326,Z2326⟩,⟨Z3139,(R Z7069 u77 77),Z3139,Z3139⟩⟩,⟨⟨Z1121,Z4222,(R Z7718 u89 89),Z1121⟩,⟨Z1879,Z5086,Z1879,Z1879⟩,⟨(R u48 Z2471 48),(R (R (R Z6477 u55 55) u85 85) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3378,Z7172,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z336,Z3647,(R (R (R Z7483 u55 55) u77 77) u119 119),Z336⟩,⟨(R Z1385 u11 11),Z4476,(R (R Z7845 u55 55) u119 119),(R Z1385 u11 11)⟩,⟨(R u112 Z2061 112),Z5354,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2782 u114 114),(R Z6820 u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z621,Z3852,Z7565,Z621⟩,⟨(R u96 Z1557 96),Z4682,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2227,Z5549,Z2227,Z2227⟩,⟨Z3030,Z6957,Z3030,Z3030⟩⟩,⟨⟨Z992,Z4090,(R Z7665 u85 85),Z992⟩,⟨Z1765,Z4849,Z1765,Z1765⟩,⟨(R u48 Z2352 48),Z5849,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3182,Z7090,Z3182,Z3182⟩⟩,⟨⟨Z1154,Z4274,(R (R Z7737 u55 55) u119 119),Z1154⟩,⟨Z1931,Z5163,Z1931,Z1931⟩,⟨(R u113 Z2512 113),(R (R Z6554 u55 55) u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3439,(R Z7414 u77 77),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3501,(R (R Z7436 u77 77) u89 89),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1218 32),Z4334,Z7768,(R u32 Z1218 32)⟩,⟨Z1968,Z5203,Z1968,Z1968⟩,⟨Z2647,Z6725,Z2647,Z2647⟩⟩,⟨⟨Z391,Z3712,(R Z7509 u85 85),Z391⟩,⟨(R u96 Z1440 96),Z4546,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u9 Z2102 9),Z5396,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R u49 Z2898 49),Z6857,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z747 u11 11),Z3880,Z7605,(R Z747 u11 11)⟩,⟨(R u96 Z1602 96),Z4737,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2261 48),Z5610,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3087,(R Z6985 u89 89),Z3087,Z3087⟩⟩,⟨⟨Z1028,Z4150,(R Z7690 u89 89),Z1028⟩,⟨Z1826,Z4915,Z1826,Z1826⟩,⟨(R u48 Z2403 48),(R Z6315 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3253,(R Z7126 u89 89),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3561,(R Z7452 u77 77),(R (R Z272 u2 2) u5 5)⟩,⟨(R u9 Z1260 9),Z4384,Z7802,(R u9 Z1260 9)⟩,⟨(R Z1998 u55 55),Z5280,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2681,(R (R Z6782 u77 77) u89 89),Z2681,Z2681⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3761,Z7526,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1481,Z4590,Z1481,Z1481⟩,⟨Z2164,Z5431,Z2164,Z2164⟩,⟨Z2952,Z6887,Z2952,Z2952⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4006,(R (R Z7633 u85 85) u89 89),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1640 32),Z4779,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2304,Z5692,Z2304,Z2304⟩,⟨Z3117,Z7017,Z3117,Z3117⟩⟩,⟨⟨Z1095,Z4186,(R Z7706 u89 89),Z1095⟩,⟨Z1859,Z5052,Z1859,Z1859⟩,⟨(R u112 Z2435 112),(R (R Z6387 u55 55) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3326,Z7158,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z300,Z3617,(R Z7471 u77 77),Z300⟩,⟨(R u74 Z1349 74),Z4438,(R (R Z7828 u55 55) u119 119),(R u74 Z1349 74)⟩,⟨Z2030,Z5318,Z2030,Z2030⟩,⟨(R Z2756 u50 50),Z6804,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3816,Z7547,(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1523 32),Z4642,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2203,Z5477,Z2203,Z2203⟩,⟨(R Z2994 u114 114),(R (R (R Z6942 u55 55) u77 77) u119 119),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4058,(R Z7651 u85 85),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4817,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2333,Z5772,Z2333,Z2333⟩,⟨Z3152,(R Z7073 u77 77),Z3152,Z3152⟩⟩,⟨⟨Z1138,Z4232,(R Z7722 u89 89),Z1138⟩,⟨Z1899,Z5108,Z1899,Z1899⟩,⟨(R u112 Z2475 112),(R Z6501 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3388,(R Z7402 u77 77),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z3660,(R Z7487 u77 77),(R Z348 u67 67)⟩,⟨(R u75 Z1403 75),Z4490,(R (R Z7850 u55 55) u119 119),(R u75 Z1403 75)⟩,⟨(R u112 Z2070 112),Z5362,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2840,(R Z6829 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z628,Z3860,(R Z7579 u89 89),Z628⟩,⟨(R u96 Z1561 96),Z4692,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u75 Z2231 75),Z5564,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3034,(R (R Z6967 u55 55) u119 119),Z3034,Z3034⟩⟩,⟨⟨Z999,Z4102,(R Z7670 u85 85),Z999⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z4862,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2362 48),Z5879,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3191,(R (R Z7103 u55 55) u119 119),Z3191,Z3191⟩⟩,⟨⟨(R Z1173 u55 55),Z4282,(R (R Z7744 u55 55) u119 119),(R Z1173 u55 55)⟩,⟨Z1943,Z5173,Z1943,Z1943⟩,⟨(R u113 Z2516 113),Z6569,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3455,(R (R (R Z7419 u55 55) u77 77) u119 119),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3463,(R (R Z7425 u77 77) u85 85),Z141⟩,⟨(R (R Z1197 u85 85) u119 119),Z4296,Z7752,(R (R Z1197 u85 85) u119 119)⟩,⟨Z1954,Z5184,Z1954,Z1954⟩,⟨(R (R u113 Z2521 113) u114 114),Z6625,(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩⟩,⟨⟨Z354,Z3670,Z7492,Z354⟩,⟨Z1413,Z4510,Z1413,Z1413⟩,⟨Z2079,Z5378,Z2079,Z2079⟩,⟨Z2878,(R Z6834 u89 89),Z2878,Z2878⟩⟩,⟨⟨Z671,Z3866,(R (R (R Z7584 u55 55) u89 89) u119 119),Z671⟩,⟨(R u32 Z1575 32),Z4710,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2236,Z5576,Z2236,Z2236⟩,⟨Z3047,(R Z6973 u85 85),Z3047,Z3047⟩⟩,⟨⟨Z1014,Z4116,(R (R (R Z7678 u55 55) u85 85) u119 119),Z1014⟩,⟨Z1799,Z4881,Z1799,Z1799⟩,⟨(R u112 Z2377 112),Z6005,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3207,(R (R (R Z7114 u55 55) u85 85) u119 119),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3517,(R (R Z7441 u77 77) u89 89),(R u65 Z221 65)⟩,⟨(R u96 Z1235 96),Z4346,Z7781,(R u96 Z1235 96)⟩,⟨Z1973,Z5230,Z1973,Z1973⟩,⟨Z2659,Z6735,Z2659,Z2659⟩⟩,⟨⟨Z401,Z3719,(R Z7515 u89 89),Z401⟩,⟨(R u96 Z1451 96),Z4558,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2134 u73 73),Z5402,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u49 Z2908 49),(R (R Z6865 u55 55) u119 119),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z770,Z3885,Z7615,Z770⟩,⟨(R u96 Z1607 96),Z4746,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2279 112),Z5624,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3100,(R Z6991 u89 89),Z3100,Z3100⟩⟩,⟨⟨Z1035,Z4160,(R Z7695 u89 89),Z1035⟩,⟨Z1846,Z4926,Z1846,Z1846⟩,⟨(R u48 Z2408 48),(R Z6345 u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R Z3262 u119 119),Z7137,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨Z282,Z3575,(R (R (R Z7457 u55 55) u77 77) u119 119),Z282⟩,⟨Z1307,Z4402,Z7811,Z1307⟩,⟨Z2010,Z5298,Z2010,Z2010⟩,⟨(R u49 Z2699 49),(R (R (R Z6789 u55 55) u77 77) u119 119),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u75 Z544 75),Z3767,Z7534,(R u75 Z544 75)⟩,⟨Z1486,Z4606,Z1486,Z1486⟩,⟨(R u74 Z2171 74),Z5447,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z2967 u50 50),(R (R Z6897 u55 55) u119 119),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4026,(R (R Z7638 u85 85) u89 89),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1646 96),Z4792,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2311,Z5727,Z2311,Z2311⟩,⟨Z3127,Z7028,Z3127,Z3127⟩⟩,⟨⟨Z1102,Z4206,(R Z7711 u89 89),Z1102⟩,⟨Z1867,Z5069,Z1867,Z1867⟩,⟨(R u48 Z2458 48),Z6429,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3339,Z7165,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3633,(R Z7476 u77 77),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1355 u89 89),Z4452,(R (R Z7833 u55 55) u119 119),(R Z1355 u89 89)⟩,⟨(R u48 Z2041 48),Z5334,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2768,Z6810,Z2768,Z2768⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z3829,Z7552,(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1534 32),Z4658,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2217,Z5514,Z2217,Z2217⟩,⟨Z3006,(R Z6948 u89 89),Z3006,Z3006⟩⟩,⟨⟨(R Z983 u67 67),Z4070,(R Z7657 u85 85),(R Z983 u67 67)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z4829,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R Z2345 u77 77),Z5800,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3157,(R Z7079 u77 77),Z3157,Z3157⟩⟩,⟨⟨(R Z1143 u85 85),Z4248,(R (R (R Z7727 u55 55) u89 89) u119 119),(R Z1143 u85 85)⟩,⟨Z1920,Z5140,Z1920,Z1920⟩,⟨(R u112 Z2481 112),(R (R (R Z6518 u55 55) u89 89) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3397,(R (R (R Z7407 u55 55) u77 77) u119 119),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3489,(R (R Z7429 u77 77) u85 85),Z161⟩,⟨(R u32 Z1203 32),Z4310,(R (R Z7759 u55 55) u119 119),(R u32 Z1203 32)⟩,⟨Z1958,Z5189,Z1958,Z1958⟩,⟨(R u113 Z2615 113),Z6645,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z379,Z3677,(R Z7502 u85 85),Z379⟩,⟨(R u32 Z1420 32),Z4522,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u9 Z2087 9),Z5384,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z2887 u119 119),(R Z6838 u89 89),(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨(R Z697 u10 10),Z3873,Z7591,(R Z697 u10 10)⟩,⟨(R u32 Z1579 32),Z4722,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2248 48),Z5589,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3054,(R (R (R Z6978 u55 55) u85 85) u119 119),Z3054,Z3054⟩⟩,⟨⟨Z1018,Z4126,(R (R (R Z7683 u55 55) u85 85) u119 119),Z1018⟩,⟨(R Z1815 u67 67),Z4904,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u112 Z2387 112),(R Z6057 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R Z3232 u55 55),(R Z7119 u89 89),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩⟩,⟨⟨⟨Z247,Z3525,(R Z7445 u77 77),Z247⟩,⟨(R u96 Z1242 96),Z4358,Z7789,(R u96 Z1242 96)⟩,⟨Z1977,Z5253,Z1977,Z1977⟩,⟨Z2672,Z6740,Z2672,Z2672⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3738,(R Z7519 u89 89),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1458 96),Z4568,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2141,Z5413,Z2141,Z2141⟩,⟨(R u113 Z2921 113),(R (R Z6870 u55 55) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3978,(R (R Z7623 u55 55) u119 119),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1630 32),Z4766,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2286 112),Z5673,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3105,Z6998,Z3105,Z3105⟩⟩,⟨⟨Z1039,Z4168,(R Z7699 u89 89),Z1039⟩,⟨Z1851,Z4935,Z1851,Z1851⟩,⟨(R u112 Z2428 112),(R Z6355 u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7142,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z289,Z3591,(R Z7463 u77 77),Z289⟩,⟨Z1322,Z4418,Z7816,Z1322⟩,⟨Z2021,Z5304,Z2021,Z2021⟩,⟨(R u113 Z2724 113),(R Z6794 u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3774,Z7540,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R (R Z1514 u85 85) u89 89),Z4618,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u74 Z2180 74),Z5464,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2973,(R (R Z6934 u77 77) u85 85),Z2973,Z2973⟩⟩,⟨⟨(R Z931 u114 114),Z4042,(R (R Z7642 u85 85) u89 89),(R Z931 u114 114)⟩,⟨(R u96 Z1652 96),Z4802,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2315,Z5745,Z2315,Z2315⟩,⟨Z3133,Z7034,Z3133,Z3133⟩⟩,⟨⟨Z1112,Z4216,(R Z7715 u89 89),Z1112⟩,⟨Z1871,Z5080,Z1871,Z1871⟩,⟨(R u48 Z2465 48),(R (R Z6450 u85 85) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3357,(R (R Z7169 u55 55) u119 119),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z330,Z3642,(R Z7480 u77 77),Z330⟩,⟨Z1375,Z4466,(R (R Z7839 u55 55) u119 119),Z1375⟩,⟨(R u48 Z2048 48),Z5343,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2776,Z6816,Z2776,Z2776⟩⟩,⟨⟨(R u74 Z605 74),Z3842,(R (R Z7561 u55 55) u119 119),(R u74 Z605 74)⟩,⟨(R u96 Z1548 96),Z4670,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u75 Z2224 75),Z5525,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3020 u51 51),Z6952,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z989,Z4082,(R Z7662 u85 85),Z989⟩,⟨(R (R Z1761 u66 66) u114 114),Z4840,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2349 48),Z5833,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3176,(R Z7083 u85 85),Z3176,Z3176⟩⟩,⟨⟨Z1147,Z4262,(R Z7731 u89 89),Z1147⟩,⟨Z1925,Z5153,Z1925,Z1925⟩,⟨(R u49 Z2499 49),Z6535,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3434,(R (R Z7411 u77 77) u85 85),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3496,(R (R Z7433 u77 77) u85 85),Z185⟩,⟨(R u32 Z1212 32),Z4326,(R (R Z7764 u55 55) u119 119),(R u32 Z1212 32)⟩,⟨Z1963,Z5200,Z1963,Z1963⟩,⟨Z2628,(R Z6720 u89 89),Z2628,Z2628⟩⟩,⟨⟨Z385,Z3704,(R Z7506 u85 85),Z385⟩,⟨(R u32 Z1430 32),Z4536,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2095,Z5391,Z2095,Z2095⟩,⟨Z2892,Z6850,Z2892,Z2892⟩⟩,⟨⟨(R Z721 u77 77),Z3877,Z7599,(R Z721 u77 77)⟩,⟨(R u96 Z1599 96),Z4733,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2255 48),Z5603,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3080,(R Z6982 u89 89),Z3080,Z3080⟩⟩,⟨⟨Z1023,Z4138,(R Z7687 u85 85),Z1023⟩,⟨Z1820,Z4911,Z1820,Z1820⟩,⟨Z2399,(R (R Z6301 u77 77) u85 85),Z2399,Z2399⟩,⟨(R Z3236 u55 55),(R Z7123 u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z267,Z3536,(R (R (R Z7449 u55 55) u77 77) u119 119),Z267⟩,⟨Z1250,Z4374,Z7796,Z1250⟩,⟨Z1990,Z5272,Z1990,Z1990⟩,⟨(R Z2676 u114 114),Z6745,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨(R u74 Z498 74),Z3758,Z7523,(R u74 Z498 74)⟩,⟨Z1475,Z4582,Z1475,Z1475⟩,⟨(R Z2158 u10 10),Z5422,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u113 Z2933 113),(R (R Z6878 u55 55) u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3994,(R (R Z7629 u55 55) u119 119),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1637 32),Z4773,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2301,Z5686,Z2301,Z2301⟩,⟨Z3111,Z7011,Z3111,Z3111⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4178,(R Z7703 u89 89),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1856,Z5007,Z1856,Z1856⟩,⟨(R u112 Z2432 112),Z6363,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7154 u55 55) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3614,(R Z7468 u77 77),(R Z296 u66 66)⟩,⟨(R Z1330 u10 10),Z4432,(R (R Z7823 u55 55) u119 119),(R Z1330 u10 10)⟩,⟨(R Z2027 u119 119),Z5309,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2750,Z6798,Z2750,Z2750⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3800,Z7544,(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1520 32),Z4630,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2189,Z5473,Z2189,Z2189⟩,⟨Z2988,(R Z6939 u77 77),Z2988,Z2988⟩⟩,⟨⟨Z936,Z4052,(R Z7647 u85 85),Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4812,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2327,Z5759,Z2327,Z2327⟩,⟨Z3141,(R (R Z7070 u77 77) u85 85),Z3141,Z3141⟩⟩,⟨⟨Z1133,Z4226,(R (R (R Z7719 u55 55) u89 89) u119 119),Z1133⟩,⟨(R (R Z1894 u5 5) u33 33),Z5087,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u112 Z2472 112),(R Z6489 u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3380,(R (R Z7399 u77 77) u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z340,Z3649,(R (R (R Z7484 u55 55) u77 77) u119 119),Z340⟩,⟨(R u75 Z1394 75),Z4478,Z7847,(R u75 Z1394 75)⟩,⟨(R u112 Z2064 112),Z5356,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2783 u114 114),(R Z6823 u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z622,Z3854,(R (R Z7567 u85 85) u89 89),Z622⟩,⟨(R u96 Z1558 96),Z4686,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u75 Z2228 75),Z5550,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3031,Z6958,Z3031,Z3031⟩⟩,⟨⟨Z993,Z4092,(R Z7666 u85 85),Z993⟩,⟨Z1770,Z4854,Z1770,Z1770⟩,⟨(R u48 Z2359 48),Z5852,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3184,(R (R Z7091 u55 55) u119 119),Z3184,Z3184⟩⟩,⟨⟨Z1159,Z4276,Z7738,Z1159⟩,⟨Z1934,Z5165,Z1934,Z1934⟩,⟨(R u113 Z2513 113),(R (R Z6555 u55 55) u119 119),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3451,(R Z7415 u77 77),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3505,(R (R Z7437 u77 77) u89 89),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1219 32),Z4336,Z7769,(R u32 Z1219 32)⟩,⟨Z1969,Z5204,Z1969,Z1969⟩,⟨Z2648,Z6726,Z2648,Z2648⟩⟩,⟨⟨Z392,Z3713,(R Z7511 u85 85),Z392⟩,⟨(R u96 Z1444 96),Z4548,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2104 u33 33),Z5397,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u49 Z2901 49),Z6858,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z748,Z3881,(R (R Z7608 u55 55) u119 119),Z748⟩,⟨(R u96 Z1603 96),Z4740,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2269 112),Z5611,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3092,(R Z6987 u89 89),Z3092,Z3092⟩⟩,⟨⟨Z1029,Z4152,(R Z7691 u89 89),Z1029⟩,⟨Z1828,Z4916,Z1828,Z1828⟩,⟨(R u48 Z2404 48),(R (R (R Z6333 u55 55) u77 77) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3256,(R Z7127 u89 89),Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z275,Z3564,(R Z7453 u77 77),Z275⟩,⟨(R u9 Z1264 9),Z4386,(R (R Z7804 u55 55) u119 119),(R u9 Z1264 9)⟩,⟨Z1999,Z5287,Z1999,Z1999⟩,⟨(R u49 Z2686 49),(R Z6783 u77 77),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3762,(R (R Z7527 u55 55) u119 119),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1482,Z4594,Z1482,Z1482⟩,⟨(R u74 Z2166 74),Z5434,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2958,(R Z6890 u89 89),Z2958,Z2958⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4010,(R (R Z7634 u85 85) u89 89),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1642 32),Z4782,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2305,Z5704,Z2305,Z2305⟩,⟨Z3118,(R (R Z7018 u55 55) u119 119),Z3118,Z3118⟩⟩,⟨⟨Z1096,Z4190,(R Z7707 u89 89),Z1096⟩,⟨Z1860,Z5058,Z1860,Z1860⟩,⟨(R u112 Z2436 112),(R (R Z6388 u55 55) u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3328,(R (R Z7159 u55 55) u119 119),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z308,Z3618,(R Z7472 u77 77),Z308⟩,⟨(R u74 Z1350 74),Z4442,(R (R Z7829 u55 55) u119 119),(R u74 Z1350 74)⟩,⟨(R u48 Z2032 48),Z5320,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2757 u50 50),Z6805,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z590 u11 11),Z3817,(R (R Z7548 u55 55) u119 119),(R Z590 u11 11)⟩,⟨(R u32 Z1530 32),Z4646,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2210,Z5480,Z2210,Z2210⟩,⟨(R Z2996 u114 114),(R Z6943 u77 77),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4062,(R Z7652 u85 85),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1712,Z4819,Z1712,Z1712⟩,⟨Z2335,Z5773,Z2335,Z2335⟩,⟨Z3153,(R Z7075 u77 77),Z3153,Z3153⟩⟩,⟨⟨Z1139,Z4234,(R (R (R Z7723 u55 55) u89 89) u119 119),Z1139⟩,⟨Z1901,Z5113,Z1901,Z1901⟩,⟨(R u112 Z2476 112),(R Z6503 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3392,(R Z7403 u77 77),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z3661,(R Z7488 u77 77),(R Z349 u67 67)⟩,⟨Z1404,Z4494,(R (R Z7851 u55 55) u119 119),Z1404⟩,⟨(R u112 Z2071 112),Z5368,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2862 u55 55),(R Z6830 u89 89),(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨(R u9 Z630 9),Z3861,(R Z7580 u89 89),(R u9 Z630 9)⟩,⟨Z1570,Z4694,Z1570,Z1570⟩,⟨Z2232,Z5565,Z2232,Z2232⟩,⟨Z3035,Z6968,Z3035,Z3035⟩⟩,⟨⟨Z1002,Z4104,(R Z7671 u85 85),Z1002⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z4863,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2363 48),Z5955,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3193,Z7106,Z3193,Z3193⟩⟩,⟨⟨Z1180,Z4286,Z7745,Z1180⟩,⟨Z1948,Z5174,Z1948,Z1948⟩,⟨(R u113 Z2517 113),(R (R Z6586 u55 55) u119 119),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3456,(R Z7421 u77 77),Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41236 ok41236)
