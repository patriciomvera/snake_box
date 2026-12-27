import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s20540 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 7527091320773662916632) (lf 2113540) (lf 2113540)) (node (lf 3288719405) (lf 134152364916786) (lf 3288719405) (lf 3288719405)) (lf 121510330785941) (lf 9298289549712696230074)) (node (node (lf 9346855575561) (lf 7379508369780556333096) (lf 9346855575561) (lf 9346855575561)) (lf 135801968418967) (lf 16846119115) (lf 3440925)) (node (node (lf 12550660235) (lf 137448081276936) (lf 12550660235) (lf 12550660235)) (lf 12684992669) (lf 15503777959) (lf 3342701)) (node (node (lf 828759099802173576) (lf 93468555034646) (lf 828759099802173576) (lf 828759099802173576)) (lf 8634058124478159274122) (lf 16846315731) (lf 1144026468625399884))) (node (node (node (lf 110512261177481) (lf 8855337958876459368472) (lf 110512261177481) (lf 110512261177481)) (node (lf 1378133375436881971) (lf 129756465823826) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 119311441748167) (lf 14093884494345342271550)) (node (node (lf 46730922074117) (lf 7822320299542938452008) (lf 46730922074117) (lf 46730922074117)) (lf 12416639157) (lf 14832804045) (lf 3326251)) (node (node (lf 14832607389) (lf 93467883945996) (lf 14832607389) (lf 14832607389)) (lf 12819292319) (lf 62129722466349) (lf 3187075)) (node (node (lf 59926403964941) (lf 135249997512726) (lf 59926403964941) (lf 59926403964941)) (lf 61028197556295) (lf 139104933028021) (lf 6715326495137909162008))) (node (node (node (lf 1155085) (lf 6420223628153316507676) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 137454926381166) (lf 101716973740181) (lf 101716973740181)) (lf 9076798001593970114710) (lf 3260675)) (node (node (lf 30238650343447) (lf 9298086850338686091310) (lf 30238650343447) (lf 30238650343447)) (lf 12685107379) (lf 17114587355) (lf 3408193)) (node (node (lf 999903581552427150) (lf 91268994875406) (lf 999903581552427150) (lf 999903581552427150)) (lf 1663171) (lf 1648379043718479918) (lf 878288798956634136)) (node (node (lf 130304812884109) (lf 111061815083046) (lf 130304812884109) (lf 130304812884109)) (lf 8781650092566125297806) (lf 140204310323383) (lf 6862945483724127797272))) (node (node (node (lf 25840603766799) (lf 6715371534432717832222) (lf 25840603766799) (lf 25840603766799)) (node (lf 34638307680295) (lf 137455463252086) (lf 34638307680295) (lf 34638307680295)) (lf 16711884953) (lf 3211535)) (node (node (lf 10330573028832560971784) (lf 76974940848136) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 4094124077) (lf 1777873) (lf 3457357)) (node (node (lf 127005875314855) (lf 93468420816916) (lf 127005875314855) (lf 127005875314855)) (lf 119310502125705) (lf 1657386792661942320) (lf 954870333990141982)) (node (node (lf 131403519221903) (lf 137450362978346) (lf 131403519221903) (lf 131403519221903)) (lf 1728595) (lf 136905573990584) (lf 6715398552731947221016)))) (node (node (node (node (lf 1409359877) (lf 8043600154838469885976) (lf 1409359877) (lf 1409359877)) (node (lf 11879702701) (lf 129755660517446) (lf 11879702701) (lf 11879702701)) (lf 990910679573217428) (lf 139105067245805)) (node (node (lf 79724190736521) (lf 8043591156435308150824) (lf 79724190736521) (lf 79724190736521)) (lf 135801968320663) (lf 6241869901) (lf 3490079)) (node (node (lf 119859250970780) (lf 137448081276936) (lf 119859250970780) (lf 119859250970780)) (lf 4228341815) (lf 15906726091) (lf 3285391)) (node (node (lf 163830319906859) (lf 108861718052886) (lf 163830319906859) (lf 163830319906859)) (lf 130306155323595) (lf 8389599349) (lf 1117009268907638868))) (node (node (node (lf 109962438246537) (lf 7600977376260437671960) (lf 109962438246537) (lf 109962438246537)) (node (lf 102816619602099) (lf 137453047332946) (lf 102816619602099) (lf 102816619602099)) (lf 135804250415255) (lf 140204578824383)) (node (node (lf 10182981059645284720644) (lf 7379535393577343860780) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 12416622761) (lf 14832738461) (lf 3506477)) (node (node (lf 52228882882575) (lf 115458116829196) (lf 52228882882575) (lf 52228882882575)) (lf 17114325151) (lf 13429788193594314162220) (lf 3342715)) (node (node (lf 97318390292621) (lf 97867675353126) (lf 97318390292621) (lf 97318390292621)) (lf 114912858300615) (lf 1117027414004367540) (lf 7600770210677578252312))) (node (node (node (lf 95117487743115) (lf 7600815248872875294748) (lf 95117487743115) (lf 95117487743115)) (node (lf 16443154611) (lf 111063962566726) (lf 16443154611) (lf 16443154611)) (lf 8120901717) (lf 3326211)) (node (node (lf 1252047977422454807) (lf 8043681235024925491252) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 105015911276715) (lf 14967038111) (lf 3522881)) (node (node (lf 1409192) (lf 111060204470286) (lf 1409192) (lf 1409192)) (lf 179225630408775) (lf 132507191861423) (lf 900827138058944536)) (node (node (lf 34637770743847) (lf 130853024677926) (lf 34637770743847) (lf 34637770743847)) (lf 5436448841) (lf 9372063017957968232630) (lf 7822176175558769311768))) (node (node (node (lf 1215997190170869775) (lf 7379481342685233922078) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 65424633258007) (lf 12765696389844770185298) (lf 3178773)) (node (node (lf 119307280507017) (lf 82472499068936) (lf 119307280507017) (lf 119307280507017)) (lf 4094074909) (lf 1892547) (lf 3277139)) (node (node (lf 126455515512999) (lf 115458653700116) (lf 126455515512999) (lf 126455515512999)) (lf 118760746303624) (lf 132507191877809) (lf 954870334929666092)) (node (node (lf 131404458746027) (lf 108863597101106) (lf 131404458746027) (lf 131404458746027)) (lf 185823505596499) (lf 69827243499579) (lf 7600842268271616311320)))) (node (node (node (node (lf 22541129293829) (lf 7379535382582227583000) (lf 22541129293829) (lf 22541129293829)) (node (lf 11879686313) (lf 115462277578826) (lf 11879686313) (lf 11879686313)) (lf 1761367) (lf 1139548161054703804)) (node (node (lf 114908697043081) (lf 7822239234749645635624) (lf 114908697043081) (lf 114908697043081)) (lf 9076653869361651826838) (lf 6241820701) (lf 3260711)) (node (node (lf 1279055281468375052) (lf 6567707499954620760076) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 8523341879) (lf 16040943787) (lf 3482023)) (node (node (lf 837765199746654346) (lf 129752439291926) (lf 837765199746654346) (lf 837765199746654346)) (lf 130306155323533) (lf 8121131061) (lf 5829873772398985314328))) (node (node (node (lf 11476770955) (lf 9150512885654113337368) (lf 11476770955) (lf 11476770955)) (node (lf 133053390684339) (lf 2015350) (lf 133053390684339) (lf 133053390684339)) (lf 135804116164759) (lf 1148555360443547838)) (node (node (lf 117110136316053) (lf 7527172397661583638574) (lf 117110136316053) (lf 117110136316053)) (lf 16711622825) (lf 8523604059) (lf 3277107)) (node (node (lf 10551960982613777367054) (lf 134149814779916) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1564861) (lf 1135039063399416012) (lf 3441021)) (node (node (lf 103915460059277) (lf 130853024677926) (lf 103915460059277) (lf 103915460059277)) (lf 131405532717255) (lf 69827109511255) (lf 8855148807692109463576))) (node (node (node (lf 112711552868493) (lf 9371702679952213475356) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685058197) (lf 130855977467986) (lf 12685058197) (lf 12685058197)) (lf 14564384969) (lf 3482023)) (node (node (lf 100066162573463) (lf 8043681236124437119030) (lf 100066162573463) (lf 100066162573463)) (lf 16845889723) (lf 778333) (lf 3293511)) (node (node (lf 30239724216359) (lf 134149948997646) (lf 30239724216359) (lf 30239724216359)) (lf 127007486189767) (lf 140203773255855) (lf 963877532842246168)) (node (node (lf 61026049810447) (lf 108863060230186) (lf 61026049810447) (lf 61026049810447)) (lf 16174948559) (lf 2039929) (lf 9150341748868272947224))) (node (node (node (lf 113810124972175) (lf 7822320294045380313118) (lf 113810124972175) (lf 113810124972175)) (lf 135802102669491) (lf 16846135515) (lf 3227927)) (node (node (lf 972878684850667656) (lf 108860778528776) (lf 972878684850667656) (lf 972878684850667656)) (lf 8389107741) (lf 133056612319426) (lf 3424597)) (node (node (lf 31338833174537) (lf 134150351650836) (lf 31338833174537) (lf 31338833174537)) (lf 181424653697099) (lf 132506990543024) (lf 963877534318641198)) (node (node (lf 131403384938639) (lf 129754318340146) (lf 131403384938639) (lf 131403384938639)) (lf 1089990970819895490) (lf 139105067229403) (lf 9150368770466037219352)))) (node (node (node (node (lf 9740205143287027277828) (lf 7600959361861928157208) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 16174686377) (lf 134153975529546) (lf 16174686377) (lf 16174686377)) (lf 47834326425623) (lf 2089087)) (node (node (lf 936845489248239752) (lf 7379535391378320605224) (lf 936845489248239752) (lf 936845489248239752)) (lf 8120639541) (lf 14832853205) (lf 3195179)) (node (node (lf 12684861589) (lf 9076464693983683182604) (lf 12684861589) (lf 12684861589)) (lf 12819325103) (lf 9224444023324234301610) (lf 3342711)) (node (node (lf 1053944579064422538) (lf 137449020801046) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 1062970472298815628) (lf 7852433461) (lf 7600761203478323494936))) (node (node (node (lf 13624270987) (lf 8043744270026546003992) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412501) (lf 135255768875116) (lf 64324987412501) (lf 64324987412501)) (lf 8191327264458147414166) (lf 3195139)) (node (node (lf 116560313385109) (lf 8043681231726390607918) (lf 116560313385109) (lf 116560313385109)) (lf 34638576115755) (lf 6375989279) (lf 3424565)) (node (node (lf 12819095695) (lf 135249326424076) (lf 12819095695) (lf 12819095695)) (lf 1548465) (lf 1957999) (lf 3506559)) (node (node (lf 130304007577741) (lf 7748524314949199642662) (lf 130304007577741) (lf 130304007577741)) (lf 131405532684431) (lf 1684412239320891446) (lf 6346436649659320827928))) (node (node (node (lf 918828891648401546) (lf 7379535384781250838556) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1499191) (lf 135255768875116) (lf 1499191) (lf 1499191)) (lf 16711885013) (lf 3178761)) (node (node (lf 117659959279767) (lf 7822320309438543102010) (lf 117659959279767) (lf 117659959279767)) (lf 16845856939) (lf 1827033) (lf 3260747)) (node (node (lf 161631833489447) (lf 134149948997646) (lf 161631833489447) (lf 161631833489447)) (lf 1035945575462789314) (lf 9372026984762365821102) (lf 878297595452440606)) (node (node (lf 97318524510351) (lf 129753781469226) (lf 97318524510351) (lf 97318524510351)) (lf 14027432081) (lf 136905775554777) (lf 7379472332187444281368))) (node (node (node (lf 927837190414786698) (lf 6641611585233067819048) (lf 927837190414786698) (lf 927837190414786698)) (lf 105015642841239) (lf 16846151899) (lf 3424537)) (node (node (lf 14698143901) (lf 129751499767816) (lf 14698143901) (lf 14698143901)) (lf 16980091067) (lf 16040911047) (lf 3408225)) (node (node (lf 11342766217) (lf 7305658333195195957270) (lf 11342766217) (lf 11342766217)) (lf 113813212455051) (lf 16443662515) (lf 963880284506996808)) (node (node (lf 8781442908838841073806) (lf 137450899849266) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12544200349672429731860) (lf 9372081034555501134042) (lf 7600869289869380583448))))) (node (node (node (node (node (lf 1597579) (lf 7600878297068635340824) (lf 1597579) (lf 1597579)) (node (lf 3288719401) (lf 111063962566726) (lf 3288719401) (lf 3288719401)) (lf 134704470319253) (lf 9372076526007534436538)) (node (node (lf 26939175854089) (lf 7600869298665473605672) (lf 26939175854089) (lf 26939175854089)) (lf 105015642742935) (lf 9224371956933029675210) (lf 3473693)) (node (node (lf 14698143883) (lf 115457848393736) (lf 14698143883) (lf 14698143883)) (lf 16980091053) (lf 1108016365720617126) (lf 3211631)) (node (node (lf 1400875) (lf 93468555034646) (lf 1400875) (lf 1400875)) (lf 1679437) (lf 16846315699) (lf 963883583041880142))) (node (node (node (lf 110512261243017) (lf 9150485864056349065240) (lf 110512261243017) (lf 110512261243017)) (node (lf 168228903354419) (lf 130855977467986) (lf 168228903354419) (lf 168228903354419)) (lf 119311441748119) (lf 140204578889967)) (node (node (lf 46732801155093) (lf 7896107275837910876200) (lf 46732801155093) (lf 46732801155093)) (lf 12416639145) (lf 16980353237) (lf 3391789)) (node (node (lf 990895282651824268) (lf 97865930522636) (lf 990895282651824268) (lf 990895282651824268)) (lf 17114325175) (lf 8389501005) (lf 3219847)) (node (node (lf 11068316686594672508940) (lf 137449020801046) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 43435743043599) (lf 136905641074869) (lf 6862900447727854010392))) (node (node (node (lf 42334217674757) (lf 6641584557038233780252) (lf 42334217674757) (lf 42334217674757)) (node (lf 12685058227) (lf 135256305746036) (lf 12685058227) (lf 12685058227)) (lf 1777753) (lf 3285391)) (node (node (lf 47830836387863) (lf 7379517383576880857140) (lf 47830836387863) (lf 47830836387863)) (lf 138001394393267) (lf 14967070879) (lf 3440961)) (node (node (lf 12148121769) (lf 93468018163726) (lf 12148121769) (lf 12148121769)) (lf 1728707) (lf 1648386740299874350) (lf 878294296514854936)) (node (node (lf 8707709976289488486540) (lf 8781559997477323096102) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 8781650092566125265038) (lf 140204310192311) (lf 7379454317788934766616))) (node (node (node (lf 43432789811215) (lf 6862945487022662680606) (lf 43432789811215) (lf 43432789811215)) (lf 34638307680279) (lf 1794139) (lf 3244303)) (node (node (lf 84122774184073) (lf 78074452492296) (lf 84122774184073) (lf 84122774184073)) (lf 4094124061) (lf 122060556402896) (lf 3490125)) (node (node (lf 127005875364007) (lf 97866467393556) (lf 127005875364007) (lf 127005875364007)) (lf 118761216090310) (lf 1657386792527724592) (lf 963877533244899358)) (node (node (lf 105015105904807) (lf 108863060230186) (lf 105015105904807) (lf 105015105904807)) (lf 50033618231379) (lf 2056315) (lf 6862972505321892069400)))) (node (node (node (node (lf 1409392645) (lf 9150404799263056248856) (lf 1409392645) (lf 1409392645)) (node (lf 11879702697) (lf 130855172161606) (lf 11879702697) (lf 11879702697)) (lf 1098997070630109332) (lf 139105067245757)) (node (node (lf 97316511015053) (lf 9150395800859894513704) (lf 97316511015053) (lf 97316511015053)) (lf 7010591510958326464662) (lf 6241869853) (lf 3522847)) (node (node (lf 119859250954378) (lf 78074720927756) (lf 119859250954378) (lf 119859250954378)) (lf 4228341807) (lf 15906726059) (lf 3309935)) (node (node (lf 163831125213227) (lf 111060741341206) (lf 163831125213227) (lf 163831125213227)) (lf 114912724082829) (lf 68727597867093) (lf 1144030866671910996))) (node (node (node (lf 109962438312073) (lf 7822347312344609701912) (lf 109962438312073) (lf 109962438312073)) (node (lf 102266796671155) (lf 1933420) (lf 102266796671155) (lf 102266796671155)) (lf 122609976631495) (lf 140204578693311)) (node (node (lf 10182981059645553156100) (lf 7822320301741961707564) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 12416622745) (lf 16980353181) (lf 3359023)) (node (node (lf 1288081172555022350) (lf 1146892) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 9371806279240076607646) (lf 139104396091627) (lf 3375485)) (node (node (lf 12684992683) (lf 111061815083046) (lf 12684992683) (lf 12684992683)) (lf 131405666967751) (lf 1135041812513849524) (lf 7822131139562495524888))) (node (node (node (lf 95118293049483) (lf 7895963154052764991516) (lf 95118293049483) (lf 95118293049483)) (node (lf 12416622741) (lf 130855172161606) (lf 12416622741) (lf 12416622741)) (lf 8120901705) (lf 3350935)) (node (node (lf 1252047979033067543) (lf 7379535399074901999670) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 12819325107) (lf 17114587343) (lf 3547567)) (node (node (lf 1474728) (lf 115458251046926) (lf 1474728) (lf 1474728)) (lf 179226167279687) (lf 140203773485263) (lf 918841536568459288)) (node (node (lf 25841409253391) (lf 134151559610406) (lf 25841409253391) (lf 25841409253391)) (lf 7583965201) (lf 9150697582724241866934) (lf 7895963151853741735960))) (node (node (node (lf 1216014782356914191) (lf 7379508364282998194206) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 65425170161687) (lf 138003542139091) (lf 3277077)) (node (node (lf 828746454143238280) (lf 91268592222216) (lf 828746454143238280) (lf 828746454143238280)) (lf 8389107765) (lf 1990891) (lf 3293523)) (node (node (lf 126456052383911) (lf 1212436) (lf 126456052383911) (lf 126456052383911)) (lf 972891882211819656) (lf 132507124990160) (lf 878301994572759086)) (node (node (lf 131403384971407) (lf 111062620389426) (lf 131403384971407) (lf 131403384971407)) (lf 120410953392339) (lf 1702428837122097210) (lf 7822203197156533583896)))) (node (node (node (node (lf 40133315338245) (lf 7600896311467144855576) (lf 40133315338245) (lf 40133315338245)) (node (lf 11879686289) (lf 1654858) (lf 11879686289) (lf 11879686289)) (lf 48934106587159) (lf 1139548161054572732)) (node (node (lf 936828446616682632) (lf 7896026211044618059816) (lf 936828446616682632) (lf 936828446616682632)) (lf 1515577) (lf 8389369933) (lf 3309863)) (node (node (lf 1279072873654419468) (lf 81373255860236) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 8523341871) (lf 16846250187) (lf 3211639)) (node (node (lf 1053944579064430763) (lf 130851950936086) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 130306960629901) (lf 66528305913909) (lf 6198808653873847435288))) (node (node (node (lf 13624254603) (lf 9298086838244058185752) (lf 13624254603) (lf 13624254603)) (node (lf 133053390700723) (lf 2048122) (lf 133053390700723) (lf 133053390700723)) (lf 135804653068439) (lf 1148555359906676926)) (node (node (lf 117110136348821) (lf 7600959373956556062766) (lf 117110136348821) (lf 117110136348821)) (lf 16711622809) (lf 8523604055) (lf 3309875)) (node (node (lf 10671546511) (lf 135249326424076) (lf 10671546511) (lf 10671546511)) (lf 1564857) (lf 1135039063399415980) (lf 3359103)) (node (node (lf 130303739125901) (lf 134151559610406) (lf 130303739125901) (lf 130303739125901)) (lf 113813078204559) (lf 69827109511223) (lf 9150296712871999160344))) (node (node (node (lf 112711552966797) (lf 7379472334386467536924) (lf 112711552966797) (lf 112711552966797)) (node (lf 16443220149) (lf 134154512400466) (lf 16443220149) (lf 16443220149)) (lf 16711885015) (lf 3514795)) (node (node (lf 117658348617879) (lf 9150485880549023481910) (lf 117658348617879) (lf 117658348617879)) (lf 12550824107) (lf 778321) (lf 3342663)) (node (node (lf 1324087980348211239) (lf 135249460641806) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 8486466157489772093634) (lf 9372026984762366017742) (lf 1144021517937393688)) (node (node (lf 61026049777679) (lf 111062083518506) (lf 61026049777679) (lf 61026049777679)) (lf 14027448465) (lf 13872496543863466033208) (lf 9297915701458217795608))) (node (node (node (lf 113811198828687) (lf 7896107270340352737310) (lf 113811198828687) (lf 113811198828687)) (lf 101717107859607) (lf 122610245066955) (lf 3277079)) (node (node (lf 972878684850651272) (lf 111059801817096) (lf 972878684850651272) (lf 972878684850651272)) (lf 12685107381) (lf 958573) (lf 3359067)) (node (node (lf 10920724719606218145800) (lf 135249863294996) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 181425459003467) (lf 16577896691) (lf 954870335600754742)) (node (node (lf 131404458745999) (lf 130853829984306) (lf 131404458745999) (lf 131404458745999)) (lf 1089990970954113218) (lf 139105067229371) (lf 9371729699350954491928)))) (node (node (node (node (lf 9740205152083120300036) (lf 7822320290746845429784) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16174686353) (lf 135253487173706) (lf 16174686353) (lf 16174686353)) (lf 65426781003799) (lf 69827243729007)) (node (node (lf 1220629) (lf 7822257249148155150376) (lf 1220629) (lf 1220629)) (lf 3825541145) (lf 14832853197) (lf 3244331)) (node (node (lf 14832345237) (lf 82472767504396) (lf 14832345237) (lf 14832345237)) (lf 12819325087) (lf 1941613) (lf 3408249)) (node (node (lf 1417261) (lf 115458787917846) (lf 1417261) (lf 1417261)) (lf 1695823) (lf 139104933028083) (lf 6198817661073102192664))) (node (node (node (lf 1400971) (lf 9150548914451132366872) (lf 1400971) (lf 1400971)) (node (lf 11363464596172608782356) (lf 137454792163436) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 9076798002144061571222) (lf 3219847)) (node (node (lf 116560313417877) (lf 9150485876150976970798) (lf 116560313417877) (lf 116560313417877)) (lf 67623924949035) (lf 8523603999) (lf 3359035)) (node (node (lf 14966579343) (lf 81373390077966) (lf 14966579343) (lf 14966579343)) (lf 1515697) (lf 69826572574799) (lf 3539327)) (node (node (lf 12684992653) (lf 108862791794726) (lf 12684992653) (lf 12684992653)) (lf 8781650092566125297862) (lf 1684415537855774774) (lf 6420223625954293252120))) (node (node (node (lf 918828892453707914) (lf 9150485866255372320796) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339772796967) (lf 134156391448686) (lf 31339772796967) (lf 31339772796967)) (lf 14564368537) (lf 3211529)) (node (node (lf 1253401) (lf 7896107285733515526202) (lf 1253401) (lf 1253401)) (lf 9224227824150620029098) (lf 1827025) (lf 3293515)) (node (node (lf 161631833538599) (lf 135249460641806) (lf 161631833538599) (lf 161631833538599)) (lf 1035945575865442498) (lf 9372026984762097385646) (lf 900827138461597726)) (node (node (lf 131403519221931) (lf 130853293113386) (lf 131403519221931) (lf 131403519221931)) (lf 16174948553) (lf 136905708437688) (lf 7600833261072361553944))) (node (node (node (lf 927837191354318991) (lf 6715398561528040243240) (lf 927837191354318991) (lf 927837191354318991)) (lf 135802505322675) (lf 138003407855819) (lf 3473689)) (node (node (lf 12550643851) (lf 130851011411976) (lf 12550643851) (lf 12550643851)) (lf 12685058221) (lf 16040911015) (lf 3440993)) (node (node (lf 97318121824393) (lf 7748380190965030502422) (lf 97318121824393) (lf 97318121824393)) (lf 8043708269824413548682) (lf 16846348531) (lf 1144024269602144328)) (node (node (lf 8781505959783715651726) (lf 108863597101106) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12544308438262711230484) (lf 9372081034555501134010) (lf 7896017195049270280216))))) (node (node (node (node (node (lf 1589386) (lf 7822239225953552613400) (lf 1589386) (lf 1589386)) (node (lf 3288719377) (lf 115462009143366) (lf 3288719377) (lf 3288719377)) (lf 134704738771093) (lf 14020088513050675216444)) (node (node (lf 44531361898505) (lf 7822230227550390878248) (lf 44531361898505) (lf 44531361898505)) (lf 135802505322663) (lf 1810525) (lf 3490077)) (node (node (lf 102265185861770) (lf 129751499767816) (lf 102265185861770) (lf 102265185861770)) (lf 16980091037) (lf 16040960235) (lf 3244399)) (node (node (lf 32438747504683) (lf 97866601611286) (lf 32438747504683) (lf 32438747504683)) (lf 59928551710733) (lf 16309182643) (lf 1080977173353726030))) (node (node (node (lf 92369178460297) (lf 9298059816646293913624) (lf 92369178460297) (lf 92369178460297)) (node (lf 168229171789875) (lf 134154512400466) (lf 168229171789875) (lf 168229171789875)) (lf 135804250415303) (lf 140204578889919)) (node (node (lf 46732801122309) (lf 9150485872852442087464) (lf 46732801122309) (lf 46732801122309)) (lf 12416639129) (lf 14832803997) (lf 3440941)) (node (node (lf 1302559) (lf 108861046964236) (lf 1302559) (lf 1302559)) (lf 12819226783) (lf 7315497005) (lf 3244411)) (node (node (lf 11068532865974057410572) (lf 93469628776486) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 61028197556239) (lf 1135043461982863572) (lf 7379409281792660979736))) (node (node (node (lf 9887797121270329483268) (lf 6715371533333206204444) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 103915996995733) (lf 137455329034356) (lf 103915996995733) (lf 103915996995733)) (lf 5973401685) (lf 3293443)) (node (node (lf 47832447049751) (lf 7822320306140008218676) (lf 47832447049751) (lf 47832447049751)) (lf 12685107371) (lf 14967038159) (lf 3473729)) (node (node (lf 12081004712) (lf 97866064740366) (lf 12081004712) (lf 12081004712)) (lf 1630279) (lf 140203907735759) (lf 878297595049787416)) (node (node (lf 1433647) (lf 115459861659686) (lf 1433647) (lf 1433647)) (lf 8781650092016033906830) (lf 9372063017957968363734) (lf 7527028270378879615000))) (node (node (node (lf 43433863553039) (lf 7379454321087469649950) (lf 43433863553039) (lf 43433863553039)) (lf 30239992635415) (lf 52232909905995) (lf 3293455)) (node (node (lf 101715094462613) (lf 81372987424776) (lf 101715094462613) (lf 101715094462613)) (lf 8389107771) (lf 1925351) (lf 3195219)) (node (node (lf 100067236446375) (lf 108861583835156) (lf 100067236446375) (lf 100067236446375)) (lf 972891882211819656) (lf 132507192107217) (lf 1144021518340046878)) (node (node (lf 131403384971431) (lf 129753781469226) (lf 131403384971431) (lf 131403384971431)) (lf 185823237144659) (lf 69827377979483) (lf 7379481339386699038744)))) (node (node (node (node (lf 1122313) (lf 9297978751853001097240) (lf 1122313) (lf 1122313)) (node (lf 11879702673) (lf 134153707094086) (lf 11879702673) (lf 11879702673)) (lf 1098999269653364884) (lf 139105067180253)) (node (node (lf 114908697059469) (lf 9371756729744811786280) (lf 114908697059469) (lf 114908697059469)) (lf 9076653869361651925158) (lf 6241820749) (lf 3211559)) (node (node (lf 119859250970762) (lf 6124985642184786214924) (lf 119859250970762) (lf 119859250970762)) (lf 8523341883) (lf 16846282987) (lf 3342703)) (node (node (lf 163831125229611) (lf 115458787917846) (lf 163831125229611) (lf 163831125229611)) (lf 130306960629963) (lf 68727597867061) (lf 1080981571400237142))) (node (node (node (lf 9597722763) (lf 7896134288639582126104) (lf 9597722763) (lf 9597722763)) (node (lf 1089973376620331187) (lf 1949806) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 135804116164807) (lf 140204310388927)) (node (node (lf 99516339658901) (lf 7896107278036934131756) (lf 99516339658901) (lf 99516339658901)) (lf 16711622837) (lf 1826911) (lf 3195187)) (node (node (lf 1288081174635470870) (lf 129751768203276) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 499761) (lf 139104396091597) (lf 3391869)) (node (node (lf 11611234445) (lf 115459861659686) (lf 11611234445) (lf 11611234445)) (lf 131405666967695) (lf 1135043461982617780) (lf 7895918115857467949080))) (node (node (node (lf 112710479093899) (lf 9150341751067296202780) (lf 112710479093899) (lf 112710479093899)) (node (lf 16443187381) (lf 137452242026566) (lf 16443187381) (lf 16443187381)) (lf 8120901657) (lf 3416479)) (node (node (lf 1252047979033116695) (lf 7822320307239519846454) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 138001528610995) (lf 14966972575) (lf 3211591)) (node (node (lf 1474732) (lf 1163278) (lf 1474732) (lf 1474732)) (lf 179226167328839) (lf 131407411798191) (lf 927848735823216664)) (node (node (lf 61026049810471) (lf 97867943788586) (lf 61026049810471) (lf 61026049810471)) (lf 14027448525) (lf 9372063017957162926262) (lf 8043537104443686584344))) (node (node (node (lf 1216014783430656015) (lf 7379535385880762466334) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 65424633159703) (lf 14832853203) (lf 3293461)) (node (node (lf 972861642219094152) (lf 93467615510536) (lf 972861642219094152) (lf 972861642219094152)) (lf 4094009373) (lf 1925315) (lf 3342675)) (node (node (lf 126456052433063) (lf 129752305074196) (lf 126456052433063) (lf 126456052433063)) (lf 118761216090248) (lf 132507124990128) (lf 927848737299611694)) (node (node (lf 105015105872015) (lf 115460666966066) (lf 105015105872015) (lf 105015105872015)) (lf 981902380739748034) (lf 1702429936633724986) (lf 7895990173451506008088)))) (node (node (node (node (lf 22541666230281) (lf 7896044216647034552344) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686381) (lf 129755928952906) (lf 16174686381) (lf 16174686381)) (lf 52232641470487) (lf 1139548160517701820)) (node (node (lf 936845489248256140) (lf 8043600163634562908200) (lf 936845489248256140) (lf 936845489248256140)) (lf 3825655861) (lf 6241755165) (lf 3326247)) (node (node (lf 10478164998020038557708) (lf 7453151215494289850380) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 8523341855) (lf 16846250155) (lf 3252619)) (node (node (lf 1053937981860438154) (lf 134150485868566) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1062970472298815690) (lf 8389566517) (lf 6420169582758764707864))) (node (node (node (lf 1171595) (lf 9371873814539030609944) (lf 1171595) (lf 1171595)) (node (lf 1482805) (lf 130857722298476) (lf 1482805) (lf 1482805)) (lf 135804116066455) (lf 1148553160883421374)) (node (node (lf 98966516727957) (lf 7822320302841473335342) (lf 98966516727957) (lf 98966516727957)) (lf 1531963) (lf 6376054815) (lf 3326259)) (node (node (lf 12819095703) (lf 137448349712396) (lf 12819095703) (lf 12819095703)) (lf 1564849) (lf 1080994218401956012) (lf 3383707)) (node (node (lf 11879686285) (lf 135251071254566) (lf 11879686285) (lf 11879686285)) (lf 131405532717199) (lf 66528440148023) (lf 9297870665461944008728))) (node (node (node (lf 774704907479523466) (lf 7379481341585722294300) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16443154581) (lf 135254024044626) (lf 16443154581) (lf 16443154581)) (lf 14564384921) (lf 3547567)) (node (node (lf 117659959230615) (lf 7896134305132256542774) (lf 117659959230615) (lf 117659959230615)) (lf 138001260109995) (lf 1585318752055656528) (lf 3195211)) (node (node (lf 1324087980348211239) (lf 137448483930126) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 963883583378350274) (lf 9372026984762366017710) (lf 878294296783290396)) (node (node (lf 91277957943850287122137102) (lf 115460130095146) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14027432137) (lf 1693419988264353848) (lf 9371702677753190219800))) (node (node (node (lf 783713206245908618) (lf 8043681222930297585694) (lf 783713206245908618) (lf 783713206245908618)) (lf 135802102669479) (lf 14967070931) (lf 3293463)) (node (node (lf 10671595659) (lf 115457848393736) (lf 10671595659) (lf 10671595659)) (lf 12685107373) (lf 23891705964) (lf 3318163)) (node (node (lf 11879653543) (lf 137448886583316) (lf 11879653543) (lf 11879653543)) (lf 181425459019851) (lf 16846332147) (lf 963877534855512118)) (node (node (lf 7010555477762724118670) (lf 134152364916786) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1744981) (lf 139105067163867) (lf 6715425574329711493144)))) (node (node (node (node (lf 9740205152083657170948) (lf 7896107267041817853976) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1466419) (lf 137452510462026) (lf 1466419) (lf 1466419)) (lf 65427317907479) (lf 14093884496544902398014)) (node (node (lf 15944596496389) (lf 7896044225443127574568) (lf 15944596496389) (lf 15944596496389)) (lf 8120639529) (lf 16980353243) (lf 3260715)) (node (node (lf 12684861581) (lf 82472767504396) (lf 12684861581) (lf 12684861581)) (lf 17114325179) (lf 7584194637) (lf 3424633)) (node (node (lf 26941055131661) (lf 129752439291926) (lf 26941055131661) (lf 26941055131661)) (lf 44535523139655) (lf 136905641320629) (lf 6420178589958019465240))) (node (node (node (lf 1663115) (lf 9371909843336049639448) (lf 1663115) (lf 1663115)) (node (lf 11363716799950966136852) (lf 134156391448686) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 9076770979996205891734) (lf 3227907)) (node (node (lf 954862087519273109) (lf 9298059828740921819182) (lf 954862087519273109) (lf 954862087519273109)) (lf 11585104751533025091634) (lf 14967070935) (lf 3350935)) (node (node (lf 14966841503) (lf 82472901722126) (lf 14966841503) (lf 14966841503)) (lf 104466222612656) (lf 69826572574767) (lf 927848735286345744)) (node (node (lf 15906349229) (lf 8781541983078813581350) (lf 15906349229) (lf 15906349229)) (lf 8191291231262545068174) (lf 136905775308983) (lf 6641584554839210524696))) (node (node (node (lf 918828892453732493) (lf 6420223629252828135454) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 31339772796951) (lf 135255903092846) (lf 31339772796951) (lf 31339772796951)) (lf 16711885001) (lf 3178765)) (node (node (lf 13745439023113) (lf 8043681238323460374586) (lf 13745439023113) (lf 13745439023113)) (lf 1548349) (lf 1810649) (lf 3342667)) (node (node (lf 100617059377319) (lf 82473304375316) (lf 100617059377319) (lf 100617059377319)) (lf 1646665) (lf 9372022478413690945710) (lf 918841536971112478)) (node (node (lf 97318524477583) (lf 134151828045866) (lf 97318524477583) (lf 97318524477583)) (lf 14027399313) (lf 1121531563521802424) (lf 7895981166252251250712))) (node (node (node (lf 927837191354310794) (lf 7379481348182792060968) (lf 927837191354310794) (lf 927837191354310794)) (lf 100617327796375) (lf 14698569931) (lf 3375389)) (node (node (lf 14698127499) (lf 134149546344456) (lf 14698127499) (lf 14698127499)) (lf 12685058205) (lf 16577781959) (lf 3514795)) (node (node (lf 11879653513) (lf 91269531746326) (lf 11879653513) (lf 11879653513)) (lf 8634004080183119200394) (lf 16577880275) (lf 954875284275494988)) (node (node (lf 8781505959783715618958) (lf 129754318340146) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 119311307530389) (lf 9372081034555501002938) (lf 6863008534118911098904))))) (node (node (node (node (node (lf 872488965) (lf 7896026202248525037592) (lf 872488965) (lf 872488965)) (node (lf 7583703057) (lf 1622086) (lf 7583703057) (lf 7583703057)) (lf 1098999269854716114) (lf 14020088509751603462204)) (node (node (lf 10035244958226898321416) (lf 7896017203845363302440) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 135802505322647) (lf 6241869909) (lf 3359007)) (node (node (lf 119857371906186) (lf 135249057988616) (lf 119857371906186) (lf 119857371906186)) (lf 1564735) (lf 16846266603) (lf 3260783)) (node (node (lf 1342104577880981547) (lf 97866601611286) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 12249124504285802504204) (lf 2007157) (lf 963886881576763476))) (node (node (node (lf 109961364504713) (lf 9371846792941266337816) (lf 109961364504713) (lf 109961364504713)) (node (lf 168229171806259) (lf 135254024044626) (lf 168229171806259) (lf 168229171806259)) (lf 119311441649815) (lf 140204578824415)) (node (node (lf 10182836931263069331460) (lf 9298059825442386935848) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 16711622839) (lf 16980353229) (lf 3457325)) (node (node (lf 34636696838159) (lf 111060070252556) (lf 34636696838159) (lf 34636696838159)) (lf 17114325167) (lf 68726792233005) (lf 3277179)) (node (node (lf 11879686315) (lf 93469628776486) (lf 11879686315) (lf 11879686315)) (lf 61028197523471) (lf 1135043461982863540) (lf 7526983234382605828120))) (node (node (node (lf 9887797121271134789636) (lf 7379454319987958022172) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12148170901) (lf 137455463252086) (lf 12148170901) (lf 12148170901)) (lf 8120901719) (lf 3318163)) (node (node (lf 1252030385236410391) (lf 7896107282434980642868) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 16845873339) (lf 17114587351) (lf 3506497)) (node (node (lf 12081004712) (lf 108861181181966) (lf 12081004712) (lf 12081004712)) (lf 47834058006599) (lf 140203907735727) (lf 878301993096364056)) (node (node (lf 26941189349415) (lf 9076743931454231822374) (lf 26941189349415) (lf 26941189349415)) (lf 5436465229) (lf 9372063017957968363702) (lf 7600815246673852039192))) (node (node (node (lf 43433863667727) (lf 7379472335485979164702) (lf 43433863667727) (lf 43433863667727)) (lf 65424633258023) (lf 67626072694859) (lf 3375377)) (node (node (lf 119307280507029) (lf 82472499068936) (lf 119307280507029) (lf 119307280507029)) (lf 4094074925) (lf 1990887) (lf 3227987)) (node (node (lf 1035927981531660455) (lf 111060607123476) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 114362699792520) (lf 132507192107185) (lf 954870334661230632)) (node (node (lf 105015105904783) (lf 134151828045866) (lf 105015105904783) (lf 105015105904783)) (lf 185823505580115) (lf 69827377979451) (lf 7527055291976643887128)))) (node (node (node (node (lf 13745036271621) (lf 9371765728147973521432) (lf 13745036271621) (lf 13745036271621)) (node (lf 16174686383) (lf 135253218738246) (lf 16174686383) (lf 16174686383)) (lf 1098999269854716052) (lf 139105067180221)) (node (node (lf 97316510998665) (lf 7379517376979811090472) (lf 97316510998665) (lf 97316510998665)) (lf 9076653869361651925142) (lf 8389369941) (lf 3227943)) (node (node (lf 1286173) (lf 6272559594774731063308) (lf 1286173) (lf 1286173)) (lf 4228309039) (lf 16040943819) (lf 3457393)) (node (node (lf 102816082665643) (lf 1228822) (lf 102816082665643) (lf 102816082665643)) (lf 121509793849485) (lf 8121131093) (lf 1144031966183538774))) (node (node (node (lf 1155211) (lf 8043708241229526974488) (lf 1155211) (lf 1155211)) (node (lf 133053122248883) (lf 1998964) (lf 133053122248883) (lf 133053122248883)) (lf 118211661586583) (lf 140204310257855)) (node (node (lf 117108525703317) (lf 7379508373079091216430) (lf 117108525703317) (lf 117108525703317)) (lf 12416524441) (lf 6376087639) (lf 3227955)) (node (node (lf 1288081174635470862) (lf 130851279847436) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 1441185969646010416) (lf 139104396091565) (lf 3416479)) (node (node (lf 15906218155) (lf 1359910) (lf 15906218155) (lf 15906218155)) (lf 122609439695047) (lf 2023543) (lf 8043492068447412797464))) (node (node (node (lf 95118293082253) (lf 9297915703657241051164) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702591025301) (lf 129756465823826) (lf 134702591025301) (lf 134702591025301)) (lf 14564384981) (lf 3449251)) (node (node (lf 118209782210711) (lf 7896107283534492270646) (lf 118209782210711) (lf 118209782210711)) (lf 12819325099) (lf 17114587295) (lf 3227975)) (node (node (lf 1368103) (lf 130851414065166) (lf 1368103) (lf 1368103)) (lf 118211393167559) (lf 140203773452495) (lf 954870333587488792)) (node (node (lf 34637770743823) (lf 97867943788586) (lf 34637770743823) (lf 34637770743823)) (lf 14027448521) (lf 9372058511608756486326) (lf 8855193843688383250456))) (node (node (node (lf 1216014783430770703) (lf 7600959365160463040542) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 101717107957927) (lf 14832853195) (lf 3211543)) (node (node (lf 972878684850667668) (lf 97865662087176) (lf 972878684850667668) (lf 972878684850667668)) (lf 8389107757) (lf 1990851) (lf 3391829)) (node (node (lf 1384489) (lf 130851816718356) (lf 1384489) (lf 1384489)) (lf 1663051) (lf 132507124760752) (lf 954870335063883822)) (node (node (lf 131404458746023) (lf 1458226) (lf 131404458746023) (lf 131404458746023)) (lf 1089988771796639938) (lf 140204713140467) (lf 8043564126041450856472)))) (node (node (node (node (lf 9740061028098951421956) (lf 7527172385566955733016) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11879653521) (lf 130855440597066) (lf 11879653521) (lf 11879653521)) (lf 65426781003847) (lf 1139544861982818492)) (node (node (lf 936845489248256136) (lf 9371765736944066543656) (lf 936845489248256136) (lf 936845489248256136)) (lf 8120639543) (lf 8389369885) (lf 3457321)) (node (node (lf 10537312397) (lf 9002677717688710758412) (lf 10537312397) (lf 10537312397)) (lf 12819325111) (lf 15772246187) (lf 3277175)) (node (node (lf 1053944578930204810) (lf 135249997512726) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 990906280989769868) (lf 68727329169461) (lf 7379400274593406222360))) (node (node (node (lf 11476787339) (lf 7896161310237346398232) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834773) (lf 134156257230956) (lf 33538661834773) (lf 33538661834773)) (lf 9076798002144061571270) (lf 3162371)) (node (node (lf 116558702772373) (lf 7896107279136445759534) (lf 116558702772373) (lf 116558702772373)) (lf 33539064487979) (lf 8523604047) (lf 3391797)) (node (node (lf 14966579351) (lf 134149814779916) (lf 14966579351) (lf 14966579351)) (lf 1548473) (lf 1135037413930401964) (lf 3441023)) (node (node (lf 15906250925) (lf 7453376409769309945894) (lf 15906250925) (lf 15906250925)) (lf 131406606491847) (lf 69826975031351) (lf 9371657641756916432920))) (node (node (node (lf 918820095555379338) (lf 7379517370382741323804) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 9002857885867424759956) (lf 130857722298476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14564368585) (lf 3383707)) (node (node (lf 963870386419859607) (lf 9150548930943806783542) (lf 963870386419859607) (lf 963870386419859607)) (lf 16845856947) (lf 1827037) (lf 3244363)) (node (node (lf 161631296618535) (lf 129751902421006) (lf 161631296618535) (lf 161631296618535)) (lf 1035941177416278210) (lf 8855513644349823500462) (lf 954870333855924252)) (node (node (lf 97318524510375) (lf 1392682) (lf 97318524510375) (lf 97318524510375)) (lf 16174948557) (lf 1693419988130136120) (lf 6420241640352802766872))) (node (node (node (lf 927828394321764490) (lf 9150485867354883948574) (lf 927828394321764490) (lf 927828394321764490)) (lf 105015642841255) (lf 14967070923) (lf 3408153)) (node (node (lf 12550660253) (lf 1114120) (lf 12550660253) (lf 12550660253)) (lf 12685107357) (lf 16577847527) (lf 3375457)) (node (node (lf 12416524455) (lf 111060607123476) (lf 12416524455) (lf 12416524455)) (lf 120410416455883) (lf 16443662547) (lf 954870335869190202)) (node (node (lf 8781505959783715651750) (lf 135251876560946) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 64327135158293) (lf 140204578660539) (lf 7379508360984463310872)))) (node (node (node (node (lf 92919001391241) (lf 8043681219631762702360) (lf 92919001391241) (lf 92919001391241)) (node (lf 32439284441139) (lf 1720402) (lf 32439284441139) (lf 32439284441139)) (lf 65426780905495) (lf 14093884496544365527102)) (node (node (lf 29138736029701) (lf 8043618178033072422952) (lf 29138736029701) (lf 29138736029701)) (lf 8120639513) (lf 14832853149) (lf 3309867)) (node (node (lf 14832345229) (lf 91268860657676) (lf 14832345229) (lf 14832345229)) (lf 12819292335) (lf 7584194605) (lf 3449251)) (node (node (lf 33538124898317) (lf 130851950936086) (lf 33538124898317) (lf 33538124898317)) (lf 52232104534087) (lf 139104933028053) (lf 6641539518842936737816))) (node (node (node (lf 13624500363) (lf 6198817663272125448220) (lf 13624500363) (lf 13624500363)) (node (lf 12416622771) (lf 135255903092846) (lf 12416622771) (lf 12416622771)) (lf 9076798002144061472918) (lf 3252619)) (node (node (lf 1237015) (lf 9150512897748741242926) (lf 1237015) (lf 1237015)) (lf 103916399648939) (lf 14967070927) (lf 3375425)) (node (node (lf 105014031999119) (lf 91268994875406) (lf 105014031999119) (lf 105014031999119)) (lf 1630403) (lf 1648386740367253582) (lf 963877532305375248)) (node (node (lf 15906218125) (lf 9076689888258703278118) (lf 15906218125) (lf 15906218125)) (lf 8781587041621250719886) (lf 140204310323415) (lf 6715371531134182948888))) (node (node (node (lf 1171471) (lf 6641584558137745408030) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 137455329034356) (lf 65424767508503) (lf 65424767508503)) (lf 14564270233) (lf 3244301)) (node (node (lf 10330573028832560988168) (lf 76974940848136) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 4094124085) (lf 1810641) (lf 3375437)) (node (node (lf 127005338443943) (lf 91269397528596) (lf 127005338443943) (lf 127005338443943)) (lf 114912455614601) (lf 1974385) (lf 927848736225869854)) (node (node (lf 131403519221927) (lf 135251339690026) (lf 131403519221927) (lf 131403519221927)) (lf 16174948497) (lf 136905708208312) (lf 6641611576436974796824))) (node (node (node (lf 1187857) (lf 6715425583125804515368) (lf 1187857) (lf 1187857)) (lf 135801968418983) (lf 16846119123) (lf 3391773)) (node (node (lf 14698373277) (lf 135249057988616) (lf 14698373277) (lf 14698373277)) (lf 16980091061) (lf 16577781927) (lf 3539301)) (node (node (lf 12416524425) (lf 9076545764274534137878) (lf 12416524425) (lf 12416524425)) (lf 8634058123378647646346) (lf 16577880243) (lf 963882483530252364)) (node (node (lf 8781505959233624260750) (lf 130853829984306) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 134705007206611) (lf 9372081034554964132026) (lf 7379517368183718068248))))))
set_option maxRecDepth 524288 in
private def p20540 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b04353884f0345222603f8ae3110e017c19e82dd0216000c01d82510486216448886538fe61e645588111062209743294885801a001c0048083001e004c05f80ed07c6215403f805f02822b8c44384cf099a132426184db09b212b40928011110a09644258aff038a082c428815d048b054c19e82451219221e0178054910b21ec2f0836b0bbe167443fc4fd0b9d21ee40e8797103e209c40887ff0b6e122c18685e902261874580867c90ab017c0a084cf099a132426d84d9095a0bcc19e821104162bfc3f9879910961f5c17681110cfa19fc34186570c9a194439986c10d4e068c0c1884f156208a4147828b05b613fc2bd85c4909f0c4457e8621065e074414b87f08faf1f5c03287da90970dac19f884e87c702fc02f81410992130c25680ed001e00440428009000e215442587bd0f261f443e687cb05d20f8a42bc4ff10ad216e15d822687c7122c088844707c5212e003800901da017c05f884a90b307d40af885786b60daa42ac0bf00be050426784c90986135c25688550f7a1e4c3ea87cd0f960ba4088848b0cfa19fc25786570c9a1f2437986f9082611a42f185e90bca1f043e982f90b3f167c309485580be212e0a084c30d46212a428c15d0515213e1b58abd0bbd21363ff87f706122042425c0b50216211601789128d470534189c211030b0bd419e40ed824a02fc00980110106021402f8009000e00340c2829306660cdc19d82ab055e0a941598141095a135c26c84c30992133426780ed062603dc05786a3108a0c2444a8893095e2242422c89d113e12bc44d46a391122214257888686270044041805f0012001c18988430d46042a421c03b0eab07d40fd84fb02d51a8e15a800f0022020c042805f0012001c18986a30eaa0444428884b108621144268447062209ac2c68b050b0e213c29c861305b207ea3aac0090cfe1a04326864f0d821ae419787550476098c063822710a72a3c3374755911a0c4443f46a38d461d54002471b8c9e1c72351c2e91112222c443848b088e162e08983e389aa19fc39786f886270f8c2c582e9022219fc340864d0c9e1b0435c832f0476098c44b831310f5162e424806510810f8e43c80651105061605f80eb01e2110c26c84dd08b6117c230845502820c1c18d8321064a061407c80ad0b16174c351848707c6231c57d88ce8d47232457d88d08ba7231457d88cc8b17236446d88dd095f121c1f14185860e061444c88a5111e211c171829707f3194c088418581760c1c1fc885510ae216c42c82970286214c1708185065e068c360872f0d450fe619884af022219fc34086830c9a193c32886f90de21a9c0a182550ba612441fc83fb0e3622a40d281a30a36061430b88bb0b1622f2454c41311591c6e20988da8ba722ac46c88b5030a068a257c2e305da050c45443e3895e0f8a184c30915f509ae11e86b70c9a1b0438d832f04d6174a377c3d506cd0f8e22283e309aa0fe437c872f0ddd124e18c87a3060e0c7c57d87a085df0bbc24946a9891a14843544b0789b20ef2371c3010299124e24985270d5306941c386a90dfa1b8a582c2950b6e0cbc3108b038d7e2c0639a873295ff1f94032881895fb16cc2db883a95f70b7c14a821f15cd1fce3f9806510692ac63f080651005219e3ef80650ff11e663ca80650f311a96558823c883b0fec377864d0df21c6c26a841d0ba5073e108820b10ce2b6c173823d0d6e1ae4326864f0d821a9419781cf03452be622e85de95ef0f6c2b84af58a0e14da579c2cd04ee2bc62c1823295df141c29a4ae985d22ba2576c57b09e12bae28a84f095d3087c1848ae7956208ea572c50109e12b8e17d82110679218e28384f08fc7204c03287e28d0b218c15787a28ca71a1419786530d8d2b8627d81ef0c52157256fc24b15bb05dc0a54ad7816a2b5c05d4adb90d22b543ce4a9b953619ba56cc7090d392b5e22d80f095ab117c0784ad387462812330c6610e461b52568c4e900091a3654d868c959f1b5c3734acd94ca1b52565c4f909e12b262bf8919048e02ec05a814b158f116c15780f0958b144456144158e2a198a209c41508261352561c4f709e12b06366863b0daa0dc255fc62309ee173a321c26d0c852af627e835a8c7f198c31f868f02ad0d4e19f8352957714342a945618ac21c3e197870f0e221b1255cc6e70e4b1c543924673806206b402a4643818e19cc321869102b1245e1248247122d2ade2bf84f094f729ec1b94ab5831229fe53f8698956709540a64ab18d6e1934557c6c1065d054e0a980c7155b1a44555c7090ce51b4637a86d095530dd453d818c8d43072c0c6464b8c961a82553c69f154b0004322c6470c891a56325869495471a541a6864b0da52a863918660951b2a340ad4a9f885e036254ec3e9069a1b3454dc7230dc91b5e38a86d69533099c11346698e4219a2375c6f50dd52a5e38486e8952b07340c44a938dd61bd43594a9183a6056a547c7230d592a36346863b0d5a089a545c26504421ab4391868d02b11976390865c95131c243584a8786e62a1600086d715071c5431e4a81811200b403c4a7f94ca055a53eca7906e929ee34f8a798dea1b6a53bc3a114eb0dd41a68a6f0da929ce016800494e31a7c0c64a6f8e461b3234dc7150d3529b627684eb14d710bc1f94a6982b6299e34c8a658e461a32531c3a10699) (ReplayFast.packedGroup 6 0xf5442b84bf08d30ddc1de441386320c7c42643678f5201843f4424580c6124c3cf41a5860e1e6443381a505d2044422e867f048a193414c8aae861b0c9c18c831f104a21320a9c26502a6018c401425f830207bc1e0425d818a200a0d2c335060e1e6443382e9022219fc32686c1065e0a5414c8ab1048a177c14281808347082c17681110cfa19fc34186570c9a194439986c10d4e068c0c181f503f6057429c85510ffe209c310825f065d03e63d080610fc103de05e80bf0026017c0048007001a03ac07884d909c2116c22f846108aa03e407b825d061a0694002425d817603b418c831f020a1724001802f007a0d5412389231266249c4928269083e0e8c46a40f7801a02fc078845508be116c27084d901d602f4009801100fe017c05d8ae3110e03dc10580ed034a041415a825c861b0cfc1a083bc84bb08d40038175048e248c545891e81ef03ac078845b01ed03e605f80f108aa117c27084d900fe017c07c825d063a0694082425d81e2115422f845b09c2136407580bb15c6221c0d28107020a09742fb85510c650696001803d0349097607580f108b602ec22a846109b2041c08285f705e618c431985af09ee152c18685cb04520972186cac904bb065416d41a5877a0f0427c835881f302fc078845f08b603ac076820b064e03de19e8251017503b6076806500c621a2076c86f00c222ca05ec0bf0026003c0088083010a017c0048007001a03b405e82930666050425684c30992133c07c80f701ea06943ea87cd0f961f0418685e904ba0a9c15087d10f7a16c416f83118c3a2c0c197425d8faa1f2c25787c90f7e16dc18487bd055a02cc2e48972834b0aa4151884d000a136c26c85cc81f302fc02f83330282133c26484c309ae12b419b80f90f261f543e687cb091612bc08987c90cfa19fc32b864d0de61be426a8413088e11a43e885e30bca167c3e940f9817e017c1998141099e133426484db09b20a4c15482a301f206943a4884d020200120d2c33b06661f5c001803b10b103e63f9879910ce2ac417483110ca62b9a05ec0ed001e004405e80f90e8603d400240f9817a0694194832506420c6c18380ed0026003c04180850012001c006825d099a03d407c8367104e20443f287ff109a207c2f484b1057a1224271853d104616cc14b861d0e66195c35f832f05c21f8a29ec45908a6206c257881c891312c41e883cd1042205c29e84890c3e1ccc32b86df070e14843f1c1430fb10d9e1e7885706cd09760d2813d001e03b40d283250012020c18d87e306422ac419487f30612219c0098aff001a0cd405e800701ea0974228845d15fa212e2e489330c87045c4b9425d8fe62ac403f825d0c8609141f183d50b661aea1f1cad107c6171a35dc6bb12321bbe0a180588d77045c499464389c60af608f811b122509760c085df09fe05b205ec1a506520c94190831b060e03b4009800f0022020c0048007017a1f0c3c987d50f821efc3dd82e300ca04443e3867d0cfe13341e786570c9a1aec360832f052e09743e882bd08ba17a42f384e30f9a12743e940bd834a0ca4192832106360cd4198830701da004c00780830012001c05e88250dde0ca4192832106360c1c32148258f2e209c40887ff05c6044433e867f0cae193435d86c1065e0a5c12e8823057a178c2f485e7103e20942d0849d0c251bbe42a845700fe0024003800d016e211442b86ee8c8701fc5588aff0fc61e6417181110ca619fc32686c1065e0a5c1228143110e11742f0825504922442122c83100ca1fc205ec1a506520c94190831b066a03b4009800f010601fc02f8009000e0034122884d099a0f3c05e84511096138a05ec12500fe0024003800d10aa117422b85c9017a211432186ef92261bbc02b464386a205b432147cf86ee1f3a42bc33f00092156006884e8c87003c008800912be190c4b9484f879e213c1b5484b879e02d4425803d077a213e1a8816d0301212e085849b0f9f015c489424595621f8c3cc8867052a2ba20d2c0ed017e004c00780110106021402f8009000e00340a084d909b6130c26484cd099e069407a80f7048a0bf419e884b0f861f543e687cb0f8e1f042f484af00ca1f243dd80b3041e1f3c29d896f06ca25d427c8aba90970bf419e820b06da2bfa3ebc0050b9b0cfc1b545c98b92139c2e64245848a1d0c002466f852218ee2bf8230848b091457f884d0c762142122c84b048a082c43387e306122ac431d828f051613fc1f185c48c7708c41f1c4ef0009091619e811d0232244a0d2c0bf00be050426784c90986135c25680ed001e00440428009000e0f8c0d287930faa1f343e5848b095e044c3e4867d0cfe195c32686f30df21354209844708d21f442f185e90bca168c3e087d305e6184a0d2c07f00be02fc0a083e315c6221c26784cd0992130c25680ed024a004c007801101060024003800d10aa069457f887b038a082c428815d04b209120d2c885001a001c0048083001e004c05f80ed07c6215403f805f02822b8c44384cf099a132426184db09b212b4092884f04b2031c337863b0d5a222410587990fae0bb408886830ca21a9c0d2800d0216222c001828f10ae0a2a445c009000e13cc48b4889867a094411a8009000e090c1118910909f2b8c444820b0fe61e643eb8ab105da044433e867f0d06195c32686510e66)) (q (ReplayFast.packedGroup 6 0x20a424684d50df6193c38e85d4848b0bf4105833d064e0c6418f815f04ba0f3c248824505ca201c41d883d102a20dc41c844915fa0f8a172c0c5100a12bc404424585fa12940598123005e04320afc5e10b46057c2ef85870b4204442d78833106a204c172882a847b018405f82450e8a04443f6823d0fd60f3c24884af0fdd0ba617e807f0622082c1fc87a105d2114422e833d0f5a1ecc19385b510950ba617482ed0f510ba61fc87a104160bf419e8307064e0c643db87a3096e111c17487b30b660d943d5844909120f8c3d7849f0b3d0f8e24385e906d713541b5861c86cb0bf425280b306ca048c01783e285d317842d185df0b0e16843d585af0f6a0b9617285e7091e0ba2223c2fd04160cf419387b7060e0fe43d087ad0b6e057c3d985c9088e0d943d584af0f5e127c24484e301fa11dc35d8643072d122625b83d507b61e9c3d8848d0a760e1e26a862106d72c0437b4365816625ca0afc20b0bc216742ef818102be173a188c741048a0bb422884570f5a1eac25787af052b03f4002423d85fa129405981a5024508ee006800700120214041800f002602f407b80ed00be0c44093812900c6122411d844308a2117422b836b04ba0fe4105823d100e20ec41b82950b260c24135881505ba068a11ec20b018a202c4028299047a164c257833d083a2024246825f1001097641683f904b908ee105848b070e0f3c1b2811107f208ea249c343087108ee2498807061208ec40a4493818a202c11e833d064e0c6440787fd0b6204644048491893e0da211ec29905ba0c14197880d0d82163432686b704790e1e10583f91006124418483871025124618c8afb1025122e3fc811106d71fec06283f90fe90d961e7820b0bc20d9408885df06d615cc193831f10fd122603080bf00be09143ef83cf05da110c26e845108ba115c3f687f10fd60a642c984af083a1fbc24687e7009b0ddc1cb804d0911046614c8118862300340038009010a020c0078013017a03dc076879f0622082c249836487f3082c0ae8180870f0bdc19e43658dc60cf2188c79f017e017c12282ed0886114422e84570f5a1ecc3d582990b2612bc20e87af091a03f424487a685db0f3c1b642e98c3a181439987350e55098e1e780fb0fad046616f85e90621044e17b8317067904461e7834f06c903b605f80eb01e22b5405680af08861374270846108aa0444030812701da082c11d81cf0226046414a829911a5073e18f815d0cde214208cc113039e046211dc2f70345073e57d85d305be234c2c986a48233232c06288da8227230c06288c681db03b445a88b7115e22ec2c98299083a12bc24688b911620ddc08b8396822302fc078845508c203ac05780ad15aa21cc438886b10ee164c08c8299039e12bc19e8875060e03fc43682df0d4903de05e8013001e00440418009000e03dc149811102261f0c43288470556049c1c3888082270a4c15482af0fee1e942458796822303dc19d8333052602f400780110106017c0048007001a044c088879b0f26018409387bb07f20b8c17482ed0f821ef43dc82a1031e1d52088c33b06660a4c02f845f05560a942488111024e018c11d83cf10861f5a11dc883070e2122088c83f10be218417481110cfe1a04326864f0d821ae41978263047512462488061024e21e41c38840892320fc42f886110ba0ba418783f8822703dc14980bd001e020c004800705520a8c15781130922244c03f805f0ce614f619d8333096305dc0fa449181f21244030830f0f220e1c3cf44918f3a1e543ef848b824e0e1e17483f882a70194031879c822703dc15782a9016903de05e80bf0026003c00880850012001c00680f702261f0c432884701e204a4221845b114212442c5411381ee02f405f800f0022021403f8009000e003456a879b00c2018c3dd87c70226054c48941a386320cf20a9c00d017e2b543cd87c7079e00bc02b815306320c7c08487bf097e126c06284e308a21f2a0c2c57509e1054e4438209005e06140824113879e02fc56a8793034602d405b8153007600f425687c5092a044c34186510dc20e1c28d825102920c3610481c2834702fc56a802f02a7122c05b40f7817a004c007808300be002400380f702a61e943cb8061024e04a403187e51032068c198830c8347082c0d184b1067a1f640d582f503ea057442644b183461f8a0d2c02f0009054e03f8009000e069429e84b101ee02f4009800f001a02dc22b85e50632042424c8153079e0da625f84e282a703dc05b80bd09620034003800f002602fc0d285cd005e179418c810909320c7c0e2800308ae004412a82471246101c0a983eb123e057c1ad83688bcb115c05f8245079e179408484bf0932138a2f2c457066a0c5c42745cd816e041418c848b048b09141b344b18962069403f8009000e14f60a18887122512c60d280f7017a004c007800d0a7a12c22cfc4bd09c514f6105853c896302dc05f824509620d9a29ec251067912c61e7845706d912b6250839689170f3c22b87d684bf12fc1e7837704bd0916032806315b5069607b80b5017a003c0418009000e003424581a5038a0c64084810508c600bc01d803d029a243c48a819b03121a7c32386db048a0dd20d2c0b5108a02d403f805f020e06941e78857097e1f3c1de448b81ee02f40048007016a211435181048913) (q (ReplayFast.packedGroup 6 0x13d637f84f4865f1b1c19746378d8a0cba000c6370001192632480008c7318e40004469897e11a2256c3d509590df61a0837c87df0d0c1f743ed86860fb21acc33f06b10d5619f835486af0cfc1ab43f186860fc21f9c34307e50e061a0838086f70d041bd437f86820dfa32ac0310ca91a0e113867f03151a0619786cb0d9119fe56c86b08cfb04cc03b467b89f20ee40084679805a022402c4665826604422b1c0350ac50f161ba8acf07d10efe20b866483ff0f1426d83be83f307e419a81fe8cef15dc278466f8e6a1aaa332c4671539198e28a86568cb30d0c32bc58109e1195628581b3032d190632080008ca700ec1a180048ca30204036464f807e19361a080048c8f1bd43324645883e0d3231ec63d0001190e23e83808c431c2438b45f78e121c9a2f4c34d0bcf29bc34c45e5874615322eec34d0a821b3c2eac7150e09174e54283748b9b0b4c0cc45c982b616de00086450d2516d630d87150e0a150a2d9c4190b2516c609980d88b3b107c2c9c34d00021b3439186388b1b099c546458b8c36150a2b1c13300f9156e39187028ab30e6c1ba454d9546056a29ec411069914ee1c281a1096d135612c815a896f29ec0c544b180160112257c06f00022a0c331449184260252247c54106e229e4385448b898218d2244c4c7086d121e5338186890b0f7c10d809688ef0c1430a4469879a11a2224c3d50936138a223c3dd0129107610981c2882714142ae424586760ccc28084f903f904c626a824502610f8e2bb834308060fc21b3c03100090d96019800486b715cc27843518a120e62188c33f0aee29aa184c6550d150bde387856285db00fc00242e982060012173c1730cf60b96388869681bf0cbc06f86c30e3e19e2170c117016d0b7e01c8004848b091437b42bd81120ef2122c7350d0d0456070824502290a663918712852f05e40a5426b87ca2a4c111426382b21a44544822284bf038c06a425d84aa052a122c67f0e5e19da11ec03d0009073e397872c82a7156c2728558825300dc00241278076001208cc58305ae08ca088c035021903fe1f480fb80021ba4384864081f313dc2a940f789f2004205ec7210cb102be1328a8c810b10bc0084083806a0012026c46707cd004e15d822480230cfc1ad400f8026003c0088083010a017c004800d017a03dc0578293028a03e43cd87c3024e04a403187c7079e03ec3e481cf08861374228845d0f961f4406284af0f7e1f3415087bd0b261074246804d0f8903ee1e78743094a115c2718491099613143e687d50f9603143df82a705421f443de85b1023203ec3e040f9828a017c15482a301f203fc093812900c604443a480fb1099044615882a305520a4c088825d02a608f412288070ff620ec224859304d60b9c3ee853d05be063c40a415385620a8c154833b06660a4c3fc8803106220ac2248593061209ac40982e702a61f6a12ec411018a091440187f5101611242c9841d079e121424682e5009a2002088c2a30552115c12e825f02221d4440387fb061203ec40a425f85460aa43a687f910060c2407d881284bb115c25282b105460aa406288030e8e1fd440583cf0922138c40484cb101e16c408c80fb0ff903fe15182a90f3e1e8418480ff0d09054e0c784b081ff1d0407dc0fb000903e6151814502a603e41b380ff00c203143f287ed047b114408840ff828a054c1b382a301f20aa43d2879f06121a1411e87ab04ba11443d684af01fe1eba12ec3cf022212443d684af0f5d08f60a9836708ae098a0a2c2af01db0aac0a540af81ee02f4009800f0022021402f8009001a03b4057879b0f86018403187bb0f8e05143a1823d0f92073c22887cb095e0a543e6423d85fa0f3c252845709c613143e580c50f7e0c7c19e8209029105163de87c3079e1d0c05f81450f92073c22184d908a211743e587d1018a12bc14c85930f7e1f3420e831f091e12343e987c5060a0ddc19e83bd07820d442a681df09e20a442bf828a839f1f241e7849102221f3425787ca828b1f0c22b87c3079e129427184c50f9603143df831f0dc605120afc02f00b102be05f80eb01e22b5405680af0886118422a88651102228445288a300c2164c14c80c510fa1074447848f063e229c1828145867a08240a240ed81ee02f405f8013001e020c042807f0012001c00680ed02be1d243d28061024e04a403187e51032082c0e782fd067a08f41938319063e110c41388110ffe031440e844f08a6206c41185b307c60a5440f423d85fa082c19e832706320c7c41388110ffe031440e84c5047a208c2d9825f103611241f1881f04ba124212fc2fd094a02cc2718123079a00bc377423d902208f440d82bd09c609761e883cd1042205c3f182e10d5108f617e80b30b46095c2ee823b8afe08ca0e7c20b08260cf417b81cf1099057e006800700120214041800f002602f407b80ed017e01fc02f823b05fa0ba4093812900c6057c221845108ba115c11e820b04ba0cf41938319063e172412282ed100e20f440a8afd07c620e412f829685db0c9c18f85c904160314172880f1016097c2d8829781fa1aea11ec0610e8a1fb43f584af052a1fba0afc0630252049c0af823c848b2014062883682bf082c17e833d064e0c6418f815f048a044441a8813100620c42d9829706ca20ac22483e3105e127c25e84e307aa) (ReplayFast.packedGroup 6 0x61e38e81868fef06840c4436b89760c541b5461f862a187a063c7471556031a3fac51505b2065a293c7250d36062c29385ea8cfb00d433e47cd8a2a1f323f9c03b02191fc621783f28fdf00dc0ca47ed805e045c02d47eb822e02ea3f4c03d08fa0dfa3f3c5ff00dd1f9601f81968fc700fc0cc47e1835a05223efc17900551f76133854c8fb705e40a447d98336062214cc16f05311f5e28284f08fab0d0404147d38a1606cc01881948fa329f434f47cd80760b640cc423d867e08f21bcc37900091e360bc81688aa3154431a4785854e177a37dc30103851b2e01182af01e50d4e22b844f06a51b0e2c0847f07e117d603e8077041a02622e8c5d10b7105560aa8a1e8adb071436541558fa626bc37b81550f76253429c851b06de17d43e886fb140e0e842478371038a14742b684e90d851cce0bc88f68adb1bf42d7816902ea15b404186f30f0a1e3439984c508811b6e01a88568beb055436a8a6f0bea1bec5318a068beb1b7432586f70fa626bc0aa87bb129a17d40e2818903421f322fac33f0aea140427886d915121ae44f785af02d205b40bb817504b21bcc36d82230822106c11a8359131e2be433285f50b4d1f4e0aa81cd091e0e8450387d1867e1eec3e7c08312991f36352892a8f970db426d843a8f930e841b847c78742123a3e2c2a1051d1f0e18f828e8f8305240a5819b046a0a723dec13903da01f23ddc3a50f5f074424741cf839e2aba290c5d50dae1a6c1d281d10a420622377caa70315055651687bb02aa1ebc3de84f90b02281c37b868b129a0e8c37789ef04ce153420887bf88fe1d52377c6ef04921a641178a6509a91ef60aa86598a1a196238ec19b0e391eee0aa87af03961ee6345894c8f5f05543d786f68f670d0c0d247af8a1a0d0c0c287a589f626ba345c3430105119601a8078873f0bec104833c839313e41ab4155943e0e7c0e4846509e6296c345816f02aa1ae44ff468b829609243d789fe83931ecc232850d073e1bdc2ba84f3082e178c3dc816f02ae1a4c34886d10dd618843d2868b039227ba3dcc14b04921ebc4f747b7954e062233fc16f0cfd1ece3d986f68f6b099c11147b38d76281a0aac26702aa1a3c348869b1512062435882228f630f5c2b847af84ce19fa3d6c4f312611bfe1c289228d9b160c12186fe8cff052c0a482350336088c33f818888cb146c36689ae853308d40a541c984ce105c1f283e907ea11943d6823504461ab4532829903911eb60a585a902de17440ac85b90e5b188434846ef84921bba1cfc72d073e287a3d5c0e30171182e151814a873f28b40e2851b0d9a26bc0e584f3140e253420b8a2f0aea14342f1839f0d5a1b9435c89ef04ce2a6411187ab07d218e415a82351256118c00386030c0205340a588f70c52182c108817f06791eae37286ad04ce2a6411183e507d218e415a8463014a1aa44b5439f94de299414c834b069a0e6c1cf856303921ea6136898e8f4f106c13680cc8f4b105c1a547a187a20d5a396c72d14a21aec3cfc4f314a51cb63d089af0f3e1cb2377c14d0462066c37747a3855206023d0c51b0d991e7e27c8a2c8f3b0924117472d8396071451685af129a14341dc856306ae1cb4008479b849a052a292c41b0a4901160d080448e1b0964113452186e214842a0452584d21c4a247c48f0a3a14942a081890c961c323ccc3a10c891e5e54486408baf0bfc30b444b8d36062a14ec18b0cfe08920e4c15b02b207242dd85b90896187c14e85d68f2b10041f8479388c610443aa4791935a072c4a547558b020fca3a6c08b00a91b1e36383e88e8f0024320474387422b0453146db8daa1b6414c8a89152e1b6c2dc474186ea2b3c1f34737856a1aa239ac3f707c917fe323869e8a3f03ec1f2448f86e2123c36e851f0c9606222fec5ff09d617f2399c0350ac61994099847900ea0f4c1dd472f83a20622396c55d08a2189c21d471b88c619922ebc5d70e361cda395c1cb02b51c9e53481888db7174436d4723856a1992390c2b504b208ca345c58302320b5c12c868a8e3f072c0c4471d82de052238bc1c50d3e062238ac31f06791b363668a2c8e270374004871181962aac320470f954a1acc11147098c921b741b8470580121922381c13300e91bfe16182308d9b1b3437b46f985460a3a366c50d0dfa1be437486fb140e1bcc37f846307d21b9437382990d9a1b5c0f8837507462532379c2c70de51bfe2ba850d0c061804314860b06791bf61268adc8df7105c50346f98d761bde2798a2e8deb0f6404b46f385a20cf2378c25102990c16255830502451bbe15a818a8dd313ec0ef86e382ea05a2370c32102811b7e0048aa48db70f9411183f5046a16a2366c4fb02da05a412c85bb0c3215742aa83d1043215c2365c25902d91b261ba841107360042363cacf06e51b160f881688d870e14360c1a512551afe04080070c7a197c02246bd82de07140b446bb8a1a0cfc27c818485eb0bd40e146b984921ade2c182d704611ad60c582250d63066c355c23502991aa601781170215028605280a10d4f088c42980ca8d4b0cfc0d246a3870a0dc22acc55d08c6156234bc3a306991a2e2dd83e90c32118c3014643807a190a344c6fd0d11192635e86488d0f1af435a46758dea19d2336c6f50cd91a1638f86f08cd71c24335465f8e2a197a32dc7230cb5)))) (q (q (ReplayFast.packedGroup 6 0x8e40544a5394a600a258cc4d709be0eea587cb0f00492c5e106833c962b07343db4b1381f621c2588c1e502d92c3e07580ef08be00a2586c44f08112c2e26b84dd08712c260d4819687270e4c2714b0588222a0a581c35d0736206a37ac4df094203c20efc0550dea016a0b3c1df02cd2ba617e82fb15d20ce417e82fb012e0152207c44f081d2c06140811895272a4c1f24aff8722024402c4afd89c22bee1ca80f095ef0c9c2e34ae980b60f6402a438f87160e3a37cc16d0df205a2573c35f004d2b9626f887f0a912b8e1c088b5102920c6139883102d52b7618c816c95b7135c26c840e95b3137c270840e95ab188c2fc42a5854a03ba564c3ef15920fca2b2c3ab0aca1e82567c20d012d2b2624c840e838307040dc833c95372a6c0654ac183ca05a255fc3b1070203dc1be4abd84fa08ba434c27f045d204643485ca8ff31264250837e8847108c1f74755869a1fe41f4447b88f620443aa83809577118c545440d886a0d62205c40d09ba102a55cc2d90c052ac612c841115092abe15a81c503310e3e1c784e2951f06a40ed8194916303ec1f3444782f2111a44ac317112903b60bc80ec9117161445847a189f21e8242ac31910a920a6414882e8fff0a8c44546858a1a1ffa049c8c50125064e2858192892f168434242f1892e0bc2545c58507e503e628680f89023144c4084a858af62afa409c57b102508b62bc822c8fe70b4c3f945cd80761732321c3430c85014e18080528b4711642d148ad806e22b2541c5010021220e1948882900314041ac42b3856620023fac03b0fe91f8e28b87e28d97117c3654a7b8b0a08ca255c585046111de255847694d7118c20883f294d306bc0a64a53855e03ba181c30314a3128c30a4919867e2b921a5c41f0695245e0e98a910a861754347491589fe0a240b649118afe0a04117490d8af216a2342c2ff055a184c26e85e087f708240fa429f837e052206fc44d053e037a1e5c57b10c50bde34283fa840f081c1e582f691bb15cc46c4193835e064a46dc4f706b5236627b87d691ab15f421683f291a714ac27848d18c3616ea30fc4bb0c3d20d631185c7106a2afa467c88109c523361608230857f0afc118486b917621aa465c4e90105232625e8438918f07442a0405380a6214a2d1c2ad0b461782462c2130131230e22d8406915b14440f5819888931bb41f440f781ee11240e4400f874a0dd445686d5001e22f6550806c8cc30e940e9866091770d641e78010917312441e983df02a522de2bd85070c051f9e3f3818c916b0dfc1e683809167141c2ba86090c0122c630982f9115f090c1184677868619da456c3a50ba522ae169803b048e08ac11884eb0b9a065c0a58209063e06ac41047e585a61f92454c2490af216aa453c3410c8611f427583f2914b079c0ec833c904f08c41508232902f0c5c0a6882702951d561e685810ff616043aa881707e1228e28783808c0b0f9c55c85ea81f3188c07c412f89760c5409742f185e21812450c797044d227e2c182c30bf52276152816a91370aa4150816a913313ac17d82ff0a6d225e0df814c912b0cf4160828e912700d4099866511230414091c49f0245223e012802b07ba1242446c3a30b25222e150814a8883000c10b820b00f110f622084d9087922261a1833f068213141de84e1086d221619f8341079e0ef21fcc2a307f1220e26781409103115c227835890ff135c26f83c090fb06f40db833c90f706d40dd833c8b870c8c26385c30c6921e601c83b306f91e86008855702a6143440343db87b61e842b7487795ee1e842b845498a02206c008845106d9083e107854907b6206a362c4fb0d8921d627f8aec90e70a0c0b6487188320f92437c213029121b627d81790fb61e34374814b03de0e7c076c0ed088f009422387de90d70db41ac449d893a1852434c3230c65078e0cb81990356069c0f1833c90cf06b40ca81970ffa21522a8c3270aa1219626583230c61154e2a9855d041e15c2430c3570022112625e844890bf0f6404c485d835e14da42ac1ad0fc2212442a814c8e83119c3a0485585e6215242cc51103292156105833c90a712a40914851894a048a427c14d05520522426c17f0291212e0bf814a909306b43f082a90299211e040801a87b70f6c2b7484582f22102421c4fb03e205b2420c14905f6052a41fc43501a920f6179814c9077119c1f44839879a0f02339c1ab0ce60bf40a648378b8e173c41ac4530bc120ce26586328aa3132c2a84831855e0342417c50102d9007606e801c878b119c1e2444988a21122416c3a506e91c1e310870690531404414482b89360e5a414c1690332065418b882785460c4a412c321019e13240a0466186ea19840374823899a133c2ae47e58a2e1f92410c2a306790d3e1a783bc900713f4401481f88322a7240ec58507dd129e299853505fe129c309454987a21524107856e903714041ab481987ae15ba40bc44f102b1314271481389ee188c2e2481188f60dfa407c583046108b6124822c901b09943f7c5b702b1024e04c8093041a1fba405c4530bbd202615885e0900f131c19185c30c61118623082b301e52016228845f01a9200e21a8010900311842f047ff8af62b0a3fec031032a0c640cb47fb893612841f840f180b6015c1098096816f02ec05b82ab01e11fe6231839b0701) (ReplayFast.packedGroup 6 0x143c5654a71954a29c2565c03d06f914162828aca8ca3194431e4c1784721e5a60ac57b0b952bae27e8aea98270cfc0944c11980a006a607c5b702ad303612c82b514f5300660086a09817099c59d463f8c7e01b23cbc797044930262168ac88b170e940e8858a980f0024602c65b0c71300e38f8c0194ce1caa3e8c7d103112ffe1d3834c95ab15ec56a4bfd8396055a5fdc57f045d2fe61588bf7842206023cec5790f392fd6375887097e705dc11f814a8877131421d416189ce05841174bf197d605b4192833c921b09244864bbd8b0a0c6c5de4bef978e03ba235c6110c2e11ac2518bc097db177c405845907dd2fae0b5820b02d92fa617c83ff8c2212741ff861497cf0aac5dc4bc788aa116c1f748dd88b62f1a04cc2170131203e2b788dd0ae11f1617f8612845308a43e242c38586203a0a9c20d02a52f9610b814889cb13942984b17863e2c5a5f1c3d9072d2f862bb85aa8ec31d84002475b8eb600121efc28b051e13fc0b4409587be0252584c4ed16112f7e01881ad03212f760d38bdb82fa05225d9c57904922eca37dc2110df52f662808b4c97af10c43df4bd584522a2c5e080b30212042c01a882497630bf442843ff87fe2ec25e9c00b0c712f460e681568dc714142b384a684e30774371424184e209041174bcf83de21ca5e6c0e3111d12e60038b20865f12e4197868902592f2e144816a84c705341318148979315e41184abd957a09f4273816a978f02c407741db83d2076a5e2c8cf07852f0e2078bc18b0a0fc25d6c7f917592176285885c936709240a349ad8daa156e2ad858a92bf26b44d983f712bd2efe21e843b08a20d5a5dec32104652eee0d5824302992ed60ba8bb4977316141174bb787be15ba04ac21b01292ed60d381489767205c1184bb18aee0fc21a5c2230d5a29bc1a54baf884e03cc068437f89ce13941bf83f107e612845d6c44f15c52b562868ad49757045c02b428d86420a325d4c2db0636041a5d3c117020d2e9608284c302152e8e4ed81d313492e661048b988ca31054328464d807a19322a8c551164d2e861d98b26973f045c0ef47e38d261acc3f1815a973b1b4c3768754969f00d45a745518a2a15421dcc03d07712e260188b88803b002400e447b8a2611ea076c33b01d9198e1a1866290f313f443c4b1189f62c42584c031161121a62be8868951f00c45474ab9807a2ae2593c03d164d103627e840c973702240144b99821a0c940fe4b97822e0412037c06f08c62bb615a812502191e861a08aec815f072c05741db83b60cf2010c5010f421b140108877843221da5cac5750a0e24625c9c6090bf12e461cc837a971f06bc5594b7b84ca2dea433c03110cd2e3601b8196870300e41c04af58c122bd25c5c2670e552e2628a8866970f18242994b85849a212a5c1c0db01ad2dde2ba8b769573144c55c4b278a262c9a5c0c1af0fe9121e20b848707ca1b943768a650d0e2a4c3da4b71839a061a549c235043e2dc2243c41715262a620c3c487046a089435686af14ca1a6c0c38156890f052c0a6816f0336121c0ab4b7f829605340bb887a96b31acc349826516b2056240fc4670742207a406c2651019236e28788da96fb15cc56245518aa21f3233dc6090a6108b613d822c8acb06fc559446f842e025a1dcc50908dd00861dc867b108607c4010835708a215941b6448b866a122a5b7c5a710962dba5bdc897053e098e11a816f04c52de61948634952316dc5484b478c122d1c4594b778c1216aa5bac82915be0cf25b9c26715212dc60a5816f02b12dbe22c85de901b19045448b5910192db606e80ca96d706bc0a4467f84ca19fa450c26511412da6574825696cf07440c6446f87520ebc271838d08de0dfa364c64901fe1b743644b3584ca2cd25b2c2bb11412cd615d8b348cff073433f880c9553119c15d8aa896c706fc33c4b4185762d025b0c4a702992d7e1d988028caf143432b4833906617125aec2990f6920a60d586f08e770794288882886130c2439d4aed8a262bb23f1c227038a0ad43f14ab584aa2ad45594b5b835a2aca5acc29904452ad60a5819b02de2ad25abc1cd03121c740ab4b55835a05325a9c4110cf52d462d483038606169a5a7c33d114a0b3c0c84b4d908a1e340bc87db02d6052c104831f11360cf21eac3d50a912d2e13681589693226c1cf41858a2a06125a3c5f9168b0c7431a47a1877207c43d088429687094c0a64abf8a1e2afa2e8c5d10b51172613285c896832a9c3504b3f84ca1c3a59ec1d300dd2cee11c822296730964417439387220e4a337c19b0cdd08865448220957312041bf45518aa2120455c4b21954a2c821f0c3e102a91ede044805688cb07443db4021877207c4362846500420d5a43cc42506c20d621c0c87907660e0259bc26515212c8e34986b31646056a59ac1cd15192186557815a9067172c1918832870321841c04b3387ee0f9a153c2a70bc129d61d18a748cdf0e0c33c41d58cde0752598c2bb03191f2636e87c8965f06840c5453d873614f2596c6230c052ab655685ce965724b4005896c94b724d40058974939708542b84959939625644218a5a964b0d74592406b954201aa594c1c502ad2c9e2408380964b01fc0144b23955e089a590c69f0e3d2ab630c85428f4f2ab43d34b1f8112009258ec08900a92c6e0bc86c48153)) (q (ReplayFast.packedGroup 6 0x2ddc15683970bbe141c2988b930c12141c2ba85fb16ee185c2d282ad09021bcc0dc8c4a872f18242838b770c2e0bec2ba85a5055a0e5c19e862505a217ea1cbc1b70c2d07065bb8617028615d430485a516ee0ab430b82fb0a0e0854298871f0382000c12e887d053e214c18e8329020907061a085070c1215d42fd8b9305a2126c0e083968e3f182428385750b4a2ddc15686170e3e17ec168887c8e3f1384156887d055a195631285de842b141c3048575042a1bcc19e85fb0c5218942b784e10bbd1876129833c8b3f126c2cf46178c1215d42d28b77055a052457a85070c1214cc1eb85750432094c2b7833d0c521bcc2fd448b891615ba239c86904fe13fc239461380760b4c2e68c3b032d1006236840107d9184614282750679156e5b381d10ab61a622ebc57d07e516be15588dc8a5b195442a87d28a570b6446240bb84aa02ea269c2d3045513460e58a7f0e3d0576105831f02ba07da23bc4eb0a2a142c23b85a6814f002406e80a6896b14040b444b384fa2fac3fc833c892f001c552445d822e221a1d4c47d007a1fa41bd84eb075e0ea41f883f30282113c25284e288872f445338a948793099c0ac4387868615f446c436b882e2a7218ac995131a0fdc4ae4309858e17ea038c33f068201c41de430789d20c5c56e413180062e92095c12b0c2e052c095c52b05fe0ab424b85a30b42184c15985e109ba114c22e85d70a5a14bc0a484430b5e178c19f84ed068213a410c856f067a14e43118a85060e0c7c190855d160e017c09581310f1e12d43b2413189a613441b584b30ec504ae0018309062a04c43c387610f1604ac3a7431580061de43ad877b02561d22098c48d07920e1c3c787650ea6030c09843098efe1d2c3ae87810257030c18a83090255166e25f810c8a5714ac40486110c26166c30888090c261872407c3210679202630886130c2f086440485708c270ab42d085da8c2313dc2b78219042a05222b5cc3313b914ae29586110af6184c19c833b0ad6178426e88d30c2d15ae308852b0c121a142b546138c2214ac342856e8c2314ac24b86130ae61844404c52f0299184e30988d30c2315c419c86108c27125c29585d9101e20242cdc215028d14ae63985df0bb613742cd84f10a5615c42b583390a1a184a639c33b055a0ac430ec5710a5e051a309c6130c2a166c3eb4315862a1872638c58504fa11cc1174bf989b6138421c4b938aea141c5c9447398da29ea1a8c03d08e6136c26b864306a20dea5c8c47309b6135c5d68a8b0a1213145c845a984aa2acc12e8bf90b5131be3ce8785121931b65f5816d1136068a635c03908f50e460df839115e910ee1ac843b06ad0ede23e83ec87570edc1d54c698942138a633c4a5080d18ee123857f18c6091c31d473b89ce1cea07ec25508060f8c07e80ba80972acc12a8403009602ea632c2470462318e40b822e90e707b44394c61862e0c840824c5f83460c940824c5d822e02d23d7c3a30f5d316e15d829c890b121404b83d90a691d36016874c8d971034365883e98b3158c29e85b098af315c47280071225315e005800911bd315614881750679314e19a82770301314611f839e960f1384583406b810201ac31c4c4f89fa10b4626c3f3119f0fbc00888bb097e12644674c098afa3022625c4e109ba0e5a624c4bf079a138a019c03308f5311e0ee816498730cc419c81f48e7313dc61c436586820d92211c3fd0845179e39783a70bce0d220b1c1630e713116280816a8aa713b42a947b1807615a628581af16d6154e0cb8195029a213c10581a281f3188c28680f90aa615a43d84c43909e076c42c4c418336300a073c359165a034c073836c900b20144354c3f80ea026403e43dd81c600ac01283dd06c5050608381410215075e01d8197032a0b3c16281d6915b0b6445641d783ae0cf23cac46d0f2930f620186c295a72b4c4a54bad95162eb45e04c3b8462209c1cf482184322082404c219101e202261cc6230a1a155261bc2cd0c060c8c1194209861a082419881fa986b12fc1e04bc584ce1c3a5d9cbb30f392afe2bb840307dd054e10d815282830c6c0a045f587b217d2398c02d0cf20c0402b42f785ee1cc2451c03d114525fe2f0818104222aca3fcc16d064a226c0b580d101b21154123817901e5068e17981a282c305340a5822b02c22b74189459795122a5c2fb822507ce165c2f5473b82d205ac0a581490e730c7c5a4468980761cea04cc3d3013118fe19c8331032e064428881fc8c330dfc45a842f157e0ecc1d783ed0ff22f122f6c3a703a618fa209c5ed031a18640e28412825f1ce4344812e92f704cc0684979897a041a25dc97912fe105c4bd412d857212ec15d812d061218721d5c3ab09c501661e68058986727541fb896098630ce419d8256985f11fc08c8bd50d6d0ba61a1857d051210c406c82e907e50da62808a8311760da2616c0e3179a01240124c2b8266034a319c4cf06521454288863298530b4c11949ad874a26b41ba4b2d81c6034a462c57b0a1a2cb2363c4670d8d08ee140823a8beb0144462413b806a04ec2fa4c2789fa1264204842d11760da40084c258a0e21d2611c4fd0b8930166028016984310b43df4c1f857629c248cc3a306e119ae2bc8918814f1d1c33580a6983b13541194015802a01a260dc41901fd306620d80fe9597) (q (ReplayFast.packedGroup 6 0x162c606855a8b172344383858a8e27263c47b871312d52a6e4a683a514590bd661a83c109b204dc17a8a9910d516ee1d2855a84d7136c57d40a1838a16ea04fc41b014209ac1f2809f15351e9e20d8265167e1c44051851e8b770ad42ac412f883616ec09787a6986f11745874c3387ea0fdc0dc8a18954710641d08aa28f6f00d408b87b68a9b0e840e6854c8e370ad438d4c2b894210225d8c19b08b92e6e2db8bb08bf305bc5cd43778bf20ddc3004c2784b2088a60fc49b0729307620b8419132d302647c83e111fd30060a8818897f710bc3df48c3912204322acc50d09ee188c2ac88c48a631fac4618c5c895b141c0dc8609095a14c25ccc03b05b21f345cc87f493ff22cc1bb8b928caf27ec32b89fe8f4f1e9c5a54bf9874a0dc232bc4f90cad2fae21688d518120fbc2708c3506a51d2e286862309ee1d2c39c487991aa10b443c8c2707dd2a662178b2c8d1b1a345a54493898a124a542c287150929f61e883bc902729f4390412b950a204c12c815b038a1ce42ae83d102560ef425f8ad48a0b0cfc282486184ce218454c4be787361a8a5eac1a115292bb62088c2a8eab072c5388aed095f072c25741e783ce1bac36884170ea92ec60e68bb114e11c86349869f0e412d9609280d68a7b13dc29e420d841a06523d0c4fd0f41216601b81eb10b12c4620d883a960b16045a44ac188ce174a531c5d3160a03fa43bcb05107515b615d856c900f118c2eb456d96ca15b453847938742298c3c9837483cb14445608b1103ca21dc4038554979f14442784bbf84d21c3a29eca6514de188c286815902ae09640e28a850a7a1572260c4c1054d2e965d28696976f073460f40fb81f601325d8c2b518391f2632487c8975f0e841df4311885e0c422dac5b50d1d2e962318ba497370d745cd4ba588222a2a4d9cbf310fa26ca5d1c57f04fe236a582c39b16092e7611c8224972f001c3244b8d883209941354b7984ce1c3c55282350d26052c0b783c896ef0cdc56b4817848e205a1a5c269069507060bc87db03820592467c6cd06790c462bb88cf06212dd62c28b49885e233c3f84b47835e098a40bcbb9102e12aa5a2c2490af21e742d587fd04fa215417c8230959715f45654b1b8496212a0e4c4e307560d7c0e44a5394a6009a586c3cd18d10fae1f58b0c961710bc1f64adb85761e5a567c2f305b52a8e1328aa302b129462628b0b07791fa61e885548ef313ec58d475383a229c2302cb9309961de22ccc1af171916562ca85990c090a9e2e282a70b9d167e17c8a50871300f423e87e906f629b41c443698b0a0da21d9c45708a220721d4c3590ea6139c61a87f0871b0f6456742fb85f6070a17ac3f307da15dc56d421184220bd21c4c3b307510df601e83890a1200f41dc837c871314241c683890b3e2b8a152c2a517ce03ba59cc2bb0ab52c6e2bb87d69617109c2714add8fe210bc27380108993220c26443698a020fbc1b483f2959713fc46a842d06d20fba556c41914e9192e34a864b0e410dfe01e847d06fd2a764b588a3801223da396c23305e608ba1d8c6f7147503de1d880f7114502be15d80ae81ef0ec407b83b1159516ee1368b4b0e5a16ea510c96d14420fdc51b49a996920fea4a2c9cd128a072c4d4489f82ea05dc19e47e382ea05dc30e8b7e8e6302243984563810217b21dac1490296066c11a8c5a873f0ed42b141e784ce1f8a0ecc1d903ce0e7c0d18b8c90cb183c44f40b381662142395c0b9016a2204633446b8b0608cc30085fd0a1a170a161c46b05fe0b0a390c6a10e421caa0bdc17b188d201e4038865002129ee5e08a7b0956042c5ea8bb08bd30e9c2f48b66951f105c1fb851e950f0e8c1df4a7f84ce0aec600447b807a11ea211c41717390f7621183dc939300f4240810c80bb01fc02e48db91b608ba249c33f0925271e00f80d08c7f06c4018863e937f00bc5cb49b98396303a4dac60f0a6517fe2ff806c913b0abc44e497f866a0a3a49fcb3910b5237612c8aac8ebb09943ae478588c6231231ac7850c6a24fa3c2c215174516ae2d385ab08b21e1246dcc6d046523665d780d8869f13141a748d3851203621b4c49911020da2436c231102e2fea434c33518bd03e627b80f890ab0a8c62a406b800e01aa404c2b112fd04ee26d813a8ef3141c3bc47fd8666314a2a9c0030aa51fe62c18c368f1f0d0446d478b963621b2038c4cd00e108a618b82288f03126c624477f89f62f3a267c4cf16f11dee2888a8e8ef315d45a34765976a2dd2107c20f09691d860e583a302ae2b341b8475d84d226d2264c5cf0b8e2c2c5fc84c908a6138a3adc38508ce2a1a106c1f9041a1ff40fe475389f20d6230fc325063e0342263c4c5098e1572097c12f0c3d1d2e1e8855c884b13142718425077518d631a894e8e93114c22a85c701a22efa38fc96f039a258231ac1cd1285185e4b183f713d9086e10d8bb68a9f0ed459344bb8976153c4df8419138d153e20d841f13710e5e1338996842b072c0e889c883732ddc30b81b90aea18242d282ad05f608521bbc4c71689070618c839e83731824283853116ee15d42d282ad072e177c0dc8b27038106e6304839716ee15d42d282ad0bbe141c29881b90c020ddc0e0c617037e312a0dcc1b90aea18242d28b77055a0e5c2ef84d903820c7431a854f0fad06e62ba86090b4a) (ReplayFast.packedGroup 6 0x2ecc2c2836f102e0254545881d159211d456c83b307820d5204ac0650f660dbc00882f50482205c62b8bd917660d4c2c2842108560a9404a84e308da2f0425281df05960b040f2822f047e0cf40be888f0291077e0ef8232812b0dbc008806517661ecc17a881706a610841528c5709be0d7c573888b17c602541e9835709ca19da17ac7b300221b3461786c308fe1efc16b811910a2077e412810881fb085c0ef40118022308403280fd0f66097e4958183801625aa07ec9ef129a0bd412f898f05ea097c5ec855b01fa060c28e89ae8ab7156c4be89830ada265a2adc9d70eba156c4d7458b8396061a2b6c2670ab7021460140119796004222fc901001225d2217c92b0533001c47b428d8d0602160cd82628023253435280650532117c290842f051a248c042800b09f200444b1428d867e001401d852104be296c146854b83960aec0c3428d92c2002c490425f97b210bc54c828d04bd14865ec89ae88bf0cfc14c8005085e1484280880110d6220422f8b0b0206034a290c33f00ca001429086a508ae13541618a7f0076150647680071241148603286a511d6001c48f40fd81fa215a14cc29912990ea6485800711c50a6614c89870f660bd414c83a912fa215c4cb899914fe00ec4c043ab9236001c4734299853227ba161c8ef000e248a14cc3ab05861484132829904c6066c60189e08a430b0c032885714b603f413282630336300c28e42c394620994057851d0aee275c2e18a2d15360b0a28ec26504c619dc0d789d689ab24040038934895715dc20185a888af23fc0038932885b23e427988fc87570bd43d989af075305e407685010f1a1f0c0b542f591ee019400387b312550b0e30d891680cb01944a642a78d261a7c5ab4299835a098a0e9c6f712ad01960e98c2100ca0a640e982a700ca0b0c0e94065853201941d483ab147e0bd44cb43ab853201945528693147e2cdc4fb43a98532074c03283a917f62a94349898516e6267a1d4c29900ca09b45bc85208623052c5fb814c853317840e9c36f05320c440e98241976609020e9c2991766019414c881706220dbc1a981d30b0a0ea44cb89991326156c2da8980875316141d48a3f17362a442c589de875316141368aa515221a4c3908b4b1576276a0e9c7f3154a19241d4870b0e3a1b7413683a503a614721d4ca910e390d4e2c2842f103a2b2456c845707520d52188c299062213e41b78bb3085a20742c2833f156e205c4368ad906a6168c2a58c2286230a6427c833f0b0a1f5c188879d049216ac5f484aa86230a640328585154a1c8427c833f0b0a1f5c2e188d0853301943448311053213f42be8b49085a267c0e983a5154a2a4438588dc85330c4403283ab053202161b789f309aa118c04284e70fe113560e9882d0cc21b540928a6509aa2a7a14cc31107560194552869305320bd631e84151522184c12c8125153d0a6614c8a3e810b10bc45d82f5010914762a08bf90a3a28e21d5c689130a0c4434480651326265c2b6899886231a2427c83110afa2d244c284f9062215f45a4868900ca0cfc562899916822602188c9ef09f21a2403283ab0aee0c442e18aa50d26265c5c58980851b1ffc14644a392da13cc4b843ab80ca1a2444886490dba2a9434984f9115e02141cd85d306e2118c1c18b0b11020eac251885d0532277c5a08a46915f0a644d0489180ca2a9434982991023290c2798a3885332f1414c83c88fe7265427989908e3b28f42798a348e272c84383c71d13711bee0a586fb02991a26032880d13dd198e4fe84f31401195e125814a8c270e9459e45e189f21962120c42d11aa13f423a82410b0a2faa2e1c33f0e0d16d628586128adb0e940e985b516e5148654889f286d3228455785c880cb26bc03285850a02236c12c836908222dd440b8b4d0e251006169803b11561fcc5dd889086c31ba4467426f84de09dc3748895115e0cf2153c5070b0a11fc3df82d70232170c3014241903a16141208abf07fa178440882a686a7161440e8353159107963ff829080231004008835906c20eaa032c1e5184226bc0f2894d0a020cfc2c088630ada0cfc1a289fd0c7a198c32b8521139d011635183850fee0194022456d8ada140419f858110c62c1433b81850d1228b43dd89d68d13295c4ce8a5913ca2efc35884648cef1bdc515456d8a0219620f2c9af159607922a5c4cb0a960f02209c39b082507960f2894c8a7f2d3447b41e593de192436e8aa5135e14040f28677146615b44eb850b0a2228ac29f8a2c83cb1a240f284f314bd0796344851b0c921b7455285010ada14fc4eb81e5145914fe38583a517f21a8c5b0861b0a7d2d863d989388d1328ac3448a330a0215b44eb46898a022ed40d7850b0d120f6c5b04abb82de2daa4d6cc2d02912266154889904ad11ae0d78a6916d61e8c2858219094d0b0e3df86b908fe0b5c161846a8ab7156c0e88411157626b229fc51d0a7d079628081e4875310bc1d440e79176039a0b0cbf302c12b760178b9e90db15fc4364869866621a230cc61915b921e62be8878979715f46274ba389fe2e8a2ccc50b0b310fae24c83ea8ef30d0c3bc4b878a0e2e1a1a7c3cf069d02ce17e80b280e30f4c0384afb89fe2f2a120c57f04811d2626c874891a3277427989d88e0f13e45e746139852184c18f85cc8b170964614455b874a))))) (q (q (q (ReplayFast.packedGroup 6 0xe64065898e8037099400d8158873315d412e8b8f16b6053c24383f5073205bc515892b070a1f340e28157181e1a4c0038a790dd623dc48c83e501c62bb44a643998aea09543a983990aa2286a1cccb8f0732284a243c2550f5616a21ccc78f0faa0e62227c0a1076f1ec433b420790522f7458d833c8143028450340d39636038c0a680b5017221f42528407089e04d406940ad8af602b2065c26502b21a4c33a86eb0832032c43880db07ea02e2050c781029e02841038a31143e099c20b848706aa1c642dc858f145d081e2ba825d04aa18240dc85a7080a2dbc40440ad89ee20d2050c9d70f0202841258255015a05bc0a481b710fa18940cd857b0a0e1bcc2fd86030a5e118c2408a13040e28b427b8739063e20da103c1cd07421f42056c24b04aa08d42bd80ad145a13dc311853d106e1ab461340ad846a146c5e88b710d1e1a4415a82b705721754544822304b2099412d898f015a25341db82070bd902864eb814b029a05bc0cd8443145a1a1429e83410d321b5450981890142062a3c0ca070cee09542ba89d70f0228c43a98a1e8f032acc55a81c5039a28b4310c7390e96272a2e8cc1d07d1158e5048a0b17aa24921e4c77907921a4431085d11446252c494856311e90dde4a38a031412283c5058925070a0dda3bcc953126628fc2b188fe8ebb07cc09f80748ba3099c243841707ea17423a9c267090e105c1aa83f50e321742393c14f0c6a2ad238ec71d141917be28686290bde21f4299471b83a615b4408418d839a0e84136818d06ea1c6c4c640ad806a18c409980ad01a10e662898481157200f459388b50786133426b8107022e0e62042c1d30fe6072c042471d89e62822385ca3d0f7628da383c90712b624e400386a18e0e12e234ac79f149d06d60da887b0de61a2609a89be8d072f340a4467f8b06319233dc46706e508460be8247029a1bec10881c3016a08ac19880e303c9150e0ed85110076310c0cc84d1834e0b3c19e44af800e1d6a23ac14d0296066c0b784d0887705e45a24415802210ea197c007065d0dfe27084748047008c1bf43478a0e19ea04fc269013d09ae01a87bc841b0dbc057403180620832096c4d704d504ae1d281cb0ea619fc552837d095e1c2c0968542817b1c143768b3280d71a0c1ba40698c4613dc28683a306de0d141ba8a750daa1044532812a80372fd4349401983960e8c23640178822096400080bd0c7a10540408017068e006c00c815101b62d94034401784b2001c00080bd010211b40358151024a2e0c00b46878afa2b0a1f8c3a30b0a0fc2341c8bd0da9198626d843e8b87170c4cc406f882a01ba184c623061119661d186a2854b0d0c3bc82a48a3b0e8c28e46058aea0d042408b2709e23094302465187462b02053c10f014d17fe1d381d10bfe1cba278c34109f6143c27844239462108c50f464b874e11b211ec23d015d025604a846714f21bac43b83748c8721fc52842a5984a0a92184c5070611116e3f5845b18b90cbe0408c10833b0204236818900d2067419746318266041230dc4fb0cb11866286855510ca2082309c3a10d45178640c85368b8b30cc4b343098c1e0c222e1c98b13262ebc4cb45b785b60bcc5bb413b897e04ea063c0dd018d16d624d84828ab70224587454d90fa14d2089c10d0226041a1edc5270dcd02ce61280b2841f1404107821907b512a614484a8884f140444e842704e6035224fc49f0905148622c85c48a3b2234272ca6b0ba50b7e1a182de895313fc46980d5113a2fc21f9c4dd09b2120a0f3c3a1158100fe28b803f03cd02ce15280b287e3192c40986d317490d4623e83f107e6113c21f84c506a1123e61f816888eb0f643c0867c80df1a6c36b806e84db107c136854c88db001c328442b870a002c3844421965e001c55343ed85762cba1e5c00b154e1fda1dbc3a7118d0ece0058a8e871f1a845338bfc86ff13f4206843505122012037c82d074a07440378b66815f02bc4f7437d8b6e2e2a057c0af14250dde5b98acd17f10d8619f84fd079502be290833f06fe0d84519837714621f3c0088a1f039602bc1be8aa8851b0aec146438980161e9a1c0caa50d261acc430437f8a420cfc1b08377146213f434283cb145a28ac0e6848f010a0df61cd8803131d0dde2b687ce810b09940424361867e049c4eb40958d3e1acc04a8b3086bf119c5314023881a2bec1448023107d0a36132828c86af0ad45328b2903250d56343869506a72d741e4434f85762e7217ac00b12c50bb63d6892c816716043df847f0d86141c207860d06ed0216042872680231a2c00840538a120e02008c01105ea0d3c029801108fa02cc545405380220cfc1768052869f004401f851708fa0e241bf8643116a0ebc0a084a909c6108444083b680a7004402982f588fa00f4536861880a7004423e8389007a02cc45383f307da0ebc2bb8b0d02820ff4029884f029a0b0617e82568167004401e838908fa1084215837d071e05042548ae309d60fc405986fa854b1efc23f89fe848313cc50a41c9942a13cc50c4153912e226414f4095838a24fa032cbf306c100460088a12805711f401e8bac80231ecc008858500ca0dbc04a84f916ea0bd440b8c5710f22f64626842108560a940e4846d178212940ef82cb058218c40f2822f047e0cf40be802500560d3c0a940958022) (ReplayFast.packedGroup 6 0x2a9435982bb10b629c43cb826104b6071c05d871e82372a9435982bb10b629c43cb826104b6071c05dc2370d01024e041895a80fb312c615406b839611b200dc6b10ddd003e00d8817001e091400d400f93de01f400d8343001e02ec539811b033204bc0498129053e072446881d30746072c0354129929a081c4eb4093817604bc007801b00fa066404940bb80fa2c6c00d8343001e19341188129017606544c78265072e003c00d80bb105200443d8854303921fcc17683a916b21b4453c86450d2e19641ba8411100e28e2118c07d00361ee4007805f13ae081c3418230840f003c0b7838f057628ca035c21108c601ac3e8807f1761066610382eb16a902ee4148b8f07fe02ea0cac829032904ee0a48841083a009208dc12f04aa0f8c05d8897093902ee201825517c102e61a18686812711f4108407d80361a2c0a7801b09560edc4f7894d001e006c0a784ab13ae11d4049807d1461024e53f8a3280fb19dc0e5800f003600440a7857d070e1e540fc8a2d0f8a0a9c3688a79140e28b42be8011074e2ffc20885d707de118c23e85a3105a07fc45f8a190b122302021c34307c60a5405d403f84aa1bec05d401b808622ac00d80430126287c4f780430f62010c00d8b1b1052065411e85430c9a00fc12e816f131e284c5168aa3140d00fe00781c903a61fcc1d88467155a1c7200dc0431156010c00d811b00860bbc00dca1f007e1b6c0078043007e00dc2b4864d00fa27bc007814f0cee095412e831102de0abc05c83f50276006c503413b9322262c4cc88e7095e246a05ac63906ae1e5a01fca1f008600ec42b80430f6200ec414800f029e00fc326800509da13bc4f780b504aa2acc12e813b16a205bc158854307920dda05ac7f30606066201fc0430f6200ec007814f13de00fc1db82551566097409d81a702de0f1c07282b1142628c405c80b508ee0d541fa83810dda013426a43c78f6200ec4148543067a0ddc16781350ef204341aa841708c611221d4c3a3074a282a01fc0430f62003c0a78677027628c401f8a0686070bb455282f7800e10b2049c12909da20a458d8092832b2c6c103803b01c6001430f84ed03290bbe0d6819188ba2f9456e418f834e05241058190823706b408b874d105221245a7407d905204a408d813309da01f4049818f109d0bae167803b022e21a45ef42998ade206426f87c510b90a36195810d020a18bc24f426389b212f4260419984ca2c8a049c037114a065203ec03700fa01d41e98092832b066426881948277095412e8ab30ae604ea021c64d008508c61188265051a098c6208954846326642a5893c8137026c1d489550317190431e82bb15121a6c35a409b8b160aec49a84d50d422402021c0431766026a09dc3110b520ac4181409b943e04ec0218a1313ae2acc0cd8587013627bc23382bb03160a7425b869f0d3a1bac2fb83e7107617ac24684450a460bac17b86068423045c0178ba90d5104be12881bb0299010e50989d7008604ec33b8897046a091c50f804113de034e23382bb044a0a7435986af14f21a6c392867b06ea2cc42f583c7038e0bba021ca1f001e275c0218247029605bc31d8a1301a624d44998475121604bc118891a825f1a3458840d39426275c02182990422034c123814b029a066c0b7863b001e11d40978467090e10c460c86db1311121e4a98c19127904be58a812e8463091c041811b09de318a108c63b048e052c0a68475000e053c4a684431636084443e8083059613bc11844438db623c2218ca0f0db6254a14cc04313ae003c5098299048e11d40a6819b029605bc221863b01a604bc2338c1b131d034e02189d7048e11d40a780d3129a0c443ff80e512f50a661238475029a066c0a5816f088618ec007814f0532034c60e812f10761b9453281590f5228c2097c999025e291a069c247029618ec0698210881b001c47e4043945e27bc49589d7143e284c021813b801e28ca08dc665006a04cc318811b090612f4596813a8087119c15d85950b2e0a7436c8641008619ea042c33f15d5003e007847b001e205c0078653010902ee20180ba872f2d1c0e94085872e02144eb89ef001e0d0c34287bf0822284c51882670f72072c2f24085810a0e5e00782458022281a042c9d7001e16040088343029e1efc23f8411010a141c4318503145a16fc30182b50bd21ee2042c00f187a0212050c2a70da229e43c940858686020c4eb800f0f7e003c050814f0c6a10440e981c9010a1c2c1d1843109e61f7451c4185867a1bcc081c139137d003e007867f13dd028633f814f139a251455a8662801f02841cc800f0f62304c10e820d067e053c33b8255030a0c4412287cc81cf020c47140cb800e24aa007c0a1067e020c050839901ce032c081800f037e2dec1cb8262801f0874106810313ae003c35d871a82070874106833f06c21a14007c103029e18d4476894313b62604007826508c61cdc54640cb843a083420684a501962034243440d843a083419f83610d0a053c31a81030a8217244c041038e4e0212073c0a10d4a028419f8005043a0e64106836f01ce032c38381018ada2532073c4fd1006103421a83cf01ce040c09b8101118a0f02252c54108ae15b41d44487932e15b449e444f90f605221ccc64d1425032e2a08b7913bd02865038a1f0142113c12e825502de)) (q (ReplayFast.packedGroup 6 0x2e4442881070056060c1a8402b88fa2f04545802b0a1e00f42c2801105be033c3ce809b15b21fec1e1837a83071614095802b0a120ffc23e8a8b03061e7412485bd0b4d056e0ad81991766279a0cccbb302b61ecc007819d008a06620cec15b0b0a0d0c33b87d714320fc44658950833316145cd8a3c82b7161c0ad81838056142433b415b93ae056c2c287b3001e28b412f8b9a82e32e6c516415b93ae0d0c2c281510fae284c1f888cb129905462c386768257090c4664129836e1b8a08dc33d10fa2f6a073c02f05a62eec4248c2917be063c38a40bb863201aa054c9670dbe23ca04dcbc3151501ae19e887b17b5011e17a8922808b24c40058970807324940058964803325a40058928802b275c000823d002a00e400bcaa5054e28b200ac015002e006401cc00f04bd006640686490c8218f455286390e26006c3698a890d361a4c54983530e1e096400c8c0f0a7a07144a98c59132d005e00a8001001e2594492800b0e26251c4068989008a066c00b889300720b4411a814b10960c4a00bc035058e005a022c035109a05240a6817d0de6224c17e8630807324940078965001620344c48713053a071c4a3401982de05443ec8148802f0c0431840159256003c0c1819480030004477800111da0054000800f18ae237c00b88f1067e1c4c0734017801e23945e98aa514ca1a7c35982a706a623ec47f853d02de052c0a48235033630043874015800223b40078c5712022d044718443057622844738b4111c619245528a710da61acc0e2870d18b100064f78001002a00e44eb80f7001e053c62b80170c6a2a9431c85c90d261a7c550815702b605c4133826100321e844a989330972067c0ce4019801e1c4c11b40179742003c62b80f70236146c05d4001802a00e40078017008e00444b089dd0ad608e40008b3f0e1e2f14334898104b2277c05480db107d005e00b833f001e315c3248001154a1b7432e869f0d661b6c022836100321c4c49d8c0b12a501160e481d305da1c6c09580450d0a28d200cc95106fa290a00bc00f18ae006404d800f00222a94359819904b6005c364401989f20ae200bc00f00222a9435981990c921bb412d846308ce25d4522873516a6006200ac9ef046200e40078c57002e04a44eb800f08f600f45938481145e0e6c00a891300d624ea00ac2390f2e0ad400a8755129504a60078c57025227444b089dd0472315c23d856b13aa2e3411289808253003c094896508f6153c593848112d21c7c1cd85b314e21c8c4ae41298a9e1204517801984722a9459f8797056a19941538992802f003c62b8129154a1acc00c89d312c227744e88921128608e459d888d167e005c4c04019801e0064103871303a500664b3891312ca006449d42078a0e18e45508207001e053c11c8797056a005411185810d8611fc3df86010c1a103a00ac239178a18e455080010cd22a9405e83f708c602a405582a7021e042409282b7039600544dc42b792a623144a742238f22252c494846d15a62842103c93112a22864506808103960e8c0364129801e081c0948676840f315c4b089dd1242125c11c86b3167e088c4c04129801e315c55286b3101a0a9c17782b705d604a410342ef801e25aa175c00f18ae2a9435986490dda0adc18a8995040e264c4c683e515622cea15bc00f18ae2a943598133145e08e459d879704b20ad42d880d11126115415b4231846227ba112c9dd12c208e416f856b13aa088c359866d0dd602a41f280db15d9088e0998223044a1ed412c82b513be16c4068889308520ade19b80f2846308c44eb429588ce2cca118c00f18ae00e414a82310a360bac05dca33001e0aec05d8797056e29c2118caa504610bae51982bb168229c44508237038a0e7c4c74295801e315c552803904620a5415cca2d176e28ca15bc4f504721c7a14ac00f04b62a943598693052a08dc345819906a628c451984f7154a1a7c32487290576119c2098ac0852b2d04519423792aa24ec11b895084b7286450e8967046f0aec60b42318d661a7c251823107620fb41764231946e0d3c51d4207932e2654605895c809b0c540268998833328a4512834f12d100e64f780390332275c35d800f18ae192455286dd054e2de4406892f147e264c3d083611006285c5f38a34839f0e94236411b81ee046c49a892f05762d040e68b350b1a242c48d8b5f1265046e553811a8173180c2678108808f0024003890e8073066405c89ef001e315c4eb803908f6011a01cc00f008e073c515892b172e125c0d0869f16422a544a68039145a144c3c78422839f2824492896503420f2c59081cd128e153c5054047840e28ac023892a838f0ad44494047954a1a7c34980010cba192438086dd0da6178c2c381a108421fdc5908a9505720adc0e281c7101a2a4c387825904b6011c4c58c591291011e1c286a3008e0e742b08529039e0bc2103caa50d3e192436e800f141224944b28a030ac610841e582b5038a15645bc8a0e833327bc4eb800f18ae06560c58a328237046c51d8bd51481046e15d83ed14e2073451a40b993de046c4eb800f18ae06e430485070aea2a944068b79054e28c405c8195145902e605c8bd71325065627b8ad50c4612641f585210811046e495811b13ad006e00d879682530e1c4c9411b8a36001c2c3800f12d628cc08d84f48177) (q (ReplayFast.packedGroup 6 0xdc02e802b0f62005201bc0370056017400a814f015601e4495803b146a0e840f385b30ba628ec4c8846305b219945cc403b8c921b743ad83850f92290432c83730076145416c894f08c60da43328992815728ac015801500f224ac3ad83850c922a9436e86930d660dcc1a98463146214ac5194079801624aa01bc05d006e293c0078b2b00560054022857706862a94359869300f228d403fc3a109ca164a03cc04516fa0d4c51c40378056017400a892b00160e1432487c90dba1964351839b0156002c31e865f1446252c01b885903d6066c258807f00f102ae02e838500161f240158015145a01141a1800b0c921b7432c851116fa28c44a680370701017601589ee809b00ac00a404585de01343278045009a00ac007814f16aa21243f08c3104ae19cc179863f01121e8a022ca1300ba02d407d802b13ea003c022804d141a19dc0d78b47015609641328267046a265452186cb028d03ee0078045009a046c49b8a2502ae06bc07d41578c921b7451b83850eb619643e483b112a222b451e411b805627d207dc6ab015502d602e800f009a13cc12f802b01f608e405a40fb8c2e27c44f681af1162119c07d410f93d2083447740fb8fea27e205ac67701572dac0b780b480bb194c026c05d06ca013202ec9d700ba284a054ca6514de0d242fc815680bb0134015800f0cee225c14f81bf02de0aa412b82fd015202bc016894d0396055c3498647140e072c1d1876100da0e0c02e402d805a2c72054c8970056003c14f8c31029e1e8a026c02b002a27ba015c14f009a160c0cb86b900560b540d381af0b32064c5788149063e0a8c10581db03f900ae326802a80df0cf42b3854c8057275c0cb80a9031e01342838583001e04ac08c81c70236096407d87f908c600ac037810f053e00bc0b788570155043e037800f04be043a037c04d032e141c054818f0b0604ac08d87f908f20464191831f0a0a05c402681970152071c2c185050056141c0c7812b0236046419187f908c603ec18f8259001e053c0d1815d02de056434986eb001e06744b5402b809a065c054811904b2071c015815b031a0a7c017816f10ae0564349868f14f201ba0c6c02b0152056c0268197031e160c095811b029e071c28387f908c6003c0d18a2d054e29e40cc415b809a065c283818f0b0604ac08d87f908f20464191831f0a0a056c0b8c1bf005e04a457f83bd0aba13a40d2415b832e01342c185050056063c095811b01f6053c0e3800f034600640ad415d829222e4587415b94222814513898d15a61672055c1590d261bac0ce896f12ce25944b9826d12b902a6055819702e20a7c026811902ba00bc0ad8897048606fc007802b0816160c0a787a30ffa086410b8aef070602a442a86a50a06218c38181ff0c6a25343b7876d07521712054c04d0232096416b816f032e160c0078b0102b21a4c53c80a906e20dcc1cd8463021a22dc2e088830882218a037c69b144628445028a2700de06344a5419994462844416894a82e3275c055800f18ae043e026858302e102ae4eb8199032e0a7c0b78897046a06fc026800f029e1e8c2b3821704162bbc1c1815b0a0e0464017888704b2043c0ac86930cda29e40e485c5033e02ac4bb419f833e23ca0e4c37107362b442ab4199801e01340cb811904b2160c0e48c57033203ec43e814902de1fba0ccc04d032e066408c8259029e003c0d181e50ffa05240cd8c03129906662c184f70c4606640e4887d015a05241fc861883470b5c3668893006a068a0e4c23f0ffe08ba0e3c18f0d9a066408d41a784860afa0d1c6cd02321adc16b88c3047e0c84148419f8012259a0ccc2cd04f62bc20cbc04d0d7219da07dc2cd04f22bc2073c625106d026e1248bc90f3a15e40cb404d809a026c07d80e6832f16ac2cf861509ba31ba07dc2490af229a45ee818f029a06ac5a8833d01f60b2411685de81cf026c124804d0af229a40a780cf829a033c0a5409b809a026c073850b035e2f740c7814d0486129c08d8299059207a40c940e7813601340a7846a817b1384077409b809a039c04d804d17ba0b4c01d84011776067c27585cd032e0c94628884b0679026e02680e701362eec28b84010fca17340d38325067a314430584d28137026c0078c570392128c17683b1085a119c05e8198833f0b4c6148827101d039e43384eb01cd067659985d114190136326804c81f7137422c8615115101364eb8bb301f61a9402640fb942601340ad82ef033a03ea0ccc75b146d03ee0078045067e1c4c0418950809b056c0268a1305de03ec5174129805a02240f9818281f7281c1fb8199001228cc1fb82950e821b9c1d186d70cf60e0c33b894d16c623da026c15b009a003c501892712ce28641d9800b07ee2f4c50d8aa50a3e29bc120857f0832262c5cd8721122208ec1408a1702522522026c00f12d600ac007819d141a0114522893103ce1924233865101f603fc3ad8a3d0da61bb460d8951082e28840268a31122208ec1408129847e04a40d18c58833b003c1fb825f033303ec519418f847e212a0c1c13900e9056e0158a1e819f2d44158831081371a54015c00f0b0a1ecc095809b00560b4c01d8401104e2ef40c7833c8137161416b86c308fe1efc53d8851013500ae0158244813700d40ef402b8b0a04ac3d98011001e056c23e803d1782) (ReplayFast.packedGroup 6 0xc276834109d210dc25e810d0176131c03ac1c70eda1cf4030875e80b3022409f81a301b2069c22a80d08077000c01d808900b21d74016c87b00d600b40a6405980760224001804500b201d40e6813f035d01661a0833f0076011458c839b011213b44338001022a071402c807703460c6406c8425079a19e4332819b08c627043e889a680ef13b443381150169011604484ed10ce000c5408077008a0c940d7c12f00d500ee19f8341007607fc08a84ed10ce07e400081ae807700ec1a184ef00060d0427481d703c200dc43d806b03be053417e81db04c616d402d41e189de0cfc276834109d20a1c31685cf0aba15542638a7c83bf21ec41e806a83b7075c00181db10f601ac0a682fd0215076e143862d026a0caa0ebc03b022a13b443384ef000613a461c80bb00d60c9c19282870b9e10cc0e9810c83ab0a7c2b841d38686000c1a08483023e041201dc4ef09da074c31181d5017600ec30141d583a6188c19f84ed068213a4089874b0aba231456a83bd05f2131c542806a83a7000408a894109da219c19f834103fe07e40e3876d042a269a05dc4ed10ce045461c80ba839700040e0403b822a13b4433800100760704089c33f09da0d0427486230e96157425f83bc8077118c1a1811509da219c00084ef09d207140fc8c390c4601ac2fd803b050e173c20888370b4227140a6819b07d21b9c34d8189134d02f619180bd01b203a424440bd86520c8c068408786860454277833f000613a408980d90b9e25f407784bb017901ce1a1833f087a12ec39f8775040a021c18781d50ccd01c608b833f0682072c25f807101220af2038c33f0006015c03a846880b30cfc0018341064a01c403984cd07f601641de41cd867e0d040ff8089000601d426683bb09c20f3c3818a52808b04540018089150201dc19281f70cfa01120e5c003174d0726044833f00060d045408075099a0eec1e687b6838f071c4db83a51379071e1d383a3138507060fc833f068207fc0d7c941135618d41d4876c81570d0c19f80aa834f0d0c19f800300ee03642628436811f04540fc81a703ea0fec047820b186d069e1a184ef067e000c274831f0c5a0c9401d85cf021a114c464402d85fa00b20d1c003063e0c8403a411589d22d32070c29b022a038419682e6833f03b40bc82970fb62d343c5820905f613fc4bf8164833b2fcc13b886f067906660bc873b17e609f455e81c10465065e43587cb0829064e4058af91001063657285010a920f0426c881510d5061e0d7850b029e075a0c0c0790909056e0ad8c4482fb14040ab8839098a1364435417197e223620aec1770a0e227c43e89b482b712d418f81fb036e05220acc8410ffe0cf2050cadf10fa02840a4415787aa206a0a7c1771136051a04dc5770f3a0924466827f04ee026c21d89b2825309f43ce411b84d21a9a080cbf302f20a5c3ed8247015103ee003818a81f304bc10840c583a20e9c2f48b670fce1a74062822081e7052c0a681bd113d038e274887281af1dfc06980a11081034e374877f067a09cc27d877f113e05aa067c6fd0fc6113a055c40b015502f63ba875101821d8a055c43d12be12ec3c340a9961e223c05e849080cb2bcc03240a58ffe0a0c43e40a1913e21f4378409390fa1f6a042c1790d06038c141813f01a101a600087a480bb00044d7404d89de13a4199831f064a0c9c01d8077106e173c2ec8492808b0cec105855a8057101c170401787b61b1a00ac0f308c210a42e5400f97260c7445940018c9a003c4b58a13002e1a9400a802b002e02bc3d88000802b00543528016802b01740508009009a005c01580af008a003c0a78015010a01a45bc8a5880d300440048705014a1b7419f804500d21aec5bc8a5d12721a8c1d2809280d32de40348938814b2de452a40858ae6021405282590e1e08d406740a5867e15cc27e8803086a2df4042835b1066173c230863301ad028600b802b015e017400a88e1120a002c0508b79120d02860088903008a15cc042875b121101a62578a60809b013400b802b015e0174008806900122de440689a080d3241c47088e90712240a026c017005602bc02e80450ae60134042801100d200240228573010a004405080a5101a2672052c009101a247425789a2814320344cd406991c22414481890900161d6a01dc31f15ed005e00b8a12806f2e1443d8b4300d5005e5038017006e00ec5c489d6802f017401d8037008a005c0508069014a02a4516894d0f5e28aa054c5070c120a7c0df83910a6605f42b740a580d202ac5164069814a25342b6858b14620ad43c28068814b011405280a91456287c1f08a30815301140528b8501a60e6c1d680a9038a1ce43108bdb0ae1034e54080f903c207cc398833c8143017401d868b01a6028451640d386861a140808a30816b21ec5ed81f6802f017401b803b002e01140a780b511462de43898639008a28c44a6853d02de05243cd844f03e6188205ac50d0169005e4518016816b182444b829f037e14cc1268567030102ae1d081cd015302a434c86d5031219bc1b8403b806e00ec433807989da069201dc9d700ba00ec51982bb0b16253201dc9d7006e00ec345805d00f228ca052cb85112e094c094806a80f301040c582bb030e0714540839b143e034c0528740807701744eb88f70012065201bca071426)))) (q (q (ReplayFast.packedGroup 6 0x42c3138c4b07ae0cf409084e280e30d0c30d80b280d70cd428385370a66013440c86290bf9019e0dc8af5156601f2031c5750c12033c5c385fb0c522062030c045004e2bd428388970a6e213c307825680b313ec2f786290a8e1be202bcadf0de50156003884680a30cc41908bf0809f00d40f68182809b14dc29983d71055011636686b702320a8402e8af3008321f444f814880631384204402d90aa0562015c98513e627b44f5881f13f1009e08b802f008200ac0838139004e21ec125814518b9009e01586a9022e01040178107027200c4013802d026616dc16387b30fda1d34559804d067a092c298402b80820004018802d005611e426184bf137e04bc16d826b135d00ae02080270002045c02887ed0376011426e849905c21fac05b82ab010600ac43d8307135d011602887ed0082013c045804506ca1ecc24184e308b6092c379810310f50146020804f01160d9401387b3093617d4241812f109e0612027c04506ca045c017888700ae06fc60f40458082009c3d98117005e137c270808d00ae0dfc1e680b7008a101c62e8ac704b9011608b8887008200bc125887b027221a403d404180621ecc0168117005e0114020888700ae06ec108804f0936136c1c58482809f00bc08b804100ae00c40168045110e06ec108849b037e0d941ca404186ca0104022802d006203e424d83d9072a0a7c00f846e8083011401887b3005a1fb402081bb0422007c04b84df09b60d942414045803e045c0178045009e137427080f100a205042408395037e0a7c07e845c809f0114027805180a206d40c8405181ca092c62e404f8f66045c01780b702821264203825504ba31741578ad6808b1ecc08b802f09ae136423c8107026e133405b8b27080e1594096403180620d9408b81ad0a5a1fb4022801f072a013626e84a1016d00c6026804f0eca00c2027c04d003e0d943d98117005e0b8462e804f035206c40d9833d0542093c4bd86f515fa101a027cc5d05c2007c1b2845d0fda011425083950fa6142c1c681d9054225ea018c04d022e039402782c5067a06a43bd845d0e9a01e4018404f81ca013408b802f0c6218fc19e8b0906cd013616786888057010400f87b3022e00bc4df8631026a03c419e84df09c20394127802a808b11741ec87ec8083045c017805704261fb201dc1d1039d00de04f826908322c4c38780a30e21007e00f81a4805b00bc08b8247029631740a682af10f60b2c630822a804f29cc00fc041001a13a42768343022a0004433801f06660a4c0bf81450cae21345c2884b163e00940cd804f00a2102c4af82a1055a26a43ab876f0ee61d3c3be87670f1212541878203089a05cc07082e5013a18dc17186ef1349007e0008343022a0cfc276834109d2009c0168037087a12ec01d8941003e220c192804503fe13340354045867e13b41a084e90f0615740e3401f80020d0c08a803b12820cfc0138037097610f4016897d00061d8c022878300ce018c3b8873f01760c7c3ba80c10ea2007c0a4804f02090116013803b067e000c1a08b07008a0ef44428091079a2eac5294045867e0d0401d81ff0686009c01b843d022a000425d8763128200b419a897d000613b427484db097e132c08680bb062e1dc42aa877500c2030439f8751003e075201dc02d000600ec0f98325063201142cd833f004e0d0c08a8001006e12ec21e897d011200b40d1877500760c943b180c10ea207cc0228341077613841e687b701dd00ee044802d0346017c19f8027068604540008037097610f4020800d15021dc403985390392073201bc02d000600dc0448183006e022401680270006013201bc02709da219c01b80bb011d00de1a1802d00060d0401b862506520c74191828c806f045400084ed10ce070401b84ed067e0d04274855d0aaa0f441de882300e100de0008115128200b4013897d067e0d0401b803b00b218b40ff805480b3250419f84ed068213a402c81ff00d71fa41de4059867e13b41a084e90aba01560e3876c80770d0c19f800309b218bc077874500760154190875901861dc4464810c80ab0d0c277833f09d21324195403b86360c5c3ac80c10ed500de19f8343022a00042768867004e25044d2802d09de13a40e88037062e0c742e385cf08a610e426389b0806f04542768867005a00dc317813d000225044d281d1000613b4274810d097e15744d84037822a009c01b803b09da219c1a180030682047c08684830226072a01dc34309de0cfc27486e1099100de0168027068613bc19f800309d2318401d402d804e00041a1811509de0cfc00184e9006e21ec03581df005a053412882fd048602ac145803b89920412013c4ed10ce00041a181150006003405f803b004e00dc227887b00d6077c016814d05ba094461c82fd0bb6102c4af80550ede1ddc3b48789003e0c2c10080df0e9d009e09a803b06860cfc05e8075004e00041a1811500760164276886709de0cfc00184e900ee03644e38749029210dc027897880ef0cc427684e9162e15740e04075804e024401d8059066a000419f8341160e22241de8b2d097e132c04340278002045401d805912820cfc00184ed068213a401380d9063e0c8c18b807503fe15541e8859b077901d619f84ed068213a42ae8074804f00ec03b80e908a2009a03bc88900020d0c08a8941067e) (ReplayFast.packedGroup 6 0x1ac014834314e62532035c05d0052194c4c78025007e28c40358bbf046a05340cd89d70cee11942bb84f1145901ae02e82450052009401f8a31131e107c4468a12807f00a447b8009004e25aa014c21d00ba194c014807900fe00fc030803182f200c414b87db108a067c17d830d066a0f7c0bd403f8ca615dc37e8bed00d600fc62b406b8ca605e403d82970fb6211409d85af07fe01aa03fc07f00b901e602e807900ff13fc5a688f7019600a203cc07f00f224aa021c04318ad01e60148007131e017412288f7007b0a5c11a8079007a0d2a03fc05d0052194c22b817913be0ed40078a46805300a4329800f032a275a014caa50d3e24ac329802900fe021c4eb83ed08f628ca043c029142501fe50a865313b211ec0c58a3a805324ac4c782450c7a1b5c014807f0c2628b203fc63914de28d403f87990afa28e2014c0730ced00960bc873b068600140088b4d052e1f6c27f8049005200940a28bef178e02c41b1866107dd01f60ee81ed067901ee30d85810ca605e43ed8b8504ba02a45f78b0f18d61f7c09d821b095901e620f811a80ef0aec5248a4b0b7628c202bcb4d02f2139c02b40758efe033a039cbb30086017427d8b4d153a27bc038805d0c360652038c65313ad01be0088a0700fe28b2034c2770465000e03489af076e1bf45da81ab067a000c093406b8b4a16b4273804480d305242a9812680c714040088062800713b4001830703c5019e13b816080c70634270819680c30bdc17640598332040200ac01501d50146199805080af00441ee405382f21f02027c01113f501160a1816b02c605a201ec35d01b61f7a018c33b066e070c427401d980e0072016c0430ced006600089ba801f00044d7800f0c0a0062007c06100320a94033800f036e015c0184019808a141c00089af00c627bc029802d0032309457d8079068205dc0de860f058e016200cc001135e00b402289ef00a6018c5c089d70a0e013c034894d00322b7c05080d70c9a0a0c09a8a2d142603640e883a1082217743a1834d0abe0e0c36785350d36066c3974019800201144f78053135e00b4031804f00d22534518806100e201ac01e84630902284c1d185d306d6006201ec001135e011403189ef00a600b40278507021600f40378337037a183c02cc0590a6d01be084813501a6227c39d80b880d700044d7804500c600b402780610a0e0c14037860109ce01ac03d80f501e620c4160406b8bfa141c3008061021a133c0698337037a17bc0358545164d01be1828507090201bc091406980c2141c332803502661204318806911860c14037c1bd009901a605080e30105013e5c086f305a20b1c139817701a60594037816a805b01cc02289ef0002014c4d7806300c22e044eb850700d2096403a804f005a0ad444a8229044e0a8c0a386af0336112a027c98f1462107c00089af08c612045098a7714ea28b44a684fb0f161b140f886f915c20264027402d931e000402289ef00a626bc031807300d201d4518841f04b201845c089d7005a139c5a68077024a0c84066828f0df219c40a781c50d361f6203bc11113922534509842f111900b603a85070c061804191860f005901d60308507184a0a1413a86110af60d0443e86f300e901ce000804513de014c1a289af00c60184283807700fa15ec03c81bd0c1e0b1c039407d8a0e10f42c0847f00e21b0c56f80a107fa1bcc21f862b0c0501de1a0847b10ea10f2034c06914260d045938379157101a60008053131e26bc030806901b60acc03b8a3109fe305203bc001135e107c134811b0e22235c11a8591052e01f2034c98f000226bc031806900ed018e0db806280ef000402989af00c2141c04380ad09fe01dc03c816b02ba21f430785e0810f00044d78a310bb6107c13488d70eea021c0418447085d021e20f8bbf111a164c2c883a112b101a600089af17020ccc19d817702ca05ac034806f919607ea031c175029101663ed8061070601644a6842f0c7a1b5c48c8a1280b31f6c030885f008a141c027833d0c1e013429986010bfa199440c857b00b101860228027005e06fc14f88970fb6018442781750de6018c12b8331023a2ba40ae86311032210c147857b0611018e14f8175037e141c0314053940e26bc037833f034a2f642838157079a014c19c81bd0c1e0b1c29988190a8a03dc41585fc80a70d8419f81a5010e2f640ab8501030e214c044803d0902014c07b83b9075e042c0ad8141084e05d4379408982ae0f34280833f18960db420a886b01a6020c321408797b2055c1e68501067e0014050803d006a0cc4625817d06da034c20a406f867e0044280886317b22e540378027000a028401a873b129a05bc04381430e56036c21788f712560204602408797b22bbc0a6820f046a07bc4178259085e1c3a03ec40d126101be19f850110c62e54022850702a601f40a7853715de183c18285f30be20424107805100dd01f603e801106c22f64518896b11ee287c292898e80fb06f45ec8501014a31140bb817080f70b442fe8323064e05b2018cadf0142141c2ba81b90c12095420285a70caa17ea007c5070aea18240dc82a5036e06fc03e83470dfa21f4379800f0bf611c431286290062122a03cc4ff0c2205ac0bb889f00ef15ec27f828501cd01d63078073809a1802035c507009a17f429b853300d6)) (q (ReplayFast.packedGroup 6 0x125c3e3892b00ea28b2001c011143e25ac02e80070732004c001800d0012002c5038677003628c427f8afb051215cc0bb801501a203540998411111a253200dc057002219243768a2b082e055441d8a328017000c00d8399007e005c00580570036000c1cc803f002e0cfc00481a5125a1b6c4a68aa5006600ec3598259146a2cec35d8a368017004402b8023067e0e640aa81a5001624ca00bc057067e0e6451d81a5126a002e0d083850d7e1b6c4a640038036000c1cc800b140e083401f80230049002e00d800b0e662bea005c0570732002c4a6804f11f200a447f8901082e119c15d80171075002e1cc800b005223fc543890080170e641d1800b147210ac00f893280170e8c20b85930016007c495401380ba001c009801b800627ba009c02100ba001c00d8013131d006e02b84ff0012263c06e874700362aac15a802b02d605bc00e835d005e03fc5b680c908c6087c09280a7021100be208841906b2281a015c399001218e4550865b01ba19dc27f8259050a1c4406380cf08221064092892b140e012c531894d08c60442010c05d004213fc29f402180ba001c001839900423074503810f041a00fc012c0291201008602e800700060e6401080250053302402b4025800204540d2803080430174003800307320dbc01089f91202291c4cc80af006e281a010c05d000e0e64363883b0dce00840d2811511ed008602b839908ce000c01082bb0a4e28aa010c6ff13e1000e02b839917460094014800f004223e447f88e707c2106c48086c7070a000c46f402180ae003c5d18399004225b44b983e112ea12bc00189128043003c012802917460e64004802b0042281c60e85930c820e8454b8735145e2e8c21d86c514590086000839906de140401080510a3219ac33b402b80122e8c1cc894d0056281c1af8151002214045d18bf307320dbc0c9819700c62204032890d148900ae60e888c80532fcc0bc8115007201240024025825219da009c5251461001e0038398801f004450f400780ba004c0038bf300a6090c0208025048e003a012c02f0105003e003894d002600e462b800f17462fcc1b78243008209dc01284e7096600a4503882f03de018a014c011111a00a460e8a28805300443288a1e800f004c007836f006a253400380a101e608d401480ed012500a602b801118ae00ac5038a330ca200a2015cc57005627e448089350e1e0964019402b80ae00441af802995b627b2003c36f002600d400783330056001c02b81790fb602a40358029008d00ae00880570026003c1b78007169a015414b87db0f16021427f8a07046a066c0158a1f0b86316c01e8a46800f0044009800f000e28cc02189ed05860d7a021c01100ae00fc47a80fb125100fe04a8056800f0dbc0098035129a003c51989ef0662015c0088a07031600fc47a8007125100fe1d18467155a0efc1e283ab08ae104425440358002003c01a808309d213b4138802f014203cc567803f1136011412b82fd05fe0134085403f8dfa1872017c11509d200d41988139060e010c4614013801e0dbc001803f019e004c4a68083027209ac1838111097e074a009c02f10ae000c013829f02ea225c11a81bf0fb6003c02f801307060162009c057140e0e8c48c87090db227bc22f8a89002501660c0815e807f00440df884f0fb6009c0178897001e00fc12b808305e60bf4085805b02620fcc1c94003805e000c00240578002275a02ac039015d014e03380f280a31b341388bf315e60cf201cc03900b1012658780490fb5000e27484ef000609dc46d403f853e225c0bb8b6880072fcc5bf8243007d00060008002809f04540414039831e05e401c8199108a2c3c03e819d02c9012e040880115060d741cd80550d7a01b2021c271006a2b7c19e807d00a2123a01cc247052d00ce622816f105e07142368b03065d00b637d8ad6802301741a181a5005a1e2c1a181a50066010c0088060806700e40218033005a186c02180110ca60ec40c588d0808701cc0164039805a13ec2c2847318e209bc016858517721cb411f802509f6227c0b3833c805b09140168577007100b6516868b005a2534038805d0072013c02181790fb6066c2ff8b250bcd010e1a180050086012c54e404f8a3a11ec509402d802200b401c868b00ba026c5168071068627bc4a6804f11ee1f6c002805303360aec232802f14b5013e516868b129a01c41a186c103a2192a01cc0110ced00ce008866280332ecc33b4011800226bc0088585003200961658068803300442c2812b17e60102008c0250066004400c40258ca6004401989e3004a00cc02740258022003c019802502f2015c3e0402586860694041894d00de00440078033004a0ba432687c102ee006c01c84d501ae01da037c0330022003c02bc2bb149900ce3dc89ef00ba01c40078343032a069401282e90066003c62b8adf01ae01bc5164033804a003c0bc8057006601aa037c1d1074e23dc2368935167224ca035c1790fb6066c0528165154a1c5a019c29f00530ed452d402580ba00a40198027004a2a7201fc89f089d00ce0388029007e00cc0ca403f80d628ac01f857d142601bc03986f680d701741228029112e08d401f8387068615f427f886314e625344c786531466275c51682bb018900fe02e8029131e009401f8a3100d6225c11a8bbe80d7) (q (ReplayFast.packedGroup 2 0x27ba000c001000a002456f867704aa009c016400982f2097433b4005801205e408a8005009e26b2004c0570012003c1cc88f7145628c41f08a330016119c29d80271255002e02b82bb0012003c1cc8a47002e009c50384d50035002633b8057122a07140118a0715f605e41cc8ab30336062434f88f71456) (ReplayFast.packedGroup 0 0xba001c00180010032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20540 : (runProg 6 (evenMask 217) (s20540,get4 s20540 0) p20540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h52 h66 h67 h73 h77 h82 h98 h116
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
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
  have u16 := (R (R (R (R Z6545 u34 34) u52 52) u98 98) u116 116)
  have u80 := (R (R (R (R Z6546 u34 34) u52 52) u98 98) u116 116)
  have u64 := (R (R (R (R Z6547 u34 34) u52 52) u98 98) u116 116)
  have u128 := (R (R (R (R Z6548 u34 34) u52 52) u98 98) u116 116)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s20540 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4993,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1203 32),(R (R Z7720 u52 52) u116 116),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2169,Z3156⟩,⟨⟨Z354,Z5342,Z354,Z354⟩,Z1402,(R u77 Z2341 77),Z3454⟩,⟨⟨(R u77 Z658 77),(R (R Z6847 u34 34) u98 98),(R u77 Z658 77),(R u77 Z658 77)⟩,(R u96 Z1559 96),(R u113 Z2617 113),Z3817⟩,⟨⟨(R Z1040 u116 116),(R (R Z7333 u34 34) u98 98),(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1923,(R u113 Z2936 113),Z4620⟩⟩,⟨⟨⟨Z186,Z5017,Z186,Z186⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R Z7749 u34 34) u98 98),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,Z2217,(R Z3236 u64 64)⟩,⟨⟨Z474,Z5375,Z474,Z474⟩,(R u96 Z1440 96),(R u112 Z2385 112),Z3525⟩,⟨⟨(R u77 Z707 77),(R (R Z6972 u34 34) u98 98),(R u77 Z707 77),(R u77 Z707 77)⟩,(R u96 Z1604 96),Z2750,Z3866⟩,⟨⟨Z1105,(R (R Z7386 u52 52) u116 116),Z1105,Z1105⟩,Z1989,Z2985,Z4925⟩⟩,⟨⟨⟨Z247,Z5074,Z247,Z247⟩,⟨Z1336,(R (R Z7765 u34 34) u98 98),Z1336,Z1336⟩,Z2241,Z3323⟩,⟨⟨Z518,Z5564,Z518,Z518⟩,(R u77 Z1498 77),(R u112 Z2430 112),Z3615⟩,⟨⟨(R Z775 u80 80),(R (R Z7101 u52 52) u116 116),(R Z775 u80 80),(R Z775 u80 80)⟩,(R u113 (R u65 Z1704 65) 113),(R (R Z2810 u51 51) u53 53),Z4056⟩,⟨⟨Z1141,(R (R Z7606 u52 52) u116 116),Z1141,Z1141⟩,Z2027,Z3043,Z4941⟩⟩,⟨⟨⟨Z308,Z5196,Z308,Z308⟩,⟨Z1371,(R (R Z7842 u52 52) u116 116),Z1371,Z1371⟩,(R u112 Z2287 112),Z3384⟩,⟨⟨(R Z591 u16 16),(R (R Z6725 u52 52) u116 116),(R Z591 u16 16),(R Z591 u16 16)⟩,(R u32 Z1521 32),(R u112 Z2481 112),Z3675⟩,⟨⟨Z971,(R (R Z7228 u34 34) u98 98),Z971,Z971⟩,Z1853,(R (R Z2865 u52 52) u64 64),Z4228⟩,⟨⟨Z1184,(R (R Z7651 u34 34) u98 98),Z1184,Z1184⟩,Z2083,(R (R Z3104 u116 116) u128 128),Z4967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4997,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1229 96),(R (R Z7736 u34 34) u98 98),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R Z2184 u98 98),Z3189⟩,⟨⟨Z380,Z5347,Z380,Z380⟩,Z1406,(R u48 Z2350 48),Z3465⟩,⟨⟨(R u77 (R Z667 u73 73) 77),(R (R Z6873 u52 52) u116 116),(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,(R u32 Z1573 32),(R u113 Z2713 113),Z3823⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R Z7353 u34 34) u98 98),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,Z1953,(R u50 Z2957 50),Z4664⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5021,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1281,(R (R Z7753 u34 34) u98 98),Z1281,Z1281⟩,Z2225,Z3252⟩,⟨⟨(R Z483 u9 9),Z5454,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u96 Z1450 96),(R u112 Z2389 112),Z3533⟩,⟨⟨Z742,(R (R Z6994 u34 34) u98 98),Z742,Z742⟩,(R u96 Z1608 96),(R Z2758 u53 53),Z3872⟩,⟨⟨Z1124,(R (R Z7578 u34 34) u98 98),Z1124,Z1124⟩,Z2004,(R Z2996 u114 114),Z4929⟩⟩,⟨⟨⟨Z276,Z5080,Z276,Z276⟩,⟨(R u82 Z1342 82),(R (R Z7770 u52 52) u116 116),(R u82 Z1342 82),(R u82 Z1342 82)⟩,(R u48 Z2254 48),Z3327⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5612,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,Z1503,(R u112 Z2434 112),Z3619⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R Z7129 u34 34) u98 98),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z2823,Z4084⟩,⟨⟨Z1159,(R (R Z7619 u52 52) u116 116),Z1159,Z1159⟩,(R u48 Z2041 48),Z3048,Z4945⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5225,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,Z1376,(R Z2318 u13 13),Z3412⟩,⟨⟨Z600,(R (R Z6773 u52 52) u116 116),Z600,Z600⟩,(R u32 Z1531 32),(R u113 Z2513 113),Z3703⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z7250 u34 34) u98 98),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,(R (R Z1868 u98 98) u116 116),Z2876,Z4344⟩,⟨⟨Z1189,(R (R Z7688 u34 34) u98 98),Z1189,Z1189⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3121,Z4971⟩⟩⟩,⟨⟨⟨⟨Z153,Z5002,Z153,Z153⟩,⟨(R u96 Z1238 96),(R (R Z7741 u34 34) u98 98),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2189,(R Z3206 u128 128)⟩,⟨⟨Z392,Z5356,Z392,Z392⟩,Z1411,(R u48 Z2361 48),Z3503⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z6906,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,(R u32 Z1579 32),(R u113 Z2720 113),Z3830⟩,⟨⟨(R Z1089 u81 81),(R (R Z7357 u34 34) u98 98),(R Z1089 u81 81),(R Z1089 u81 81)⟩,Z1966,(R u50 Z2961 50),Z4904⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5033,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1305 u73 73) u81 81),(R (R (R (R Z7757 u34 34) u52 52) u98 98) u116 116),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,Z2231,(R Z3260 u128 128)⟩,⟨⟨Z501,Z5542,Z501,Z501⟩,(R u96 Z1457 96),(R u48 Z2404 48),Z3559⟩,⟨⟨(R Z749 u16 16),(R (R Z6998 u34 34) u98 98),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u96 Z1643 96),(R Z2781 u114 114),Z3876⟩,⟨⟨Z1129,(R (R Z7593 u34 34) u98 98),Z1129,Z1129⟩,Z2015,Z3005,Z4933⟩⟩,⟨⟨⟨Z289,Z5087,Z289,Z289⟩,⟨(R u82 Z1350 82),(R (R Z7819 u52 52) u116 116),(R u82 Z1350 82),(R u82 Z1350 82)⟩,(R u112 Z2273 112),Z3335⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5667,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R u77 Z1508 77),(R u48 Z2456 48),Z3649⟩,⟨⟨Z941,(R (R Z7134 u34 34) u98 98),Z941,Z941⟩,Z1797,Z2833,Z4100⟩,⟨⟨Z1164,(R (R Z7643 u34 34) u98 98),Z1164,Z1164⟩,(R u112 Z2064 112),Z3052,Z4949⟩⟩,⟨⟨⟨Z335,Z5270,Z335,Z335⟩,Z1390,(R u77 Z2331 77),Z3425⟩,⟨⟨(R Z616 u80 80),(R (R Z6839 u34 34) u98 98),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u32 Z1535 32),(R (R u113 (R Z2521 u81 81) 113) u114 114),Z3710⟩,⟨⟨Z997,(R (R Z7254 u34 34) u98 98),Z997,Z997⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z2892 u116 116) u128 128),Z4400⟩,⟨⟨Z1193,(R (R Z7692 u34 34) u98 98),Z1193,Z1193⟩,(R Z2134 u73 73),Z3137,Z4976⟩⟩⟩,⟨⟨⟨⟨(R Z163 u3 3),Z5013,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u96 Z1245 96),(R (R Z7745 u34 34) u98 98),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2204,Z3211⟩,⟨⟨(R Z405 u80 80),Z5363,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u32 Z1426 32),(R u112 Z2375 112),Z3519⟩,⟨⟨(R u77 Z703 77),Z6915,(R u77 Z703 77),(R u77 Z703 77)⟩,(R u96 Z1600 96),Z2731,Z3857⟩,⟨⟨(R Z1094 u81 81),(R (R Z7361 u34 34) u98 98),(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R Z1976 u98 98),(R u50 Z2966 50),Z4913⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5042,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1317,(R (R Z7761 u34 34) u98 98),Z1317,Z1317⟩,Z2237,Z3319⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5546,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1477,(R u48 Z2410 48),Z3566⟩,⟨⟨(R u77 Z764 77),(R (R Z7025 u52 52) u116 116),(R u77 Z764 77),(R u77 Z764 77)⟩,(R u96 Z1649 96),Z2787,Z3885⟩,⟨⟨Z1137,Z7598,Z1137,Z1137⟩,Z2022,(R (R Z3023 u51 51) u57 57),Z4937⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5138,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1360,(R (R Z7835 u52 52) u116 116),Z1360,Z1360⟩,(R u112 Z2280 112),Z3351⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5710,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R u77 Z1512 77),(R u112 Z2473 112),Z3666⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z7160 u52 52) u116 116),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R Z1815 u67 67),Z2837,Z4200⟩,⟨⟨Z1177,(R (R Z7647 u34 34) u98 98),Z1177,Z1177⟩,(R u112 Z2071 112),Z3081,Z4956⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5327,(R Z349 u67 67),(R Z349 u67 67)⟩,Z1398,(R u77 Z2337 77),Z3434⟩,⟨⟨(R u77 Z648 77),(R (R Z6843 u34 34) u98 98),(R u77 Z648 77),(R u77 Z648 77)⟩,(R u96 Z1549 96),(R u113 Z2613 113),Z3759⟩,⟨⟨(R u82 Z1018 82),Z7323,(R u82 Z1018 82),(R u82 Z1018 82)⟩,Z1901,(R u113 Z2928 113),Z4568⟩,⟨⟨Z1197,(R (R Z7696 u34 34) u98 98),Z1197,Z1197⟩,(R Z2158 u34 34),Z3152,Z4983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4994,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1206 32),(R (R Z7733 u34 34) u98 98),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2172,Z3157⟩,⟨⟨Z359,Z5344,Z359,Z359⟩,Z1403,Z2342,Z3455⟩,⟨⟨(R u77 Z659 77),(R (R Z6863 u52 52) u116 116),(R u77 Z659 77),(R u77 Z659 77)⟩,(R u96 Z1560 96),(R Z2626 u116 116),Z3820⟩,⟨⟨Z1042,(R (R Z7337 u52 52) u116 116),Z1042,Z1042⟩,Z1924,(R u113 Z2937 113),Z4628⟩⟩,⟨⟨⟨Z187,Z5018,Z187,Z187⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7750 u34 34) u98 98),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2219,Z3248⟩,⟨⟨Z475,Z5376,Z475,Z475⟩,(R u96 Z1444 96),(R u112 Z2386 112),Z3528⟩,⟨⟨(R Z723 u80 80),(R (R Z6982 u34 34) u98 98),(R Z723 u80 80),(R Z723 u80 80)⟩,(R u96 Z1605 96),(R u50 Z2751 50),Z3868⟩,⟨⟨(R Z1116 u18 18),(R (R Z7387 u52 52) u116 116),(R Z1116 u18 18),(R Z1116 u18 18)⟩,Z1990,Z2988,Z4926⟩⟩,⟨⟨⟨Z266,Z5075,Z266,Z266⟩,⟨(R u82 Z1338 82),(R (R Z7766 u34 34) u98 98),(R u82 Z1338 82),(R u82 Z1338 82)⟩,Z2242,Z3324⟩,⟨⟨Z519,Z5588,Z519,Z519⟩,Z1499,(R u112 Z2431 112),Z3616⟩,⟨⟨(R u82 Z920 82),(R (R Z7108 u34 34) u98 98),(R u82 Z920 82),(R u82 Z920 82)⟩,(R u113 (R u65 Z1705 65) 113),(R (R Z2813 u51 51) u53 53),Z4060⟩,⟨⟨Z1145,Z7608,Z1145,Z1145⟩,Z2028,Z3044,Z4942⟩⟩,⟨⟨⟨Z309,Z5197,Z309,Z309⟩,Z1372,Z2295,Z3385⟩,⟨⟨Z593,(R (R Z6738 u34 34) u98 98),Z593,Z593⟩,(R u32 Z1522 32),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3677⟩,⟨⟨Z980,(R (R Z7238 u34 34) u98 98),Z980,Z980⟩,(R (R Z1865 u98 98) u116 116),(R (R Z2866 u52 52) u64 64),Z4232⟩,⟨⟨Z1185,(R (R Z7654 u52 52) u116 116),Z1185,Z1185⟩,Z2084,Z3105,Z4968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4999,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1232 96),(R (R Z7737 u34 34) u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R Z2186 u98 98),Z3191⟩,⟨⟨Z382,Z5349,Z382,Z382⟩,Z1407,(R u48 Z2352 48),Z3467⟩,⟨⟨(R u77 (R Z669 u73 73) 77),(R (R Z6891 u34 34) u98 98),(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,(R u32 Z1574 32),(R u113 Z2714 113),Z3824⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R Z7354 u34 34) u98 98),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z1954,Z2958,Z4672⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5029,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1301 u73 73) u81 81),(R (R (R (R Z7754 u34 34) u52 52) u98 98) u116 116),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,Z2226,Z3253⟩,⟨⟨(R Z484 u9 9),Z5466,(R Z484 u9 9),(R Z484 u9 9)⟩,(R u96 Z1451 96),(R u112 Z2390 112),Z3536⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R (R (R Z6995 u34 34) u52 52) u98 98) u116 116),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,Z1624,Z2762,Z3873⟩,⟨⟨(R u82 Z1126 82),(R (R Z7589 u34 34) u98 98),(R u82 Z1126 82),(R u82 Z1126 82)⟩,Z2009,(R Z2997 u114 114),Z4930⟩⟩,⟨⟨⟨Z281,Z5082,Z281,Z281⟩,⟨(R u82 Z1347 82),(R (R Z7783 u52 52) u116 116),(R u82 Z1347 82),(R u82 Z1347 82)⟩,(R u48 Z2259 48),Z3328⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5653,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R u77 Z1504 77),(R u112 Z2435 112),Z3620⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R Z7130 u34 34) u98 98),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z2827,Z4088⟩,⟨⟨Z1160,(R (R Z7620 u52 52) u116 116),Z1160,Z1160⟩,(R u48 Z2050 48),Z3049,Z4946⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5237,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,Z1379,Z2327,Z3417⟩,⟨⟨(R Z612 u80 80),(R (R Z6808 u34 34) u98 98),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u32 Z1532 32),(R u113 Z2515 113),Z3704⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R (R (R (R Z7251 u34 34) u52 52) u98 98) u116 116),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,(R Z1869 u116 116),(R (R Z2887 u116 116) u128 128),Z4376⟩,⟨⟨Z1190,(R (R Z7689 u34 34) u98 98),Z1190,Z1190⟩,Z2110,(R (R Z3130 u53 53) u57 57),Z4972⟩⟩⟩,⟨⟨⟨⟨Z154,Z5004,Z154,Z154⟩,⟨(R u96 Z1241 96),(R (R (R (R Z7742 u34 34) u52 52) u98 98) u116 116),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2193,(R Z3207 u128 128)⟩,⟨⟨(R Z401 u80 80),Z5357,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1413,(R u48 Z2362 48),Z3505⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z6907 u34 34) u98 98),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,(R u32 Z1581 32),(R u113 Z2724 113),Z3852⟩,⟨⟨(R Z1090 u81 81),(R (R Z7358 u34 34) u98 98),(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1970,Z2962,Z4905⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5034,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1306 u73 73) u81 81),(R (R (R (R Z7758 u34 34) u52 52) u98 98) u116 116),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,Z2234,(R Z3261 u128 128)⟩,⟨⟨Z504,Z5543,Z504,Z504⟩,(R u96 Z1458 96),(R u48 Z2407 48),Z3560⟩,⟨⟨(R u77 Z761 77),(R (R Z6999 u34 34) u98 98),(R u77 Z761 77),(R u77 Z761 77)⟩,(R u96 Z1644 96),(R Z2782 u114 114),Z3880⟩,⟨⟨Z1131,(R (R Z7594 u34 34) u98 98),Z1131,Z1131⟩,Z2016,Z3006,Z4934⟩⟩,⟨⟨⟨Z293,Z5092,Z293,Z293⟩,⟨(R u82 Z1351 82),(R (R Z7820 u52 52) u116 116),(R u82 Z1351 82),(R u82 Z1351 82)⟩,(R u112 Z2274 112),Z3337⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5669,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R u77 Z1509 77),(R u48 Z2458 48),Z3651⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R Z7135 u34 34) u98 98),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,Z1812,Z2834,Z4120⟩,⟨⟨Z1167,(R (R Z7644 u34 34) u98 98),Z1167,Z1167⟩,(R u112 Z2065 112),(R Z3075 u64 64),Z4950⟩⟩,⟨⟨⟨Z346,Z5271,Z346,Z346⟩,Z1394,Z2332,Z3427⟩,⟨⟨(R Z617 u80 80),(R (R Z6840 u34 34) u98 98),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u96 Z1546 96),(R u50 (R u49 Z2527 49) 50),Z3733⟩,⟨⟨(R Z1010 u18 18),(R (R Z7255 u34 34) u98 98),(R Z1010 u18 18),(R Z1010 u18 18)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),(R u113 Z2921 113),Z4488⟩,⟨⟨Z1194,(R (R Z7693 u34 34) u98 98),Z1194,Z1194⟩,(R Z2135 u73 73),Z3138,Z4978⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z5014,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1247 96),(R (R Z7746 u34 34) u98 98),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2205,Z3222⟩,⟨⟨Z459,Z5366,Z459,Z459⟩,(R u32 Z1430 32),(R u112 Z2376 112),Z3521⟩,⟨⟨(R u77 Z704 77),(R (R Z6922 u34 34) u98 98),(R u77 Z704 77),(R u77 Z704 77)⟩,(R u96 Z1601 96),Z2734,Z3859⟩,⟨⟨Z1095,(R (R Z7377 u52 52) u116 116),Z1095,Z1095⟩,Z1977,Z2973,Z4921⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z5044,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨(R Z1328 u18 18),(R (R Z7762 u34 34) u98 98),(R Z1328 u18 18),(R Z1328 u18 18)⟩,Z2238,Z3320⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5548,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1484,(R u48 Z2411 48),Z3589⟩,⟨⟨(R u77 Z765 77),(R (R Z7043 u34 34) u98 98),(R u77 Z765 77),(R u77 Z765 77)⟩,(R u96 Z1652 96),Z2795,Z3886⟩,⟨⟨(R u82 Z1138 82),(R (R Z7599 u52 52) u116 116),(R u82 Z1138 82),(R u82 Z1138 82)⟩,Z2024,(R (R Z3025 u51 51) u57 57),Z4938⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5154,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1362,(R (R Z7837 u52 52) u116 116),Z1362,Z1362⟩,(R u112 Z2281 112),Z3352⟩,⟨⟨Z565,Z5711,Z565,Z565⟩,Z1514,(R u112 Z2474 112),Z3668⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7161 u52 52) u116 116),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R Z1817 u67 67),Z2838,Z4216⟩,⟨⟨Z1178,(R (R Z7648 u34 34) u98 98),Z1178,Z1178⟩,(R u112 Z2073 112),(R (R Z3100 u116 116) u128 128),Z4958⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5328,(R Z351 u67 67),(R Z351 u67 67)⟩,Z1399,Z2338,Z3436⟩,⟨⟨(R u77 Z652 77),(R (R Z6844 u34 34) u98 98),(R u77 Z652 77),(R u77 Z652 77)⟩,(R u96 Z1556 96),(R u113 Z2614 113),Z3760⟩,⟨⟨Z1021,Z7325,Z1021,Z1021⟩,Z1919,(R u113 Z2930 113),Z4588⟩,⟨⟨Z1198,(R (R Z7699 u52 52) u116 116),Z1198,Z1198⟩,(R Z2162 u34 34),Z3153,Z4985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z4995,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u32 Z1209 32),(R (R Z7734 u34 34) u98 98),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2178,(R Z3181 u64 64)⟩,⟨⟨Z360,Z5345,Z360,Z360⟩,Z1404,Z2348,Z3456⟩,⟨⟨(R u77 (R Z665 u73 73) 77),(R (R Z6869 u52 52) u116 116),(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,(R u96 Z1561 96),(R u113 Z2708 113),Z3821⟩,⟨⟨Z1044,(R (R Z7343 u34 34) u98 98),Z1044,Z1044⟩,Z1934,(R u113 Z2939 113),Z4636⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5019,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7751 u34 34) u98 98),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,Z2223,Z3250⟩,⟨⟨Z479,Z5379,Z479,Z479⟩,(R u96 Z1445 96),(R u112 Z2387 112),Z3530⟩,⟨⟨Z724,(R (R Z6992 u34 34) u98 98),Z724,Z724⟩,(R u96 Z1606 96),(R u50 Z2753 50),Z3869⟩,⟨⟨(R Z1121 u18 18),(R (R Z7568 u34 34) u98 98),(R Z1121 u18 18),(R Z1121 u18 18)⟩,Z1993,(R Z2993 u114 114),Z4927⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5076,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1339,(R (R Z7767 u34 34) u98 98),Z1339,Z1339⟩,(R u48 Z2243 48),Z3325⟩,⟨⟨Z531,Z5610,Z531,Z531⟩,(R u77 Z1500 77),(R u112 Z2432 112),Z3617⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R (R Z7118 u34 34) u98 98),(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,Z1765,Z2821,Z4068⟩,⟨⟨Z1148,(R (R Z7612 u52 52) u116 116),Z1148,Z1148⟩,Z2029,Z3046,Z4943⟩⟩,⟨⟨⟨Z310,Z5198,Z310,Z310⟩,Z1374,Z2306,Z3388⟩,⟨⟨Z594,(R (R Z6754 u34 34) u98 98),Z594,Z594⟩,(R u32 Z1523 32),(R u113 Z2511 113),Z3699⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R (R Z7248 u34 34) u98 98),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,(R Z1866 u98 98),Z2869,Z4252⟩,⟨⟨Z1187,(R (R Z7673 u52 52) u116 116),Z1187,Z1187⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3108,Z4969⟩⟩⟩,⟨⟨⟨⟨Z141,Z5000,Z141,Z141⟩,⟨(R u96 Z1235 96),(R (R Z7738 u34 34) u98 98),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R Z2187 u98 98),Z3192⟩,⟨⟨Z383,Z5351,Z383,Z383⟩,Z1408,(R u48 Z2359 48),Z3500⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z6904,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,(R u32 Z1576 32),(R u113 Z2718 113),Z3825⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R Z7355 u34 34) u98 98),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,Z1958,Z2959,Z4680⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5030,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1302 u81 81),(R (R (R (R Z7755 u34 34) u52 52) u98 98) u116 116),(R Z1302 u81 81),(R Z1302 u81 81)⟩,Z2229,Z3255⟩,⟨⟨Z497,Z5467,Z497,Z497⟩,(R u96 Z1452 96),Z2401,Z3555⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z6996 u34 34) u98 98),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R u32 Z1633 32),Z2774,Z3874⟩,⟨⟨(R u82 Z1127 82),(R (R Z7590 u34 34) u98 98),(R u82 Z1127 82),(R u82 Z1127 82)⟩,Z2013,(R Z2998 u114 114),Z4931⟩⟩,⟨⟨⟨Z282,Z5085,Z282,Z282⟩,⟨(R u82 Z1348 82),(R (R Z7786 u52 52) u116 116),(R u82 Z1348 82),(R u82 Z1348 82)⟩,(R u48 Z2261 48),Z3331⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5665,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z1505,(R u112 Z2436 112),Z3644⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R (R (R Z7131 u34 34) u52 52) u98 98) u116 116),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z2829,Z4092⟩,⟨⟨Z1161,(R (R Z7633 u34 34) u98 98),Z1161,Z1161⟩,(R u112 Z2058 112),Z3050,Z4947⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5258,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,Z1380,(R u77 Z2328 77),Z3418⟩,⟨⟨(R Z613 u80 80),(R (R Z6819 u34 34) u98 98),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u32 Z1533 32),(R u113 Z2516 113),Z3706⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R Z7252 u34 34) u98 98),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,(R (R Z1870 u98 98) u116 116),(R (R Z2888 u116 116) u128 128),Z4392⟩,⟨⟨Z1191,(R (R Z7690 u34 34) u98 98),Z1191,Z1191⟩,(R Z2131 u73 73),(R (R Z3131 u53 53) u57 57),Z4973⟩⟩⟩,⟨⟨⟨⟨Z158,Z5006,Z158,Z158⟩,⟨(R u96 Z1242 96),(R (R Z7743 u34 34) u98 98),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2202,(R Z3208 u128 128)⟩,⟨⟨(R Z403 u80 80),Z5358,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u32 Z1414 32),(R u48 Z2363 48),Z3506⟩,⟨⟨(R Z697 u16 16),Z6909,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u32 Z1582 32),(R u113 Z2725 113),Z3854⟩,⟨⟨(R Z1091 u81 81),(R (R Z7359 u34 34) u98 98),(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R Z1971 u98 98),(R u50 Z2964 50),Z4907⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z5035,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1307,(R (R Z7759 u34 34) u98 98),Z1307,Z1307⟩,Z2235,(R Z3262 u128 128)⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5544,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,Z1466,(R u48 Z2408 48),Z3561⟩,⟨⟨(R u77 Z762 77),(R (R Z7000 u34 34) u98 98),(R u77 Z762 77),(R u77 Z762 77)⟩,(R u96 Z1645 96),(R Z2783 u114 114),Z3881⟩,⟨⟨(R u82 Z1133 82),(R (R Z7595 u34 34) u98 98),(R u82 Z1133 82),(R u82 Z1133 82)⟩,Z2019,Z3009,Z4935⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5105,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u82 Z1353 82),(R (R Z7821 u52 52) u116 116),(R u82 Z1353 82),(R u82 Z1353 82)⟩,(R u112 Z2275 112),Z3339⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5681,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1510,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3663⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R Z7136 u34 34) u98 98),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,(R Z1813 u67 67),Z2835,Z4128⟩,⟨⟨Z1173,(R (R Z7645 u34 34) u98 98),Z1173,Z1173⟩,(R u112 Z2067 112),(R (R Z3077 u52 52) u64 64),Z4951⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5272,(R Z347 u67 67),(R Z347 u67 67)⟩,Z1395,(R u77 Z2334 77),Z3428⟩,⟨⟨(R u77 Z646 77),(R (R Z6841 u34 34) u98 98),(R u77 Z646 77),(R u77 Z646 77)⟩,(R u96 Z1547 96),(R (R u50 (R (R Z2548 u18 18) u34 34) 50) u52 52),Z3756⟩,⟨⟨(R u82 Z1016 82),(R (R Z7256 u34 34) u98 98),(R u82 Z1016 82),(R u82 Z1016 82)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),(R u113 Z2924 113),Z4492⟩,⟨⟨Z1195,(R (R Z7694 u34 34) u98 98),Z1195,Z1195⟩,Z2136,Z3139,Z4979⟩⟩⟩,⟨⟨⟨⟨(R Z165 u3 3),Z5015,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1254,(R (R Z7747 u34 34) u98 98),Z1254,Z1254⟩,Z2208,(R Z3234 u64 64)⟩,⟨⟨Z470,Z5367,Z470,Z470⟩,(R u32 Z1431 32),(R u112 Z2377 112),Z3522⟩,⟨⟨(R u77 Z705 77),(R (R Z6926 u52 52) u116 116),(R u77 Z705 77),(R u77 Z705 77)⟩,(R u96 Z1602 96),(R u50 Z2746 50),Z3860⟩,⟨⟨Z1098,(R (R Z7383 u52 52) u116 116),Z1098,Z1098⟩,Z1978,Z2976,Z4923⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z5046,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R Z1333 u18 18),(R (R Z7763 u34 34) u98 98),(R Z1333 u18 18),(R Z1333 u18 18)⟩,Z2239,Z3321⟩,⟨⟨(R Z511 u66 66),Z5549,(R Z511 u66 66),(R Z511 u66 66)⟩,(R Z1489 u13 13),(R u112 Z2428 112),Z3613⟩,⟨⟨(R u77 Z766 77),(R (R Z7058 u34 34) u98 98),(R u77 Z766 77),(R u77 Z766 77)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2796,Z4020⟩,⟨⟨(R u82 Z1139 82),Z7601,(R u82 Z1139 82),(R u82 Z1139 82)⟩,Z2025,Z3035,Z4939⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5194,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1363,(R (R Z7838 u52 52) u116 116),Z1363,Z1363⟩,(R u112 Z2285 112),Z3372⟩,⟨⟨Z567,Z5712,Z567,Z567⟩,Z1519,(R u112 Z2477 112),Z3670⟩,⟨⟨Z967,(R (R Z7178 u34 34) u98 98),Z967,Z967⟩,Z1818,Z2839,Z4220⟩,⟨⟨Z1180,(R (R Z7649 u34 34) u98 98),Z1180,Z1180⟩,(R u112 Z2074 112),(R Z3101 u128 128),Z4960⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5330,(R Z352 u67 67),(R Z352 u67 67)⟩,Z1400,(R u77 Z2339 77),Z3451⟩,⟨⟨(R u77 Z653 77),(R (R Z6845 u34 34) u98 98),(R u77 Z653 77),(R u77 Z653 77)⟩,(R u96 Z1557 96),(R u113 Z2615 113),Z3763⟩,⟨⟨(R u82 Z1027 82),(R (R Z7326 u52 52) u116 116),(R u82 Z1027 82),(R u82 Z1027 82)⟩,Z1920,(R u113 Z2933 113),Z4596⟩,⟨⟨Z1199,(R (R Z7718 u52 52) u116 116),Z1199,Z1199⟩,Z2166,Z3154,Z4991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4996,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1221 32),(R (R (R (R Z7735 u34 34) u52 52) u98 98) u116 116),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R Z2183 u98 98),(R Z3184 u64 64)⟩,⟨⟨(R Z374 u16 16),Z5346,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1405,(R u48 Z2349 48),Z3460⟩,⟨⟨(R u77 (R Z666 u73 73) 77),(R (R Z6872 u52 52) u116 116),(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,Z1572,(R u113 Z2712 113),Z3822⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R (R Z7347 u52 52) u116 116),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,(R Z1950 u34 34),Z2946,Z4652⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5020,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7752 u34 34) u98 98),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2224,Z3251⟩,⟨⟨(R Z480 u9 9),Z5380,(R Z480 u9 9),(R Z480 u9 9)⟩,(R u96 Z1446 96),(R u112 Z2388 112),Z3531⟩,⟨⟨Z741,(R (R Z6993 u34 34) u98 98),Z741,Z741⟩,(R u96 Z1607 96),Z2754,Z3870⟩,⟨⟨(R u82 Z1122 82),(R (R Z7572 u52 52) u116 116),(R u82 Z1122 82),(R u82 Z1122 82)⟩,Z1996,(R Z2994 u114 114),Z4928⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5078,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u82 Z1341 82),(R (R Z7768 u34 34) u98 98),(R u82 Z1341 82),(R u82 Z1341 82)⟩,(R u48 Z2248 48),Z3326⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5611,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,(R u77 Z1502 77),(R u112 Z2433 112),Z3618⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R Z7128 u34 34) u98 98),(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,Z1770,Z2822,Z4076⟩,⟨⟨Z1149,Z7616,Z1149,Z1149⟩,(R u48 Z2032 48),Z3047,Z4944⟩⟩,⟨⟨⟨Z320,Z5212,Z320,Z320⟩,Z1375,Z2312,Z3392⟩,⟨⟨Z595,(R (R Z6769 u34 34) u98 98),Z595,Z595⟩,(R u32 Z1530 32),(R u113 Z2512 113),Z3701⟩,⟨⟨(R Z984 u81 81),(R (R Z7249 u34 34) u98 98),(R Z984 u81 81),(R Z984 u81 81)⟩,(R (R Z1867 u98 98) u116 116),Z2870,Z4288⟩,⟨⟨Z1188,(R (R Z7675 u52 52) u116 116),Z1188,Z1188⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3109,Z4970⟩⟩⟩,⟨⟨⟨⟨Z152,Z5001,Z152,Z152⟩,⟨(R u96 Z1236 96),(R (R Z7739 u34 34) u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R Z2188 u98 98),Z3193⟩,⟨⟨Z391,Z5353,Z391,Z391⟩,Z1409,(R u48 Z2360 48),Z3501⟩,⟨⟨Z671,Z6905,Z671,Z671⟩,(R u32 Z1577 32),(R u113 Z2719 113),Z3829⟩,⟨⟨Z1070,(R (R (R (R Z7356 u34 34) u52 52) u98 98) u116 116),Z1070,Z1070⟩,Z1959,(R u50 Z2960 50),Z4692⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z5031,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R (R Z1304 u73 73) u81 81),(R (R (R (R Z7756 u34 34) u52 52) u98 98) u116 116),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,Z2230,Z3256⟩,⟨⟨Z498,Z5511,Z498,Z498⟩,(R u96 Z1456 96),(R u48 Z2402 48),Z3557⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z6997 u34 34) u98 98),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),Z2775,Z3875⟩,⟨⟨(R u82 Z1128 82),(R (R (R (R Z7591 u34 34) u52 52) u98 98) u116 116),(R u82 Z1128 82),(R u82 Z1128 82)⟩,Z2014,Z2999,Z4932⟩⟩,⟨⟨⟨Z287,Z5086,Z287,Z287⟩,⟨Z1349,(R (R Z7818 u52 52) u116 116),Z1349,Z1349⟩,(R u112 Z2269 112),Z3333⟩,⟨⟨Z557,Z5666,Z557,Z557⟩,(R u77 Z1506 77),(R u112 Z2437 112),Z3645⟩,⟨⟨Z936,(R (R Z7133 u34 34) u98 98),Z936,Z936⟩,Z1796,Z2830,Z4096⟩,⟨⟨Z1162,(R (R Z7637 u52 52) u116 116),Z1162,Z1162⟩,(R u112 Z2061 112),Z3051,Z4948⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5269,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,Z1388,(R u77 Z2330 77),Z3424⟩,⟨⟨(R Z614 u80 80),(R (R Z6829 u34 34) u98 98),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u32 Z1534 32),(R u113 Z2518 113),Z3708⟩,⟨⟨Z989,(R (R Z7253 u34 34) u98 98),Z989,Z989⟩,Z1871,(R (R Z2891 u116 116) u128 128),Z4396⟩,⟨⟨Z1192,(R (R (R (R Z7691 u34 34) u52 52) u98 98) u116 116),Z1192,Z1192⟩,(R Z2133 u73 73),Z3132,Z4974⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),Z5012,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u96 Z1244 96),(R (R Z7744 u34 34) u98 98),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2203,(R Z3210 u128 128)⟩,⟨⟨(R Z404 u80 80),Z5362,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u32 Z1420 32),(R u48 Z2364 48),Z3512⟩,⟨⟨(R u77 Z702 77),Z6914,(R u77 Z702 77),(R u77 Z702 77)⟩,(R u96 Z1599 96),(R u113 Z2726 113),Z3855⟩,⟨⟨(R Z1093 u81 81),(R (R Z7360 u34 34) u98 98),(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R Z1972 u98 98),Z2965,Z4911⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5036,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1313,(R (R Z7760 u34 34) u98 98),Z1313,Z1313⟩,Z2236,Z3317⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5545,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,Z1471,(R u48 Z2409 48),Z3564⟩,⟨⟨(R u77 Z763 77),(R (R Z7024 u52 52) u116 116),(R u77 Z763 77),(R u77 Z763 77)⟩,(R u96 Z1648 96),(R Z2785 u114 114),Z3883⟩,⟨⟨(R u82 Z1134 82),Z7597,(R u82 Z1134 82),(R u82 Z1134 82)⟩,Z2020,Z3018,Z4936⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5128,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1356,(R (R Z7833 u52 52) u116 116),Z1356,Z1356⟩,(R u112 Z2279 112),Z3341⟩,⟨⟨(R Z563 u67 67),Z5695,(R Z563 u67 67),(R Z563 u67 67)⟩,(R u77 Z1511 77),(R u112 Z2472 112),Z3665⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z7158 u52 52) u116 116),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R Z1814 u67 67),Z2836,Z4164⟩,⟨⟨Z1175,(R (R (R (R Z7646 u34 34) u52 52) u98 98) u116 116),Z1175,Z1175⟩,(R u112 Z2070 112),(R (R Z3078 u52 52) u64 64),Z4952⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5274,(R Z348 u67 67),(R Z348 u67 67)⟩,Z1397,(R u77 Z2336 77),Z3433⟩,⟨⟨(R u77 Z647 77),(R (R (R (R Z6842 u34 34) u52 52) u98 98) u116 116),(R u77 Z647 77),(R u77 Z647 77)⟩,(R u96 Z1548 96),(R u113 Z2612 113),Z3758⟩,⟨⟨(R u82 Z1017 82),(R (R Z7266 u52 52) u116 116),(R u82 Z1017 82),(R u82 Z1017 82)⟩,Z1899,(R u113 Z2927 113),Z4528⟩,⟨⟨Z1196,(R (R Z7695 u34 34) u98 98),Z1196,Z1196⟩,Z2146,Z3147,Z4981⟩⟩⟩,⟨⟨⟨⟨Z184,Z5016,Z184,Z184⟩,⟨Z1255,(R (R (R (R Z7748 u34 34) u52 52) u98 98) u116 116),Z1255,Z1255⟩,Z2209,(R Z3235 u64 64)⟩,⟨⟨Z473,Z5368,Z473,Z473⟩,(R u32 Z1432 32),(R u112 Z2378 112),Z3524⟩,⟨⟨(R u77 Z706 77),(R (R Z6961 u34 34) u98 98),(R u77 Z706 77),(R u77 Z706 77)⟩,(R u96 Z1603 96),(R u50 Z2747 50),Z3861⟩,⟨⟨Z1103,(R (R Z7384 u52 52) u116 116),Z1103,Z1103⟩,Z1988,Z2984,Z4924⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5057,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u82 Z1335 82),(R (R Z7764 u34 34) u98 98),(R u82 Z1335 82),(R u82 Z1335 82)⟩,Z2240,Z3322⟩,⟨⟨Z512,Z5563,Z512,Z512⟩,Z1497,(R u112 Z2429 112),Z3614⟩,⟨⟨Z767,(R (R Z7097 u34 34) u98 98),Z767,Z767⟩,(R u113 (R u65 Z1701 65) 113),(R (R Z2808 u51 51) u53 53),Z4028⟩,⟨⟨(R u82 Z1140 82),Z7603,(R u82 Z1140 82),(R u82 Z1140 82)⟩,Z2026,Z3042,Z4940⟩⟩,⟨⟨⟨Z300,Z5195,Z300,Z300⟩,⟨Z1370,(R (R Z7841 u52 52) u116 116),Z1370,Z1370⟩,(R u112 Z2286 112),Z3375⟩,⟨⟨(R Z590 u16 16),(R (R Z6721 u34 34) u98 98),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u32 Z1520 32),(R u112 Z2478 112),Z3671⟩,⟨⟨Z969,(R (R Z7217 u34 34) u98 98),Z969,Z969⟩,Z1851,Z2840,Z4224⟩,⟨⟨Z1181,(R (R Z7650 u34 34) u98 98),Z1181,Z1181⟩,(R u112 Z2076 112),(R (R Z3103 u116 116) u128 128),Z4966⟩⟩,⟨⟨⟨Z353,Z5340,Z353,Z353⟩,Z1401,(R u77 Z2340 77),Z3452⟩,⟨⟨(R u77 Z654 77),(R (R Z6846 u34 34) u98 98),(R u77 Z654 77),(R u77 Z654 77)⟩,(R u96 Z1558 96),(R u113 Z2616 113),Z3783⟩,⟨⟨(R u82 Z1029 82),Z7330,(R u82 Z1029 82),(R u82 Z1029 82)⟩,Z1922,(R u113 Z2934 113),Z4600⟩,⟨⟨Z1200,(R (R Z7719 u52 52) u116 116),Z1200,Z1200⟩,Z2168,Z3155,Z4992⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20540 ok20540)
