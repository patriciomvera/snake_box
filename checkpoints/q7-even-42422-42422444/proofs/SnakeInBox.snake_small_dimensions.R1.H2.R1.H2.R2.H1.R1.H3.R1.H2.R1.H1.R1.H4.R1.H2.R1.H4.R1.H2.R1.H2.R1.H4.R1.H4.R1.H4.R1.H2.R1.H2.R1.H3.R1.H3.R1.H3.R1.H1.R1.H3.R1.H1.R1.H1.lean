import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s34951 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 3424597) (lf 1099005860212736104) (lf 1335435)) (node (lf 12819226767) (lf 963880284506996808) (lf 12819226767) (lf 12819226767)) (node (lf 12322848423588720590862) (lf 9298122885732774887482) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1153054011328954544) (lf 8560199052099731406856) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 113811198828687) (lf 734170311808974864) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416524441) (lf 6346436645261274316816) (lf 12416524441) (lf 12416524441)) (node (lf 12618104422856315822150) (lf 10805673996) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 113643749955257345633878072) (lf 9529753614) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 102814874558603) (lf 963859940924637212) (lf 102814874558603) (lf 102814874558603)) (node (lf 516129) (lf 9371864809538799108124) (lf 516129) (lf 516129)) (node (lf 16980353237) (lf 141298384584742) (lf 16980353237) (lf 16980353237)) (node (lf 14093889002893308837950) (lf 107762475171908) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 100066833784994) (lf 810743601377476654) (lf 100066833784994) (lf 100066833784994)) (node (lf 128107132035271) (lf 7896044227642150830124) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443580645) (lf 141303753916524) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 13153894442) (lf 3309861) (lf 3309861)))) (node (node (node (lf 109962438246537) (lf 3228003) (lf 109962438246537) (lf 109962438246537)) (node (lf 16174686383) (lf 1144026466477916236) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 9372026963314640552008) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867093) (lf 1125984578634203148) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 79724190736521) (lf 954852740864573456) (lf 79724190736521) (lf 79724190736521)) (node (lf 137451571470490) (lf 9371864802941729341456) (lf 137451571470490) (lf 137451571470490)) (node (lf 8120901705) (lf 9530515470) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979483) (lf 108861181181966) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10537361549) (lf 927831144039825438) (lf 10537361549) (lf 10537361549)) (node (lf 1515697) (lf 9372080983420424912926) (lf 1515697) (lf 1515697)) (node (lf 8523603999) (lf 17247862826) (lf 8523603999) (lf 8523603999)) (node (lf 3219847) (lf 7248101412) (lf 3219847) (lf 3219847))) (node (node (lf 97318121824393) (lf 900827139937992756) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663051) (lf 8855364991469339918380) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 639585916695986184) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424565) (lf 127550597431338) (lf 3424565) (lf 3424565)))) (node (node (node (lf 86321394720907) (lf 3457393) (lf 86321394720907) (lf 86321394720907)) (node (lf 16443220149) (lf 1135024764781297750) (lf 16443220149) (lf 16443220149)) (node (lf 16174948553) (lf 9150666044325327929434) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040563618513076) (lf 9395585036) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14295670937) (lf 810737553325326360) (lf 14295670937) (lf 14295670937)) (node (lf 16980091067) (lf 6420178589958019465240) (lf 16980091067) (lf 16980091067)) (node (lf 8255168603) (lf 141300398768196) (lf 8255168603) (lf 8255168603)) (node (lf 140204578857179) (lf 9076842997451894620174) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 10671579279) (lf 927833893154439208) (lf 10671579279) (lf 10671579279)) (node (lf 8412670172896167502018) (lf 7600977385056530694184) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 761937) (lf 17248878696) (lf 761937) (lf 761937)) (node (lf 3293453) (lf 1044943972181000228) (lf 3293453) (lf 3293453))) (node (node (lf 1342130966965370923) (lf 1144021519816441908) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 44535388921925) (lf 9372080991117006307372) (lf 44535388921925) (lf 44535388921925)) (node (lf 8255266859) (lf 74769609555976) (lf 8255266859) (lf 8255266859)) (node (lf 3522881) (lf 134153707094086) (lf 3522881) (lf 3522881)))) (node (node (node (lf 25840603766799) (lf 3244411) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655861) (lf 6346364587667236257808) (lf 3825655861) (lf 3825655861)) (node (lf 5973385285) (lf 74769206878216) (lf 5973385285) (lf 5973385285)) (node (lf 13798732086116386258998) (lf 9002893890470824935436) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1261038684137005064) (lf 1135014318682636312) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 4228243487) (lf 7527046286976412385308) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 107760797122596) (lf 1810525) (lf 1810525)) (node (lf 114852675792886373586534460) (lf 1261610) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319057) (lf 837764099630121004) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 8855220876281263800364) (lf 1646665) (lf 1646665)) (node (lf 1777825) (lf 909835981346619425) (lf 1777825) (lf 1777825)) (node (lf 3490073) (lf 91266713206822) (lf 3490073) (lf 3490073))) (node (node (lf 103365905588364) (lf 918836589504331834) (lf 103365905588364) (lf 103365905588364)) (node (lf 121509793849485) (lf 9371873829932193398836) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114734767) (lf 9127149576) (lf 17114734767) (lf 17114734767)) (node (lf 3162443) (lf 137455463252086) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 22541666230281) (lf 3359067) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719401) (lf 1117002669690388552) (lf 3288719401) (lf 3288719401)) (node (lf 114912858267791) (lf 9298239979323086733370) (lf 114912858267791) (lf 114912858267791)) (node (lf 958579) (lf 639588115316588556) (lf 958579) (lf 958579))) (node (node (lf 927837191354310794) (lf 878288798419763216) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1531963) (lf 6862963493724590800912) (lf 1531963) (lf 1531963)) (node (lf 14967038151) (lf 1157533965281181708) (lf 14967038151) (lf 14967038151)) (node (lf 136905775456473) (lf 78072573624334) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120407194820747) (lf 1134996726765027356) (lf 120407194820747) (lf 120407194820747)) (node (lf 466977) (lf 9298113862040845713436) (lf 466977) (lf 466977)) (node (lf 16980353181) (lf 1157532867514368038) (lf 16980353181) (lf 16980353181)) (node (lf 17114783967) (lf 1126034057596977268) (lf 17114783967) (lf 17114783967))) (node (node (lf 31338833174565) (lf 918829992434565166) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455598217) (lf 9298059827641410191404) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 1157562559697469558) (lf 1908841) (lf 1908841)) (node (lf 3227943) (lf 884778) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13624254603) (lf 3178857) (lf 13624254603) (lf 13624254603)) (node (lf 11879653521) (lf 1117005968225271886) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 8855419052257054507084) (lf 7583965261) (lf 7583965261)) (node (lf 13724936103172250681428) (lf 891789696731217932) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 114908697059465) (lf 1116982327450206224) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094124077) (lf 9372080975723843518480) (lf 4094124077) (lf 4094124077)) (node (lf 14564384969) (lf 141296774512654) (lf 14564384969) (lf 14564384969)) (node (lf 68727732002875) (lf 134149948997646) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 121506572230797) (lf 1080953531370700830) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105505) (lf 7822194198753371848744) (lf 2105505) (lf 2105505)) (node (lf 14967070879) (lf 13153894433) (lf 14967070879) (lf 14967070879)) (node (lf 3416479) (lf 13288128548) (lf 3416479) (lf 3416479))) (node (node (lf 128104447402121) (lf 927848737702264884) (lf 128104447402121) (lf 128104447402121)) (node (lf 1486246157188956235) (lf 9298113870836938735660) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 132506789159081) (lf 7453124191697502322696) (lf 132506789159081) (lf 132506789159081)) (node (lf 3424567) (lf 134148204101674) (lf 3424567) (lf 3424567)))) (node (node (node (lf 112710479093899) (lf 3178869) (lf 112710479093899) (lf 112710479093899)) (node (lf 65425170161703) (lf 1135026963804553306) (lf 65425170161703) (lf 65425170161703)) (node (lf 6107619413) (lf 9372081016405773746266) (lf 6107619413) (lf 6107619413)) (node (lf 9298276040562678857908) (lf 1044912086343565324) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 116560313417880) (lf 900809545872900120) (lf 116560313417880) (lf 116560313417880)) (node (lf 12684992669) (lf 7527046284777389129752) (lf 12684992669) (lf 12684992669)) (node (lf 121510733373595) (lf 17248239724) (lf 121510733373595) (lf 121510733373595)) (node (lf 9372081034555501134010) (lf 1261604) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 122606218076303) (lf 981877088682983464) (lf 122606218076303) (lf 122606218076303)) (node (lf 1026937276964839618) (lf 9371873823335123632168) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 106390194915959185433296928) (lf 17248993398) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293455) (lf 1098989367538040868) (lf 3293455) (lf 3293455))) (node (node (lf 59926672416811) (lf 927841589735833654) (lf 59926672416811) (lf 59926672416811)) (node (lf 42336231399437) (lf 8043618181331607306286) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 909801896485879816) (lf 16846250187) (lf 16846250187)) (node (lf 3227973) (lf 13556875338) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1215997190170869775) (lf 3416479) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 3825639465) (lf 6198808649475800924176) (lf 3825639465) (lf 3825639465)) (node (lf 14564368581) (lf 9127862280) (lf 14564368581) (lf 14564368581)) (node (lf 140204310192311) (lf 1044912086612508684) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10330573028833030774792) (lf 774708756574732316) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325103) (lf 7600842270470639566876) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 141300800765988) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606975708) (lf 134150754304042) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 160532187643941) (lf 918841537910636588) (lf 160532187643941) (lf 160532187643941)) (node (lf 40136939708425) (lf 7600869300864496861228) (lf 40136939708425) (lf 40136939708425)) (node (lf 942187) (lf 1157559257941311558) (lf 942187) (lf 942187)) (node (lf 3440925) (lf 127554489745446) (lf 3440925) (lf 3440925))) (node (node (lf 26941189349415) (lf 981886984287633466) (lf 26941189349415) (lf 26941189349415)) (node (lf 8117504253868195217548) (lf 9371783759039157452854) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654084772014) (lf 1044909887320309768) (lf 139654084772014) (lf 139654084772014)) (node (lf 3293515) (lf 9224281871739832057924) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1188989886728896521) (lf 3408225) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3288702993) (lf 927853684363739212) (lf 3288702993) (lf 3288702993)) (node (lf 14966972619) (lf 7600977402648716738632) (lf 14966972619) (lf 14966972619)) (node (lf 16577896691) (lf 7305550241306580729868) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361898509) (lf 810737552788455440) (lf 44531361898509) (lf 44531361898509)) (node (lf 1414197357364871227) (lf 8855211853688846254096) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1777753) (lf 1157559254048997388) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 8560036925811680657422) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 981886983952629915) (lf 783715955963707422) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564857) (lf 9372026939125384740892) (lf 1564857) (lf 1564857)) (node (lf 6376087631) (lf 1157562554328760358) (lf 6376087631) (lf 6376087631)) (node (lf 1056895) (lf 1044926379994693668) (lf 1056895) (lf 1056895))) (node (node (lf 31338833174537) (lf 981880387217866798) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035209) (lf 8043699245025388494892) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 6124949611188743929864) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162411) (lf 909834881834975274) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1155085) (lf 3195245) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 981901277938794580) (lf 1482805) (lf 1482805)) (node (lf 7583965201) (lf 9372081008709192351820) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028069) (lf 1098955282677268492) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 114910844559497) (lf 878287699444989976) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094074909) (lf 6862891440528599253016) (lf 4094074909) (lf 4094074909)) (node (lf 16711885013) (lf 10335060001) (lf 16711885013) (lf 16711885013)) (node (lf 69827243630651) (lf 882783599538503694) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 121508719730829) (lf 774711505823563816) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663171) (lf 9371720700947792756776) (lf 1663171) (lf 1663171)) (node (lf 17114587343) (lf 13288874054) (lf 17114587343) (lf 17114587343)) (node (lf 3547567) (lf 16375513124) (lf 3547567) (lf 3547567))) (node (node (lf 1044936280432255142) (lf 981883685752750132) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 120410282221707) (lf 9150548925446248644652) (lf 120410282221707) (lf 120410282221707)) (node (lf 1080992018976014504) (lf 9224011622776840503304) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3506491) (lf 127556503011396) (lf 3506491) (lf 3506491)))) (node (node (node (lf 112711552868493) (lf 3408249) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669479) (lf 1144046257687216240) (lf 135802102669479) (lf 135802102669479)) (node (lf 745557) (lf 9372081032898448162936) (lf 745557) (lf 745557)) (node (lf 69827109511255) (lf 108861046964236) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14429708441) (lf 927848735823216664) (lf 14429708441) (lf 14429708441)) (node (lf 1564735) (lf 9372080980121890029592) (lf 1564735) (lf 1564735)) (node (lf 138003676356763) (lf 141298384551972) (lf 138003676356763) (lf 138003676356763)) (node (lf 2072701) (lf 10335649828) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 1116985077504344104) (lf 1318945) (lf 1318945)) (node (lf 179225630408775) (lf 9298239969427482083368) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105567) (lf 1157533969039278148) (lf 2105567) (lf 2105567)) (node (lf 3440913) (lf 1108013059601661988) (lf 3440913) (lf 3440913))) (node (node (lf 33538124898317) (lf 1080963977066709046) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928820162573) (lf 7527109350565335220276) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 747672307753074696) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162439) (lf 15570141288) (lf 3162439) (lf 3162439)))) (node (node (node (lf 87420906365067) (lf 3539325) (lf 87420906365067) (lf 87420906365067)) (node (lf 8120639513) (lf 7600761199080276983824) (lf 8120639513) (lf 8120639513)) (node (lf 16443416773) (lf 1157552656710696968) (lf 16443416773) (lf 16443416773)) (node (lf 1144050661371592886) (lf 1107962482066817036) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 12416393353) (lf 819744752848519196) (lf 12416393353) (lf 12416393353)) (node (lf 12819292319) (lf 8043591149838238384156) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 134151224066084) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609204125884) (lf 13557252170) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 30239724216359) (lf 963864889196724268) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874309) (lf 9297969755648862617644) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876163) (lf 111057922768929) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 137450094542886) (lf 3408159) (lf 3408159))) (node (node (lf 34637770743823) (lf 1135014320964337722) (lf 34637770743823) (lf 34637770743823)) (node (lf 990906280989720716) (lf 9372026953419035902006) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1974385) (lf 111059801817096) (lf 1974385) (lf 1974385)) (node (lf 3359055) (lf 1044943972449714246) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 110512261177481) (lf 3514795) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703057) (lf 981896882039767116) (lf 7583703057) (lf 7583703057)) (node (lf 14966972559) (lf 8855365006862502707272) (lf 14966972559) (lf 14966972559)) (node (lf 2007157) (lf 747682209934393356) (lf 2007157) (lf 2007157))) (node (node (lf 82209907356971112272592904) (lf 900827137522073616) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 104466222637210) (lf 7527109330774125920272) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973401625) (lf 141296773922830) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302006923448) (lf 909805195020812302) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1279055281669775372) (lf 837759151492251678) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 1548473) (lf 7600833264370896437278) (lf 1548473) (lf 1548473)) (node (lf 8523604055) (lf 141300398063658) (lf 8523604055) (lf 8523604055)) (node (lf 2105599) (lf 107756703268900) (lf 2105599) (lf 2105599))) (node (node (lf 31338833158153) (lf 1144009973803499566) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560226109437932765320) (lf 9371864818334892130348) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621361843598065704) (lf 8559919828922833928200) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3326251) (lf 1126008766681628714) (lf 3326251) (lf 3326251)))) (node (node (node (lf 42334217805837) (lf 3285391) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363716799950966136868) (lf 1144030864524427348) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027448465) (lf 9298140915524447191126) (lf 14027448465) (lf 14027448465)) (node (lf 139104664461525) (lf 7453232280287582666764) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7674638256168252850312) (lf 774708756306296856) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107741) (lf 7895909108658213191704) (lf 8389107741) (lf 8389107741)) (node (lf 16711884953) (lf 1261601) (lf 16711884953) (lf 16711884953)) (node (lf 140204713140459) (lf 9076689875064563744782) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1288081172622204942) (lf 837761900606865448) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 178125984563269) (lf 7527109343968265453608) (lf 178125984563269) (lf 178125984563269)) (node (lf 778329) (lf 13557047370) (lf 778329) (lf 778329)) (node (lf 3293449) (lf 909834881834975268) (lf 3293449) (lf 3293449))) (node (node (lf 32438747504683) (lf 1116991674574110772) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634004080183119200394) (lf 9298239971626505338924) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255283307) (lf 1044919785072951304) (lf 8255283307) (lf 8255283307)) (node (lf 3408193) (lf 137452107808836) (lf 3408193) (lf 3408193)))) (node (node (node (lf 918828891648401546) (lf 3506553) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16577454263) (lf 1144052854756982908) (lf 16577454263) (lf 16577454263)) (node (lf 942167) (lf 17247862817) (lf 942167) (lf 942167)) (node (lf 69826975031351) (lf 134149814779916) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14362591384) (lf 981891931351760920) (lf 14362591384) (lf 14362591384)) (node (lf 8523341883) (lf 7600815248872875294748) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967399051418) (lf 1318948) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 114852675792889672658419804) (lf 11141333030) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270353) (lf 783720904101576748) (lf 270353) (lf 270353)) (node (lf 963883583378350274) (lf 9372080988917983051816) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 2105565) (lf 141300398391364) (lf 2105565) (lf 2105565)) (node (lf 3375385) (lf 1126034055449444388) (lf 3375385) (lf 3375385))) (node (node (lf 59926403915789) (lf 1144014371850010678) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 7600977391653600460852) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429788191944845393964) (lf 7453232278088559411208) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3293511) (lf 16509747308) (lf 3293511) (lf 3293511)))) (node (node (node (lf 113810124972175) (lf 3441023) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622839) (lf 6862900443329807499280) (lf 16711622839) (lf 16711622839)) (node (lf 6376054855) (lf 76968230133772) (lf 6376054855) (lf 6376054855)) (node (lf 66528440295513) (lf 10335928334) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14563877001) (lf 900809546141335580) (lf 14563877001) (lf 14563877001)) (node (lf 17114325151) (lf 7600977378459460927516) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 137449758998564) (lf 14832853197) (lf 14832853197)) (node (lf 14093889002893577470046) (lf 16510042230) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 161631833538599) (lf 1116987276527599660) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912455614661) (lf 9371765739143089799212) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925283) (lf 1157562556744679498) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 891803992932794406) (lf 3522847) (lf 3522847))) (node (node (lf 11879702671) (lf 927851485340483656) (lf 11879702671) (lf 11879702671)) (node (lf 52232104534087) (lf 8855355991966666555450) (lf 52232104534087) (lf 52232104534087)) (node (lf 111225898279994892218925104) (lf 135249057988616) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3227987) (lf 9076843030437243453514) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 1597579) (lf 3359063) (lf 1126027458379612264) (lf 1597579)) (node (lf 855780697969049742) (lf 981894680869027912) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858300615) (lf 9371909862027747311674) (lf 114912858300615) (lf 114912858300615)) (node (lf 1990771) (lf 1044909887589253128) (lf 1990771) (lf 1990771))) (node (node (lf 783713206245908618) (lf 878285499884830736) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711622825) (lf 8043537100045640073232) (lf 16711622825) (lf 16711622825)) (node (lf 14564384967) (lf 9396297740) (lf 14564384967) (lf 14564384967)) (node (lf 136905775554793) (lf 882783596853886990) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 120407060603019) (lf 981874339434151964) (lf 120407060603019) (lf 120407060603019)) (node (lf 1056831) (lf 8043708243428550230044) (lf 1056831) (lf 1056831)) (node (lf 14832803997) (lf 11140382753) (lf 14832803997) (lf 14832803997)) (node (lf 17114816759) (lf 1126007669317910596) (lf 17114816759) (lf 17114816759))) (node (node (lf 100067236438178) (lf 837765199141748782) (lf 100067236438178) (lf 100067236438178)) (node (lf 114912455614601) (lf 8043618180232095678508) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241477) (lf 141304022384748) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 13288128554) (lf 3326245) (lf 3326245)))) (node (node (node (lf 109962438312073) (lf 3260771) (lf 109962438312073) (lf 109962438312073)) (node (lf 11879686313) (lf 963883580894396494) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 9372081006510169096264) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867061) (lf 76968632811532) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 97316511015053) (lf 963859940119330832) (lf 97316511015053) (lf 97316511015053)) (node (lf 137451705688218) (lf 8043708236831480463376) (lf 137451705688218) (lf 137451705688218)) (node (lf 5973286937) (lf 882794047180668942) (lf 5973286937) (lf 5973286937)) (node (lf 69827377979451) (lf 111060204470286) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 12684861595) (lf 954852741804097566) (lf 12684861595) (lf 12684861595)) (node (lf 2105529) (lf 6862963506918730334248) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 141303619682346) (lf 14967070935) (lf 14967070935)) (node (lf 3252619) (lf 134148203560996) (lf 3252619) (lf 3252619))) (node (node (lf 128104984289447) (lf 918833290969448500) (lf 128104984289447) (lf 128104984289447)) (node (lf 50033081294923) (lf 9298086849239174463532) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108474212521) (lf 78074452492296) (lf 128108474212521) (lf 128108474212521)) (node (lf 3473717) (lf 1099005860212703274) (lf 3473717) (lf 3473717)))) (node (node (node (lf 95117487743115) (lf 3482023) (lf 95117487743115) (lf 95117487743115)) (node (lf 134153036562613) (lf 1144031964036055126) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027399313) (lf 9298239996915272777818) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040563618382004) (lf 882782497342308364) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14295670941) (lf 819744752580083736) (lf 14295670941) (lf 14295670941)) (node (lf 12685058221) (lf 6641539518842936737816) (lf 12685058221) (lf 12685058221)) (node (lf 8255135819) (lf 111061009776673) (lf 8255135819) (lf 8255135819)) (node (lf 140204578791643) (lf 1098956382189486094) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 12819095707) (lf 954855490918711336) (lf 12819095707) (lf 12819095707)) (node (lf 954875284611965122) (lf 8043699242826365239336) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 761889) (lf 1319020) (lf 761889) (lf 761889)) (node (lf 3326221) (lf 108858899480612) (lf 3326221) (lf 3326221))) (node (node (lf 1417261) (lf 837769597188259894) (lf 1417261) (lf 1417261)) (node (lf 59928820162635) (lf 8043591159733843034158) (lf 59928820162635) (lf 59928820162635)) (node (lf 7181262891) (lf 9127100424) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 135253218738246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 43432789811215) (lf 3277179) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655849) (lf 6420151563962208682000) (lf 3825655849) (lf 3825655849)) (node (lf 6241820741) (lf 747672307484598280) (lf 6241820741) (lf 6241820741)) (node (lf 140204444672215) (lf 9224254819355742208012) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1261056276323049480) (lf 1144003925751349272) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 8523341871) (lf 8043555121041219354652) (lf 8523341871) (lf 8523341871)) (node (lf 6241869909) (lf 108856349065249) (lf 6241869909) (lf 6241869909)) (node (lf 139105067245789) (lf 108861986488362) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1368227) (lf 900814494413422636) (lf 1368227) (lf 1368227)) (node (lf 44535120453701) (lf 9371729710346070769708) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105553) (lf 1157536168196784198) (lf 2105553) (lf 2105553)) (node (lf 3522841) (lf 107763280150566) (lf 3522841) (lf 3522841))) (node (node (lf 12617883788) (lf 927843788759089210) (lf 12617883788) (lf 12617883788)) (node (lf 114912724033677) (lf 9371927873127721943092) (lf 114912724033677) (lf 114912724033677)) (node (lf 16174932143) (lf 882780298319052808) (lf 16174932143) (lf 16174932143)) (node (lf 3195211) (lf 8560181070686570725444) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 40133852274697) (lf 3391835) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719377) (lf 1135017068199903304) (lf 3288719377) (lf 3288719377)) (node (lf 14027448463) (lf 9298276008120105762874) (lf 14027448463) (lf 14027448463)) (node (lf 8255365235) (lf 6124958620587021942796) (lf 8255365235) (lf 8255365235))) (node (node (lf 1187857) (lf 756694357259911184) (lf 1187857) (lf 1187857)) (node (lf 67624059232299) (lf 7527046280379342618640) (lf 67624059232299) (lf 67624059232299)) (node (lf 16577716439) (lf 1157552656979132428) (lf 16577716439) (lf 16577716439)) (node (lf 136905775456441) (lf 1098956382188896270) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120409073901723) (lf 1144003926019784732) (lf 120409073901723) (lf 120409073901723)) (node (lf 401441) (lf 8855419025868775440412) (lf 401441) (lf 401441)) (node (lf 9298154428528259072156) (lf 1044926379994693665) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114783935) (lf 91262283989028) (lf 17114783935) (lf 17114783935))) (node (node (lf 22542605918217) (lf 927837191689322542) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 9371846803936382615596) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 5239505895649074839560) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309863) (lf 16375513130) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10403045515) (lf 3211625) (lf 10403045515) (lf 10403045515)) (node (lf 16174686377) (lf 1135020366734786638) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 9150566957436944203852) (lf 5436448785) (lf 5436448785)) (node (lf 13724936101522781667380) (lf 909804095509135372) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 114910844559503) (lf 1134996725959720976) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094124061) (lf 5829873772398985314328) (lf 4094124061) (lf 4094124061)) (node (lf 16711885015) (lf 1157559254183215118) (lf 16711885015) (lf 16711885015)) (node (lf 68727731871803) (lf 135249460641806) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12684861581) (lf 1116982328389730334) (lf 12684861581) (lf 12684861581)) (node (lf 9445588753034933305504) (lf 7895981175048344272936) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 13154656324) (lf 14967038159) (lf 14967038159)) (node (lf 3449251) (lf 13556596772) (lf 3449251) (lf 3449251))) (node (node (lf 128104984289417) (lf 954862087988478004) (lf 128104984289417) (lf 128104984289417)) (node (lf 1486246157188972619) (lf 9371900847131911159852) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 136904835670185) (lf 8559928836122088685576) (lf 136904835670185) (lf 136904835670185)) (node (lf 3506487) (lf 137447141638186) (lf 3506487) (lf 3506487)))) (node (node (node (lf 112711552835723) (lf 3277173) (lf 112711552835723) (lf 112711552835723)) (node (lf 11437512784544570728486) (lf 1144034163059310682) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 7718232149) (lf 9298276037806919712880) (lf 7718232149) (lf 7718232149)) (node (lf 2023543) (lf 76973062045708) (lf 2023543) (lf 2023543))) (node (node (lf 14228553880) (lf 918823944382414872) (lf 14228553880) (lf 14228553880)) (node (lf 16980091053) (lf 8855211858086892765208) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139035) (lf 141303619993716) (lf 138003542139035) (lf 138003542139035)) (node (lf 9372081034554964132026) (lf 107762474844196) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122608365592731) (lf 981891932425502760) (lf 122608365592731) (lf 122608365592731)) (node (lf 1630279) (lf 8043744278822639026216) (lf 1630279) (lf 1630279)) (node (lf 1827037) (lf 16778215457) (lf 1827037) (lf 1827037)) (node (lf 3326223) (lf 1126010965704917028) (lf 3326223) (lf 3326223))) (node (node (lf 33538124898341) (lf 954863187500105782) (lf 33538124898341) (lf 33538124898341)) (node (lf 59929625469003) (lf 9371864819434403758126) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930637) (lf 1044909887320260616) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260741) (lf 134153975529546) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1216014782356914191) (lf 3441021) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 3825639449) (lf 6420169578360718196752) (lf 3825639449) (lf 3825639449)) (node (lf 16443449557) (lf 1157532865501102088) (lf 16443449557) (lf 16443449557)) (node (lf 1144050661371822294) (lf 9003056020057410568204) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1253513) (lf 783715955829489692) (lf 1253513) (lf 1253513)) (node (lf 12819325087) (lf 9371729701549977747484) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 141302814277668) (lf 6241820749) (lf 6241820749)) (node (lf 1153060609606975676) (lf 137449289236522) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 160532187676709) (lf 927836092177694764) (lf 160532187676709) (lf 160532187676709)) (node (lf 57729796874311) (lf 7822230229749414133804) (lf 57729796874311) (lf 57729796874311)) (node (lf 23757471850) (lf 1157560357452955718) (lf 23757471850) (lf 23757471850)) (node (lf 3473693) (lf 11140956198) (lf 3473693) (lf 3473693))) (node (node (lf 26941189349391) (lf 1080966176089964602) (lf 26941189349391) (lf 26941189349391)) (node (lf 936861435992506508) (lf 9371864823832450269238) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131957100495022) (lf 74774038790152) (lf 131957100495022) (lf 131957100495022)) (node (lf 3342667) (lf 1044942872938086468) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1188989886728962057) (lf 3440993) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 7583703085) (lf 954875282128011340) (lf 7583703085) (lf 7583703085)) (node (lf 13893197967) (lf 8855355999663247949896) (lf 13893197967) (lf 13893197967)) (node (lf 16846332147) (lf 639588120148426764) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175854089) (lf 819744752043212816) (lf 26939175854089) (lf 26939175854089)) (node (lf 11585104751533025091626) (lf 9371720687753653223440) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 5973401685) (lf 1157560353560641548) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812360920) (lf 9224119712466432475150) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 981886983818403978) (lf 810737553727979550) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1564849) (lf 9372062967922403770396) (lf 1564849) (lf 1564849)) (node (lf 8523604059) (lf 344097) (lf 8523604059) (lf 8523604059)) (node (lf 1056893) (lf 91266713174052) (lf 1056893) (lf 1056893))) (node (node (lf 57727112241161) (lf 1080959579020197934) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906121) (lf 8855355984270085161004) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621361844068098120) (lf 76974940848136) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3195179) (lf 107759387836458) (lf 3195179) (lf 3195179)))) (node (node (node (lf 24740957921293) (lf 3244397) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325255864357) (lf 1080980469741125716) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027448525) (lf 9372081009808703979598) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028053) (lf 1107962482066227212) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6493974569610265067656) (lf 734173610880778264) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8389107765) (lf 7379400274593406222360) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 10335821860) (lf 14564368537) (lf 14564368537)) (node (lf 69827243499579) (lf 7453376396575170412558) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8117414157133615939724) (lf 783718705078321192) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 8043564134837543878696) (lf 1613893) (lf 1613893)) (node (lf 14966972575) (lf 13288611910) (lf 14966972575) (lf 14966972575)) (node (lf 3383707) (lf 16509747236) (lf 3383707) (lf 3383707))) (node (node (lf 1044931881915957384) (lf 981891933230809140) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 129206375243915) (lf 9298122878036193493036) (lf 129206375243915) (lf 129206375243915)) (node (lf 1117020815994978472) (lf 84671522488328) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3522875) (lf 13154222148) (lf 3522875) (lf 3522875)))) (node (node (node (lf 112711552966797) (lf 3424633) (lf 112711552966797) (lf 112711552966797)) (node (lf 16577405111) (lf 1144046259834699888) (lf 16577405111) (lf 16577405111)) (node (lf 942165) (lf 141300398063649) (lf 942165) (lf 942165)) (node (lf 69827109511223) (lf 111060070252556) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14429905049) (lf 954852741401444376) (lf 14429905049) (lf 14429905049)) (node (lf 4228341815) (lf 6346391615862070296604) (lf 4228341815) (lf 4228341815)) (node (lf 138003407790235) (lf 2818867233) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732084845) (lf 134150754304036) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270367) (lf 1134999476013858856) (lf 270367) (lf 270367)) (node (lf 179226167279687) (lf 9372026945722454507560) (lf 179226167279687) (lf 179226167279687)) (node (lf 1826977) (lf 1157536168062566468) (lf 1826977) (lf 1826977)) (node (lf 3457297) (lf 134148204101668) (lf 3457297) (lf 3457297))) (node (node (lf 59927477723179) (lf 1116992774085738550) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132458639373) (lf 7600896326860307644468) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788193594314408012) (lf 91268592222216) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3211591) (lf 135255500439656) (lf 3211591) (lf 3211591)))) (node (node (node (lf 96216999387275) (lf 3359103) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416639157) (lf 9371648630159615164432) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269854716100) (lf 1157559253780561928) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1144050111280234678) (lf 1125976880844734476) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14563877001) (lf 878301993364799516) (lf 14563877001) (lf 14563877001)) (node (lf 17114325175) (lf 7527109337371195686940) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 141303619682340) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 15570518120) (lf 2089087) (lf 2089087))) (node (node (lf 1324087980348211239) (lf 981879287706239020) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259970569) (lf 6863008545114027376684) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876131) (lf 141300801044554) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 7305793449980110340134) (lf 3440927) (lf 3440927))) (node (node (lf 11142112670088899641358) (lf 1144016570873266234) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1695823) (lf 9372080996614564446262) (lf 1695823) (lf 1695823)) (node (lf 13577380161132188991536) (lf 127552476479496) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3408207) (lf 9076843028238220197958) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 110512261243017) (lf 3539297) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702701) (lf 1080976071694614604) (lf 11879702701) (lf 11879702701)) (node (lf 8191291231262545068174) (lf 9298140907827865796680) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867123) (lf 84671790923788) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 82209907429036952849072140) (lf 918823943845543952) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 137451705696443) (lf 7600896307069098344464) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973385289) (lf 141296773971982) (lf 5973385289) (lf 5973385289)) (node (lf 9445854496202495295672) (lf 1044913185855193102) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1279072873855819788) (lf 878304192522305566) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 1548465) (lf 8855419026968287068190) (lf 1548465) (lf 1548465)) (node (lf 6376054815) (lf 141300532297770) (lf 6376054815) (lf 6376054815)) (node (lf 2105597) (lf 108856349114404) (lf 2105597) (lf 2105597))) (node (node (lf 57727112224777) (lf 819754099167117364) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 7822347323339725979692) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803301) (lf 630578721870413832) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522863) (lf 1044946171204288554) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1206988891270283277) (lf 3375473) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1387172460931514421) (lf 981902377450422358) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14027432137) (lf 9371927891819419615318) (lf 14027432137) (lf 14027432137)) (node (lf 139104664330421) (lf 8560036924712169029644) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7674638256168252833928) (lf 878296495538143256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107381) (lf 8043483061248158040088) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 1319066) (lf 1794139) (lf 1794139)) (node (lf 140204713140443) (lf 909805197302775822) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1288081174635479071) (lf 900812295390167080) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 178126521434181) (lf 7600896320263237877800) (lf 178126521434181) (lf 178126521434181)) (node (lf 778321) (lf 17248632906) (lf 778321) (lf 778321)) (node (lf 3326217) (lf 1044942872669356068) (lf 3326217) (lf 3326217))) (node (node (lf 1342104577880981547) (lf 1135006073083625524) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8634058123378647646346) (lf 9372026947921477763116) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315742795) (lf 84671523029000) (lf 7315742795) (lf 7315742795)) (node (lf 3440961) (lf 111063962566726) (lf 3440961) (lf 3440961)))) (node (node (node (lf 918828892453707914) (lf 3539321) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16577388711) (lf 1144052856904466556) (lf 16577388711) (lf 16577388711)) (node (lf 942171) (lf 141304022384673) (lf 942171) (lf 942171)) (node (lf 13798732086666477846614) (lf 135249326424076) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 14362787992) (lf 1080953530968047640) (lf 14362787992) (lf 14362787992)) (node (lf 4228309039) (lf 8043537106642709839900) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029609626) (lf 1056804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419772) (lf 909818394529316902) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319071) (lf 810742501865848876) (lf 1319071) (lf 1319071)) (node (lf 113263121064130) (lf 6862972516317008347180) (lf 113263121064130) (lf 113263121064130)) (node (lf 1810593) (lf 1157559257807093828) (lf 1810593) (lf 1810593)) (node (lf 3408153) (lf 11140415526) (lf 3408153) (lf 3408153))) (node (node (lf 103365905588364) (lf 1144021519950659638) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912724082829) (lf 8043699249423435006004) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114734827) (lf 8560036922513145774088) (lf 17114734827) (lf 17114734827)) (node (lf 3342663) (lf 16778215532) (lf 3342663) (lf 3342663)))) (node (node (node (lf 113811198713999) (lf 3473791) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622761) (lf 7822131135164449013776) (lf 12416622761) (lf 12416622761)) (node (lf 7986733143) (lf 141296639705100) (lf 7986733143) (lf 7986733143)) (node (lf 66528440295481) (lf 84671925682190) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 87421711769739) (lf 918823944650850332) (lf 87421711769739) (lf 87421711769739)) (node (lf 516157) (lf 7822338307344378200092) (lf 516157) (lf 516157)) (node (lf 16980353243) (lf 137447611514916) (lf 16980353243) (lf 16980353243)) (node (lf 14093889002893577470014) (lf 16778477690) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 100617059377319) (lf 1135001675037114412) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125765) (lf 7527109346167288709164) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990851) (lf 141302814310504) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 1044926380263669798) (lf 3178789) (lf 3178789))) (node (node (lf 105015105872015) (lf 954873083104755784) (lf 105015105872015) (lf 105015105872015)) (node (lf 43435743043599) (lf 9298077849736501100602) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175145169) (lf 137448081276936) (lf 16175145169) (lf 16175145169)) (node (lf 3277139) (lf 1098989367538319434) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 13020446858) (lf 3424599) (lf 13020446858) (lf 13020446858)) (node (lf 1450033) (lf 1080973872671359048) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 8855419042361449857082) (lf 14027448523) (lf 14027448523)) (node (lf 7986913395) (lf 9076842994153359736840) (lf 7986913395) (lf 7986913395))) (node (node (lf 927828394321764490) (lf 734172510832263184) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16711622809) (lf 8855193839290336739344) (lf 16711622809) (lf 16711622809)) (node (lf 16577667287) (lf 882794047046451212) (lf 16577667287) (lf 16577667287)) (node (lf 136905775554777) (lf 891790796242845710) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 120409073885339) (lf 1080953531236483100) (lf 120409073885339) (lf 120409073885339)) (node (lf 499761) (lf 9371873816738053865500) (lf 499761) (lf 499761)) (node (lf 16980353229) (lf 11141128230) (lf 16980353229) (lf 16980353229)) (node (lf 17114816735) (lf 134150754304108) (lf 17114816735) (lf 17114816735))) (node (node (lf 1384489) (lf 900815593925050414) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 8855274919476792344620) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 1157560360539963508) (lf 16443547845) (lf 16443547845)) (node (lf 3162407) (lf 13556596778) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597722763) (lf 3309923) (lf 9597722763) (lf 9597722763)) (node (lf 11879686289) (lf 981897979403911246) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 8043735291414593568844) (lf 5436465169) (lf 5436465169)) (node (lf 66528305913909) (lf 9395535884) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114908697059469) (lf 981874338628845584) (lf 114908697059469) (lf 114908697059469)) (node (lf 1548349) (lf 9298239956233342550032) (lf 1548349) (lf 1548349)) (node (lf 8120901657) (lf 1157532865903755278) (lf 8120901657) (lf 8120901657)) (node (lf 68727732068443) (lf 127552879132686) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 14832345243) (lf 963859941058854942) (lf 14832345243) (lf 14832345243)) (node (lf 1450145) (lf 7527046293573482151976) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 141303753916458) (lf 14967070927) (lf 14967070927)) (node (lf 3318163) (lf 137447141097508) (lf 3318163) (lf 3318163))) (node (node (lf 101716168335497) (lf 918841538447507508) (lf 101716168335497) (lf 101716168335497)) (node (lf 58829979623499) (lf 9371873825534146887724) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905372803273) (lf 7231763262812585050120) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522869) (lf 1108013059601661994) (lf 3522869) (lf 3522869)))) (node (node (node (lf 112709673787531) (lf 3506545) (lf 112709673787531) (lf 112709673787531)) (node (lf 1499191) (lf 1080983768276009050) (lf 1499191) (lf 1499191)) (node (lf 16174948497) (lf 9298276025712291807322) (lf 16174948497) (lf 16174948497)) (node (lf 9150688575524852891828) (lf 891789696731267084) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12080873624) (lf 837759151089598488) (lf 12080873624) (lf 12080873624)) (node (lf 12685058205) (lf 6862900447727854010392) (lf 12685058205) (lf 12685058205)) (node (lf 12765696389844770185290) (lf 141300801421386) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 140204578660539) (lf 1125977980356362254) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14966579355) (lf 954870334661230632) (lf 14966579355) (lf 14966579355)) (node (lf 1026932878649893058) (lf 9371864816135868874792) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 729169) (lf 2105452) (lf 729169) (lf 729169)) (node (lf 3211535) (lf 1098987168514752548) (lf 3211535) (lf 3211535))) (node (node (lf 26941055131685) (lf 900819991971561526) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132458688581) (lf 9371756733043346669614) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056427) (lf 882780298319003656) (lf 2056427) (lf 2056427)) (node (lf 3178821) (lf 137452242026566) (lf 3178821) (lf 3178821)))) (node (node (node (lf 43433863553039) (lf 3375485) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655833) (lf 6862873421732043227152) (lf 3825655833) (lf 3825655833)) (node (lf 7852433477) (lf 9127075848) (lf 7852433477) (lf 7852433477)) (node (lf 140204444672183) (lf 891789699281633292) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1261056277933719577) (lf 734173611149213724) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8523341855) (lf 8855211860285916020764) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 108860308766756) (lf 6241869901) (lf 6241869901)) (node (lf 139105067245757) (lf 111061009776682) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 29140078370853) (lf 900827139401121836) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964805) (lf 6862999537914772619308) (lf 48933166964805) (lf 48933166964805)) (node (lf 1712289) (lf 1157552660871446598) (lf 1712289) (lf 1712289)) (node (lf 3375389) (lf 108862791794726) (lf 3375389) (lf 3375389))) (node (node (lf 103365905588364) (lf 954865386523361338) (lf 103365905588364) (lf 103365905588364)) (node (lf 121509793800333) (lf 9372026952319524274228) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114456239) (lf 891787497708011528) (lf 17114456239) (lf 17114456239)) (node (lf 3244363) (lf 891820485607211076) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 40134926016521) (lf 3318163) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703087) (lf 1144024267454660680) (lf 7583703087) (lf 7583703087)) (node (lf 122609439695047) (lf 9372062984415078187066) (lf 122609439695047) (lf 122609439695047)) (node (lf 974963) (lf 639588115719241740) (lf 974963) (lf 974963))) (node (node (lf 9346855575561) (lf 774708755769425936) (lf 9346855575561) (lf 9346855575561)) (node (lf 67624193450027) (lf 7600833256674315042832) (lf 67624193450027) (lf 67624193450027)) (node (lf 16577650887) (lf 76973061971980) (lf 16577650887) (lf 16577650887)) (node (lf 136905775325369) (lf 91268994875406) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 837756402579759242) (lf 756694358199435294) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 96718788214909369626001440) (lf 9371927859933582409756) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1826911) (lf 1157552658723962918) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 11140382756) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57727112241189) (lf 954858789453594670) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502109321) (lf 7600977387255553949740) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642281) (lf 693631317555904520) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326247) (lf 16509747242) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13624270987) (lf 3309929) (lf 13624270987) (lf 13624270987)) (node (lf 16174686353) (lf 1144027565989544014) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 9298140910026889052236) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028083) (lf 1044912086343516172) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 97316510998665) (lf 1144003925214478352) (lf 97316510998665) (lf 97316510998665)) (node (lf 8389107771) (lf 6346382606463792283672) (lf 8389107771) (lf 8389107771)) (node (lf 14564384921) (lf 1157560353694859278) (lf 14564384921) (lf 14564384921)) (node (lf 69827243696219) (lf 137448483930126) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 14832345229) (lf 1134996726899245086) (lf 14832345229) (lf 14832345229)) (node (lf 1614019) (lf 8043555127638289121320) (lf 1614019) (lf 1614019)) (node (lf 17114587351) (lf 17248583748) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 15570108452) (lf 3482023) (lf 3482023))) (node (node (lf 128105521160329) (lf 954870335466537012) (lf 128105521160329) (lf 128105521160329)) (node (lf 120410416455883) (lf 8043744281021662281772) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621449416) (lf 639585921125171208) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3359035) (lf 108864805060676) (lf 3359035) (lf 3359035)))) (node (node (node (lf 95118293082253) (lf 3211639) (lf 95118293082253) (lf 95118293082253)) (node (lf 1396180759832100919) (lf 1117024659922944112) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 712789) (lf 9372063014101892137072) (lf 712789) (lf 712789)) (node (lf 69827109511283) (lf 1125976880844193804) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 14228553884) (lf 918841536568459288) (lf 14228553884) (lf 14228553884)) (node (lf 16980091037) (lf 9372026936926361485336) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356811) (lf 141304022646906) (lf 138003676356811) (lf 138003676356811)) (node (lf 9298289549712696230074) (lf 108861986488356) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14966579343) (lf 1080956280485314600) (lf 14966579343) (lf 14966579343)) (node (lf 47834058006599) (lf 9150566937645734903848) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827033) (lf 17249026170) (lf 1827033) (lf 1827033)) (node (lf 3375377) (lf 127550597431332) (lf 3375377) (lf 3375377))) (node (node (lf 24741897609229) (lf 963870386754863158) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710733) (lf 9372080992216517935150) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930605) (lf 74774038741000) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293509) (lf 135253487173706) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1216014783430656015) (lf 3473789) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8120639541) (lf 6641530507245635469328) (lf 8120639541) (lf 8120639541)) (node (lf 14832804037) (lf 1157533965012746248) (lf 14832804037) (lf 14832804037)) (node (lf 1144050661371822262) (lf 9076842996352382992396) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1515673) (lf 810737553593761820) (lf 1515673) (lf 1515673)) (node (lf 17114325179) (lf 7527082315773431414812) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 7248052257) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345000124) (lf 13154598980) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1315079681447624741) (lf 954857689941966892) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57730333745223) (lf 8043591158634331406380) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925349) (lf 1157562556476244038) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 134151559610406) (lf 3490077) (lf 3490077))) (node (node (lf 34637770743847) (lf 1116994973108994106) (lf 34637770743847) (lf 34637770743847)) (node (lf 990906280989769868) (lf 9371873831031705026614) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139654084542638) (lf 107761266884616) (lf 139654084542638) (lf 139654084542638)) (node (lf 3391821) (lf 9076843027138708570180) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 92919001391241) (lf 3473761) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288670225) (lf 963882481382768716) (lf 3288670225) (lf 3288670225)) (node (lf 14966972615) (lf 9150503904843137646664) (lf 14966972615) (lf 14966972615)) (node (lf 16846348531) (lf 9076437672385918910476) (lf 16846348531) (lf 16846348531))) (node (node (lf 44531361898505) (lf 837759150552727568) (lf 44531361898505) (lf 44531361898505)) (node (lf 138001394393243) (lf 8043591143241168617488) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401673) (lf 1157562552583929868) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812360888) (lf 9529802766) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 981886983952621706) (lf 878300893987373086) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564833) (lf 9372080982320913285148) (lf 1564833) (lf 1564833)) (node (lf 6376087583) (lf 1318954) (lf 6376087583) (lf 6376087583)) (node (lf 1056889) (lf 1098969576328445988) (lf 1056889) (lf 1056889))) (node (node (lf 26940786647049) (lf 1116988376039227438) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769540) (lf 9150503889449974857772) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621361844068098088) (lf 7231754255613330292744) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3244331) (lf 1044943972181000234) (lf 3244331) (lf 3244331)))) (node (node (node (lf 42333143965709) (lf 3309933) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325524299813) (lf 1117009266760155220) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027448521) (lf 9372026969911710318676) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028021) (lf 1125976880844144652) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674566190327676371080) (lf 878288798956634136) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094009373) (lf 7526974227183351070744) (lf 4094009373) (lf 4094009373)) (node (lf 16711885001) (lf 17248239652) (lf 16711885001) (lf 16711885001)) (node (lf 114248065300118170422165562) (lf 8560181040999756775438) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1302559) (lf 810740302842593320) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 9371729708147047514152) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 13556596769) (lf 17114587295) (lf 17114587295)) (node (lf 3178761) (lf 16778215460) (lf 3178761) (lf 3178761))) (node (node (lf 1044936279962468488) (lf 1080962877555081268) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8634058124478226456770) (lf 9371909854331165917228) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1117024664621220008) (lf 10335879176) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3350935) (lf 134153572876356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 774704907479523466) (lf 3449251) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819292327) (lf 1135043456478969976) (lf 12819292327) (lf 12819292327)) (node (lf 7718264919) (lf 141300800765985) (lf 7718264919) (lf 7718264919)) (node (lf 66528440148023) (lf 127552744914956) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14429905055) (lf 963859940656201752) (lf 14429905055) (lf 14429905055)) (node (lf 4228341807) (lf 7600770212876601507868) (lf 4228341807) (lf 4228341807)) (node (lf 1126021967399051466) (lf 17247322148) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 68727732019293) (lf 137449289236516) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 270365) (lf 1144006675268616232) (lf 270365) (lf 270365)) (node (lf 179226167328839) (lf 9298275998224501112872) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810649) (lf 1157552660737228868) (lf 1810649) (lf 1810649)) (node (lf 3490065) (lf 137447141638180) (lf 3490065) (lf 3490065))) (node (node (lf 59926403964941) (lf 1135007172595253302) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 9371783757939645825076) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314407980) (lf 7231871349203642138632) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3227975) (lf 137454523727976) (lf 3227975) (lf 3227975)))) (node (node (node (lf 113809185431691) (lf 3383707) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416639145) (lf 6346391609265000529936) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 1157560353292206088) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 84671925092366) (lf 2039929) (lf 2039929))) (node (node (lf 14564139161) (lf 837759151358033948) (lf 14564139161) (lf 14564139161)) (node (lf 12819226783) (lf 7600896313666168111132) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 141303753916452) (lf 8389369885) (lf 8389369885)) (node (lf 69827243728991) (lf 1261676) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 161631296618535) (lf 981891932693938220) (lf 161631296618535) (lf 161631296618535)) (node (lf 99135754527527676485877768) (lf 7600878308063751618604) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990891) (lf 1157559258209747018) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 8560172046994641551398) (lf 3473695) (lf 3473695))) (node (node (lf 97318524477583) (lf 918844286085726280) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523139655) (lf 7600977394952135344186) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132188794928) (lf 9127690248) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3457359) (lf 1126008766681940038) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 92369178460297) (lf 3162467) (lf 92369178460297) (lf 92369178460297)) (node (lf 11879702697) (lf 1117004868713644108) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 9371927884122838220872) (lf 1712209) (lf 1712209)) (node (lf 68727329415253) (lf 10335911948) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 82209907429036952849072136) (lf 918841536031588368) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1126004373065261210) (lf 8043618164838932889616) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901717) (lf 9529729038) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 78072573673486) (lf 2056315) (lf 2056315))) (node (node (lf 1279072875734892573) (lf 900809546275553310) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1548449) (lf 9298239963929923944478) (lf 1548449) (lf 1548449)) (node (lf 8523604047) (lf 141300800765994) (lf 8523604047) (lf 8523604047)) (node (lf 2105593) (lf 111055640805412) (lf 2105593) (lf 2105593))) (node (node (lf 89464347826477860678582280) (lf 837768497676632116) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262142083443769480) (lf 7896134299634698403884) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789388489) (lf 9076428662987640897544) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375413) (lf 111057922768938) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1207006484530069517) (lf 3408241) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11363716799950966136868) (lf 1080981569252753494) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948557) (lf 9372026971011221946454) (lf 16174948557) (lf 16174948557)) (node (lf 134705544077493) (lf 747674511205515276) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12147990681) (lf 783715955561054232) (lf 12147990681) (lf 12147990681)) (node (lf 12685107373) (lf 6198817661073102192664) (lf 12685107373) (lf 12685107373)) (node (lf 6241869899) (lf 1261697) (lf 6241869899) (lf 6241869899)) (node (lf 140204713140411) (lf 1044913186124136462) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10551960982613844549646) (lf 900827139132686376) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 178126521466949) (lf 9371783751342576058408) (lf 178126521466949) (lf 178126521466949)) (node (lf 1056863) (lf 15570108449) (lf 1056863) (lf 1056863)) (node (lf 3178765) (lf 107759387836452) (lf 3178765) (lf 3178765))) (node (node (lf 1342130966160048171) (lf 1135014320561684532) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 8634058124478159274122) (lf 9298276000423524368428) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 1098962980601495560) (lf 7315742763) (lf 7315742763)) (node (lf 3473729) (lf 127556637229126) (lf 3473729) (lf 3473729)))) (node (node (node (lf 918828892453732493) (lf 3187075) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1107989974287311014) (lf 5756068777307456864272) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1522279352254513236) (lf 1157502079175065608) (lf 1522279352254513236) (lf 1522279352254513236)) (node (lf 13798732086666477846582) (lf 137448349712396) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 14362787998) (lf 1116982327987077144) (lf 14362787998) (lf 14362787998)) (node (lf 4228309023) (lf 9371702679952213475356) (lf 4228309023) (lf 4228309023)) (node (lf 1126020867820175514) (lf 2105380) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 114852675792889672658288700) (lf 91269800755238) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319069) (lf 878300894926897196) (lf 1319069) (lf 1319069)) (node (lf 117661167575234) (lf 7527055302971760164908) (lf 117661167575234) (lf 117661167575234)) (node (lf 1777873) (lf 1157560357318737988) (lf 1777873) (lf 1777873)) (node (lf 3424537) (lf 882796790993469478) (lf 3424537) (lf 3424537))) (node (node (lf 12617908397) (lf 900822190994817082) (lf 12617908397) (lf 12617908397)) (node (lf 121509793849541) (lf 9371864822732938641460) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175161551) (lf 747672312182259720) (lf 16175161551) (lf 16175161551)) (node (lf 3457353) (lf 135256305746036) (lf 3457353) (lf 3457353)))) (node (node (node (lf 96217938911371) (lf 3506559) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416622745) (lf 8043492064049366286352) (lf 12416622745) (lf 12416622745)) (node (lf 7986667591) (lf 141296639754252) (lf 7986667591) (lf 7986667591)) (node (lf 113643749955258445950812216) (lf 747675606019506190) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 102815008792731) (lf 927831143905607708) (lf 102815008792731) (lf 102815008792731)) (node (lf 516153) (lf 8043699236229295472668) (lf 516153) (lf 516153)) (node (lf 14832853149) (lf 141304022384676) (lf 14832853149) (lf 14832853149)) (node (lf 115457138711704186634616894) (lf 891820488694218820) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 819750800968704162) (lf 1144008874291871788) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 128106595147973) (lf 7600896322462261133356) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990819) (lf 1157562558757945448) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 9003056034351061729318) (lf 3195173) (lf 3195173))) (node (node (lf 12819226791) (lf 954873085252239432) (lf 12819226791) (lf 12819226791)) (node (lf 52232104534031) (lf 9371864826031473524794) (lf 52232104534031) (lf 52232104534031)) (node (lf 16175145137) (lf 8560172030501967134728) (lf 16175145137) (lf 16175145137)) (node (lf 3293523) (lf 1107996566927278154) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 1122313) (lf 3473751) (lf 1122313) (lf 1122313)) (node (lf 3288719405) (lf 1080973874818842696) (lf 3288719405) (lf 3288719405)) (node (lf 14027448519) (lf 9150566947541339553850) (lf 14027448519) (lf 14027448519)) (node (lf 8255348851) (lf 693632417335984140) (lf 8255348851) (lf 8255348851))) (node (node (lf 927837190414786698) (lf 734173610343907344) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 9150418326558640242840) (lf 6420241635954756255760) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804653068487) (lf 1157532865769537548) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775554745) (lf 1044913185855143950) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 102815008776331) (lf 1116982328255512604) (lf 102815008776331) (lf 102815008776331)) (node (lf 499745) (lf 8043735265026314502172) (lf 499745) (lf 499745)) (node (lf 14832738461) (lf 882796790993436705) (lf 14832738461) (lf 14832738461)) (node (lf 17114816703) (lf 137449289236588) (lf 17114816703) (lf 17114816703))) (node (node (lf 26940786663461) (lf 900827139535339566) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035269) (lf 7527172396562072010796) (lf 128107132035269) (lf 128107132035269)) (node (lf 134155989721284) (lf 1157562559563251828) (lf 134155989721284) (lf 134155989721284)) (node (lf 3211559) (lf 15570108458) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10403029131) (lf 3342691) (lf 10403029131) (lf 10403029131)) (node (lf 16174686381) (lf 1080977171206242382) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 9298113888429124780108) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 882782497342259212) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 97316511015049) (lf 1080953530431176720) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094124085) (lf 9372026932528314974224) (lf 4094124085) (lf 4094124085)) (node (lf 14564384981) (lf 1157552657113350158) (lf 14564384981) (lf 14564384981)) (node (lf 68727732068411) (lf 9530343438) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 103914386186381) (lf 981874339568369694) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105521) (lf 7600833269868454576168) (lf 2105521) (lf 2105521)) (node (lf 17114587355) (lf 141304022384682) (lf 17114587355) (lf 17114587355)) (node (lf 3350935) (lf 13153894436) (lf 3350935) (lf 3350935))) (node (node (lf 128105521160359) (lf 927840490224205876) (lf 128105521160359) (lf 128105521160359)) (node (lf 1486246156383649867) (lf 9150539918246993887276) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 136905372803241) (lf 7305550239107557474312) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359031) (lf 1126027458379579434) (lf 3359031) (lf 3359031)))) (node (node (node (lf 95118293049483) (lf 3539313) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424767508519) (lf 1117012565295038554) (lf 65424767508519) (lf 65424767508519)) (node (lf 8855378520966094717072) (lf 9372063002007264231514) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9298262528114529304756) (lf 909804095509184524) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14228357272) (lf 878304192119652376) (lf 14228357272) (lf 14228357272)) (node (lf 16980091061) (lf 7379409281792660979736) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139083) (lf 141302814687336) (lf 138003542139083) (lf 138003542139083)) (node (lf 9372081034555501134042) (lf 10335109156) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 105014032031887) (lf 963862690173468712) (lf 105014032031887) (lf 105014032031887)) (node (lf 1026937276696404162) (lf 8043708250025619996712) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 663585) (lf 17248977012) (lf 663585) (lf 663585)) (node (lf 3244303) (lf 111057922768932) (lf 3244303) (lf 3244303))) (node (node (lf 26941055131661) (lf 918834390481076278) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551710789) (lf 9371765740242601426990) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925323) (lf 891787497707962376) (lf 1925323) (lf 1925323)) (node (lf 3195205) (lf 127556905664586) (lf 3195205) (lf 3195205)))) (node (node (node (lf 43433863667727) (lf 3391869) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639543) (lf 5829873768000938803216) (lf 8120639543) (lf 8120639543)) (node (lf 12544308438262711230532) (lf 10805641224) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136905775308983) (lf 909804097791148044) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10330573028833030774792) (lf 756694358065217564) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325111) (lf 9371720694350722990108) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 141300532297764) (lf 8389369947) (lf 8389369947)) (node (lf 139104664395965) (lf 10335649834) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 160531650773029) (lf 918828892922937388) (lf 160531650773029) (lf 160531650773029)) (node (lf 57729259987013) (lf 7527082324569524437036) (lf 57729259987013) (lf 57729259987013)) (node (lf 9445732885817342951584) (lf 141300532609094) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391773) (lf 111061815083046) (lf 3391773) (lf 3391773))) (node (node (lf 1433647) (lf 963872585778118714) (lf 1433647) (lf 1433647)) (node (lf 990906280989769924) (lf 9372080995515052818484) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 139654084772046) (lf 909801896485928968) (lf 139654084772046) (lf 139654084772046)) (node (lf 3260747) (lf 9002920942854914785348) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 40134926082057) (lf 3375457) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703017) (lf 1144024269602144328) (lf 3288703017) (lf 3288703017)) (node (lf 13893198023) (lf 9372080998813587701818) (lf 13893198023) (lf 13893198023)) (node (lf 1007731) (lf 78074720927756) (lf 1007731) (lf 1007731))) (node (node (lf 26939175854093) (lf 783715955024183312) (lf 26939175854093) (lf 26939175854093)) (node (lf 11585104751533025091626) (lf 7895981161854204739600) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1108007568621101254) (lf 141296640294924) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 136905641238713) (lf 7453232281387094294542) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 981871590655615114) (lf 774708756708950046) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564861) (lf 9298239962830412316700) (lf 1564861) (lf 1564861)) (node (lf 6376087639) (lf 141298385125414) (lf 6376087639) (lf 6376087639)) (node (lf 2105473) (lf 882796790993436708) (lf 2105473) (lf 2105473))) (node (node (lf 26940786663433) (lf 963865988708352046) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595131529) (lf 7896125292435443646508) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 630578717038575624) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522857) (lf 16778215466) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13624369291) (lf 3178861) (lf 13624369291) (lf 13624369291)) (node (lf 8855234388183685070992) (lf 963886879429279828) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436416017) (lf 9372026965513663807564) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576213) (lf 76973061996556) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114908697043081) (lf 734172511369134104) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094074925) (lf 6420169582758764707864) (lf 4094074925) (lf 4094074925)) (node (lf 14564368585) (lf 1157562552718147598) (lf 14564368585) (lf 14564368585)) (node (lf 69827243696187) (lf 7305793436785970806798) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 14832607389) (lf 1144003926154002462) (lf 14832607389) (lf 14832607389)) (node (lf 1630403) (lf 8855211866882985787432) (lf 1630403) (lf 1630403)) (node (lf 14967038111) (lf 13288128545) (lf 14967038111) (lf 14967038111)) (node (lf 3514795) (lf 884772) (lf 3514795) (lf 3514795))) (node (node (lf 828759099802173576) (lf 963869287243235380) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 113813212455051) (lf 8855401020266358947884) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117024664621449384) (lf 9002650693891923230728) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3391803) (lf 111063828348996) (lf 3391803) (lf 3391803)))) (node (node (node (lf 112710479126669) (lf 3252619) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639143) (lf 1135039058432458864) (lf 12416639143) (lf 12416639143)) (node (lf 7718264917) (lf 9372081028500401651824) (lf 7718264917) (lf 7718264917)) (node (lf 66528440377431) (lf 107761535320076) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 12282224793) (lf 927831143637172248) (lf 12282224793) (lf 12282224793)) (node (lf 9298010295745849426076) (lf 9372062965723380514840) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 122610245001371) (lf 91262015537185) (lf 122610245001371) (lf 122610245001371)) (node (lf 9372076526007534436538) (lf 111061009776676) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 8191210140627843104910) (lf 1080971124227833896) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1468220762757857351) (lf 9371927866530652176424) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827025) (lf 891820483057057825) (lf 1827025) (lf 1827025)) (node (lf 3408145) (lf 1099005860212703268) (lf 3408145) (lf 3408145))) (node (node (lf 59926403964965) (lf 981884785264377910) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 9371765743541136310324) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 1107960283042971656) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342661) (lf 137452510462026) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1216014783430770703) (lf 3506557) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639529) (lf 6862891436130552741904) (lf 8120639529) (lf 8120639529)) (node (lf 16443482325) (lf 1044909887320236040) (lf 16443482325) (lf 16443482325)) (node (lf 1117028513516011702) (lf 1098955282677858316) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1777817) (lf 878300893853155356) (lf 1777817) (lf 1777817)) (node (lf 12819292335) (lf 7600869292068403839004) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 17247862820) (lf 6241820701) (lf 6241820701)) (node (lf 1153060609606779068) (lf 13288816710) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1368103) (lf 954870334929666092) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 9150395803058917769260) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990885) (lf 1157552661139882058) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 135251071254566) (lf 3359007) (lf 3359007))) (node (node (lf 25841409253391) (lf 1135009371618508858) (lf 25841409253391) (lf 25841409253391)) (node (lf 990904631520952460) (lf 9371927874227233570870) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139653681889454) (lf 108860778528776) (lf 139653681889454) (lf 139653681889454)) (node (lf 3457357) (lf 1098986069003436100) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 110511187435657) (lf 3490145) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703081) (lf 981896879892283468) (lf 7583703081) (lf 7583703081)) (node (lf 13893165199) (lf 9298077857433082495048) (lf 13893165199) (lf 13893165199)) (node (lf 137455464251635) (lf 84671790874636) (lf 137455464251635) (lf 137455464251635))) (node (node (lf 82208726765350394861289480) (lf 900809545336029200) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 138001528610971) (lf 8855247882485865283600) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901719) (lf 88520215789582) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302812229816) (lf 891790796242894862) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1286173) (lf 819744752982736926) (lf 1286173) (lf 1286173)) (node (lf 2105535) (lf 7527046288075924013086) (lf 2105535) (lf 2105535)) (node (lf 6376054863) (lf 2105386) (lf 6376054863) (lf 6376054863)) (node (lf 1056881) (lf 344100) (lf 1056881) (lf 1056881))) (node (node (lf 57727649128485) (lf 1135002774548742190) (lf 57727649128485) (lf 57727649128485)) (node (lf 7969930299079227113608) (lf 9298077842039919706156) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621357445551554600) (lf 7305541231908302716936) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3309867) (lf 108858899480618) (lf 3309867) (lf 3309867)))) (node (node (node (lf 42334217707533) (lf 3342701) (lf 42334217707533) (lf 42334217707533)) (node (lf 1387141674337476644) (lf 1135023665269669972) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 16174948559) (lf 9372081013107238862932) (lf 16174948559) (lf 16174948559)) (node (lf 136905641074869) (lf 91268860657676) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252850316) (lf 756694357796782104) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107757) (lf 7600761203478323494936) (lf 8389107757) (lf 8389107757)) (node (lf 14564270233) (lf 17248239658) (lf 14564270233) (lf 14564270233)) (node (lf 140204713140467) (lf 891790798793261070) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1288063580436160526) (lf 819747502097350696) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 1459212463857270853) (lf 9371756729744811786280) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778333) (lf 13557309514) (lf 778333) (lf 778333)) (node (lf 3211529) (lf 891820483057057828) (lf 3211529) (lf 3211529))) (node (node (lf 1044936280432255112) (lf 1080971125033140276) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 8043708269824413548682) (lf 9371927868729675431980) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925227) (lf 891797397742075912) (lf 1925227) (lf 1925227)) (node (lf 3375425) (lf 135253084520516) (lf 3375425) (lf 3375425)))) (node (node (node (lf 918820095555379338) (lf 3473785) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135802505322663) (lf 1144050655733727352) (lf 135802505322663) (lf 135802505322663)) (node (lf 745559) (lf 141302814277665) (lf 745559) (lf 745559)) (node (lf 65428660084791) (lf 9396125708) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12215107736) (lf 981874339165716504) (lf 12215107736) (lf 12215107736)) (node (lf 4228341791) (lf 7527028272577902870556) (lf 4228341791) (lf 4228341791)) (node (lf 999920078253801626) (lf 294945) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 68727732019261) (lf 91269800214566) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 270361) (lf 1144021519011135528) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 9372062974519473537064) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810641) (lf 107759387836449) (lf 1810641) (lf 1810641)) (node (lf 3522833) (lf 1108019656671526948) (lf 3522833) (lf 3522833))) (node (node (lf 33538124849165) (lf 1135014320695902262) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114897932) (lf 8855337974269622157364) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429734148749316948012) (lf 7305658325498614562824) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3260743) (lf 16375513196) (lf 3260743) (lf 3260743)))) (node (node (node (lf 96217938927759) (lf 3408255) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639129) (lf 6641539514444890226704) (lf 12416639129) (lf 12416639129)) (node (lf 7986683991) (lf 141297580081164) (lf 7986683991) (lf 7986683991)) (node (lf 66528440393833) (lf 84671925141518) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416393353) (lf 878304192388087836) (lf 12416393353) (lf 12416393353)) (node (lf 17114325167) (lf 8043618171436002656284) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 137447141048353) (lf 14832853205) (lf 14832853205)) (node (lf 69827243728959) (lf 16375824500) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 161631833489447) (lf 1080958479508570156) (lf 161631833489447) (lf 161631833489447)) (node (lf 99135754527527676485861384) (lf 7896026213243641315372) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925315) (lf 1157560357721391178) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 882796793678037030) (lf 3490079) (lf 3490079))) (node (node (lf 11879702695) (lf 918844288233209928) (lf 11879702695) (lf 11879702695)) (node (lf 44535523139599) (lf 8043699252721969889338) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577380161131920359472) (lf 134149546344456) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3539279) (lf 1044946171472969802) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 109961364504713) (lf 3195235) (lf 109961364504713) (lf 109961364504713)) (node (lf 11879702673) (lf 1135019267223158860) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 9298239987019668127816) (lf 5436465229) (lf 5436465229)) (node (lf 64329148440629) (lf 84671791464460) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 82209907429036952849055752) (lf 927831143100301328) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1126004373065261210) (lf 8043699229632225706000) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973385241) (lf 10805690382) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979507) (lf 107761669537806) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 10478164998020239958028) (lf 918823944785068062) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105533) (lf 9372026940224896368670) (lf 2105533) (lf 2105533)) (node (lf 6375989279) (lf 141302814277674) (lf 6375989279) (lf 6375989279)) (node (lf 2105585) (lf 127550328487972) (lf 2105585) (lf 2105585))) (node (node (lf 89464347826477860678565896) (lf 900818892459933748) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560262142083443753096) (lf 8043708252224643252268) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899593) (lf 639585916293333000) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391797) (lf 1126010965704917034) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1207006484530167821) (lf 3441009) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16443187381) (lf 1117010366271782998) (lf 16443187381) (lf 16443187381)) (node (lf 14027432081) (lf 9372081014206750490710) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618513108) (lf 9076545758776975998988) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14295474329) (lf 878297595049787416) (lf 14295474329) (lf 14295474329)) (node (lf 12685107357) (lf 6346391613663047041048) (lf 12685107357) (lf 12685107357)) (node (lf 6376087627) (lf 2105498) (lf 6376087627) (lf 6376087627)) (node (lf 139105067032763) (lf 9003056021156922195982) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10551960982613844549646) (lf 918826693899681832) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 117111747322053) (lf 9371846801737359360040) (lf 117111747322053) (lf 117111747322053)) (node (lf 778273) (lf 15570313320) (lf 778273) (lf 778273)) (node (lf 3244301) (lf 1098986069003108388) (lf 3244301) (lf 3244301))) (node (node (lf 1342130966965354539) (lf 1144013272338382900) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1679437) (lf 9372062976718496792620) (lf 1679437) (lf 1679437)) (node (lf 8255266891) (lf 747672307484622856) (lf 8255266891) (lf 8255266891)) (node (lf 3506497) (lf 13288439878) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 5829855753602429288464) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 639585916092006408) (lf 1744981) (lf 1744981)) (node (lf 13798705064518622036022) (lf 882782500026875916) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 1253401) (lf 1134996726496591896) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 6862963500321660567580) (lf 8523341879) (lf 8523341879)) (node (lf 1126021967331803290) (lf 107756703219745) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 114852675792889672121417788) (lf 1125991176643493926) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319065) (lf 819749701120606252) (lf 1319065) (lf 1319065)) (node (lf 117661570228418) (lf 7600842279266732589100) (lf 117661570228418) (lf 117661570228418)) (node (lf 2105561) (lf 1157562556342026308) (lf 2105561) (lf 2105561)) (node (lf 3473689) (lf 891803990382428198) (lf 3473689) (lf 3473689))) (node (node (lf 11812577420) (lf 900827140340645946) (lf 11812577420) (lf 11812577420)) (node (lf 112713566560397) (lf 8043708256622689763380) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734799) (lf 9002758780282980319240) (lf 17114734799) (lf 17114734799)) (node (lf 3539273) (lf 137455329034356) (lf 3539273) (lf 3539273)))) (node (node (node (lf 113810124955787) (lf 3539327) (lf 113810124955787) (lf 113810124955787)) (node (lf 16711622837) (lf 9297870661063897497616) (lf 16711622837) (lf 16711622837)) (node (lf 65427317907527) (lf 9395511308) (lf 65427317907527) (lf 65427317907527)) (node (lf 113643749955258445145505848) (lf 78068144439310) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120407194837147) (lf 954852741669879836) (lf 120407194837147) (lf 120407194837147)) (node (lf 516145) (lf 9298077833243826683932) (lf 516145) (lf 516145)) (node (lf 14832804045) (lf 91270269976614) (lf 14832804045) (lf 14832804045)) (node (lf 14093889002893577273406) (lf 909834887203733572) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 95668787273890) (lf 1144021519279570988) (lf 95668787273890) (lf 95668787273890)) (node (lf 110514274869385) (lf 7822257251347178405932) (lf 110514274869385) (lf 110514274869385)) (node (lf 1089999767986520226) (lf 141303619682412) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3227941) (lf 9076843010646034153510) (lf 3227941) (lf 3227941))) (node (node (lf 11745419407) (lf 963880282359513160) (lf 11745419407) (lf 11745419407)) (node (lf 12322848423588720623630) (lf 8043744288718243676218) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16174948529) (lf 8560181037701221892104) (lf 16174948529) (lf 16174948529)) (node (lf 3391829) (lf 1126010965705195594) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p34951 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cfe38f8719167e30828bed179101d45ee050841aa2471564194831f2246031a409c75d10aa204a396c72d0ea545e643a876ea2ef01d400247338a92203c399876f027545d60758ad0a26303a4898811ea2e7217c4265171848a19828b7c56306520c9c1ad801f008201d405b516d8e3a1c648b650ed804e43b28b6c48d0cd545ae247825d22d303ac06d5167985e44b45dd8d44a24f0cb4893514d98da0dcc8a651519ace11f46c04bf18abe158c1cb871f0e3a2fc25ddc71f0e361c645dd9151189d458e38d871922c6172c2e79165a25a2f028b1c71f0e361c64627912d177545862c88b52a2bf0c9c19181b6a2bb35741e38d76967f163459f515b801a31c28acc71d0e361c646288655187d455e38e871b22ab19048a9c0c30c7d45462e78bc0a29f1c6c38c871f189e158c1948327063e02ec0f28aa9178200dc2e78c8e97771c7c38c8bbaa29b0da46b24bbb8b9617445dd4c2f8e3e1c6c38c8c2f186235142e6912d1731452e38f871d0ac6157c1cb85aca24f11c489351498ec203923cfc623056608ec340879f10d221428a3c38f0689451619e9109a21205a28a1c71f0e3a06a42d751418e321c6c618871f185e0c9c18f81e517321734677513f8e621d5a89ed0210ad540762b582892039429e0aa90a6a27708f485a875aa273129407451378ac60ca41938019017540462b59011074d44d619c9133a212059a898c76710d21d6a897c72d108144b6193831f03b944ae38f871d0b5e006c2d64c6d98da31ac1b38c70a253215c324c8430fb9190e324856f0c851e3e398878e97e316042d649db8e321c7c5f8871b17e6276c5f585cb1a89449e2c2834893b7276c6a25125805200124edc71b0e322fcc38f8bf10b9a2de44ec89db064e0c7c02581e0a24704cc890c02f0009447e04f911d8ea21cac3ae80e68097012c002511b86a6446619d9117a06a1f4288ac219086217e2889c86910cd444680a81bea21f0cf4886c7cf0f0605aa885d07b02ed44263c087cd901a1f32883c4710c7d441619c87c58ad61f14881c85d103933be6908c8f039a33ba880c5c50d9530ae38f871d1856172c62050ff8056045287ec0250242050408750d18e3e1c7438c90d10bcd43ee8748cc8a1f30f240e6808d151541ae0ba80110f0a1cd642e87348f1b1e348358352a1ef00ac00245318e3214c42b350f585d6041c0a750f38b4e1a6a866d0c9219943c642987baa1df0cbc1af50df8876437a85ed0bd023d43162a88719218943b618b8551029d04060808004a1d7160c1a450e9804e016285dc5492176119a873c5490dfa42c440750db82ba13f486d50e5a16e1c02871c15d057e0b9c195500986420c4480450e18436078286fc33f072d43760138004a1b714942b346018e3e11043004c85990a321c19550d98e3e180286bc4f709f20d2286ac3ad0835434e3dc830ca02715ac80981bca1a315d433550cf875a0fb2866c183035d432e1968346a16f42dc18650c982c606ba863c32f0009431620d85c70bd1430e0138054a18318543354acf8e221c5456750bf8e62206a5abc7110e2a2d5a429c72b10a542f62a4876710d2204211bc2d3046d42ee40887ff90d21ffa40bc72f102e152285cc54d083542de3db90b190ea21ca11bc2a704c20c348588236a16b21a43cf50b3847a0c34858c79f10d21ee2857c4b50d3142b62c18346a157127423350a98b561a6a67cccf919fa0caa853c11f047a1da43d0c8550f41429630a857ea1470b0c12150a18586088c195509f88760cfc1cf509d8eda0c3439787be9a03345c68a832a99ff33fc680832aa1370b9c14c5099874e410e82181be8e8b1d1442f87e2a0a715ac8298174a12f01bc3a387d48f1301bc3c48747909e1d1a84ac7030ce51eb643a87aca12717142bf4359865e0d62380c7110a3a1c02848c7110e01423e4348766a11b1c5c2fb908b861a210442187bca1131c4c38b85d490c3213c430480390ea200a3f8c8750fe1421e3c8882f90ba20ba842d0430751420e303856aa0cb41941a847d9901a1f6280ec8210e471c8c80e508183ce070283fc1ef038141f60ba816920f741343c2479981d6031a393c7270f3141e63cc83390e4e1f3a83bc3ab20eb410c0e050738c1a3522838d03d06a141be393878ca0db1e341aa906b8e4e1f6a834c85f0e89417e1fd905ea0cf1c7c38e85ad0b5e0d840c2835102ea41963ec880d0f15418e1b08367068a3572830c6130c7d417e2dd9047a08e15aa3f2c84f0fc91e0e3938782a0bb073c82dc16b20b341343c847fd901a1ff282bc56b10461fee41c87faa0ab15ac829c78710be207a828c18d02d1413e1e6904aa09b21743bd473d90ba1cf2825c5bb0e431c841d45011a0221f92824c025010d411e4128725075540964109024a08b0f1c1d49037a06e0ce2821c7970e4b20343f447218fd215ac392882482e71c843c38172a0830eac81fc355207b407c3f1503b878e40e61d4833d206f1f8481ac85d0f8940ce01290318142021a817c24502f140b63c987210f0e05d2815c5790aee40a60128004a04f0f1c19e50258c0a15aa811d00f0381408640f901f90be1f4a80ec795037d406e2b59013038140664278794a02f20842b550158ad6404e3ca9011909e2082807c793201b217c3c3500b8c12351a804c1630405401e21682170b1e17da802c3570729) (ReplayFast.packedGroup 6 0x16d40d4877881cf1c6c38c871d18a21c3c1388c230942001c0ab80e70ec2206442c867f0c96023c21687630f861f7c1ba881b0abe15441bb854908fe123c61f4377811e1c6c38c8c23085a001c38e8c510942055c13880e70ec61f0c3ef837701be296452d83290ac60c9c00f8005016e01140148c31078a35ba3bcc01f000a158c1938329016e1c7c38c8551062e00a43b7c41b040617b23b6c845076320643aa43af843210c404d434782ae039a08dc0450009012e38d871914b2296c2b1855922ce012c2b6856f0b0a1de489283e680970d1c3b6914300960ebc2af855106460c5c08d861122d5046e3b685890e361c6452d86190096459c1d8908b22be00c452c85590aa200148ab8029008a2c5426b8aa9023631223b6c71b0e32012c1d883af0e3a314404785630abe0e54611858b1a810ec602583af22ce1c6c38c8a5914b61c742af85590aa20ec21a3c04b075e1c6c38c8a5b0ac6157c3b6839d184631b423883468edb012c1d787190e36459c52c8a5b0e3a157c2ac855117e20ec62388c370c7e184c308848f187e0ec42248c48876313541d880048097012c5a947538e361c6452c8a5b0009012e8b3871b0e32296452d804a8e9b184417dc5810afd04f60ac80630a3e026c3a6875310ea210c3b7876b027a0bec08c411b811e10c410c81590e1e13a408d876d14e72064433c8450bed1cae0318b208e53023c38d87190ac6157c1938323036e0e745ac915b18450ebe8b383af00621864197871b0e32457c8c38029009201143948bc114e6219c3958d1f15bb073c6754a73a2ce1c7c38e85630ab216042d6837d07cd219e6bd872b8e361c6438e8c5122ce023c2b18559064e0c8c2c6858b16b2308c0db837f07cd1ca630c808f0e3a1c64387832706461cac5898ae714e6084c15b85cd02b210c461088670e521d3c41e809f222a001c2c4858d036e2b72395d1670c32023c38e87190e1e158c2ac815509ea0ae408f914d0ed2173439583e7177e2004199847121562eaa8c3d187218d453627a914d189a1b828c3c08f0e361c6452c897d0b9a35128afc08f0e361c6438780270242001452c890b12fa05542e68c5c875f0cbc38e871b075e459c845858508e218fc2be8004959b2b346175141865e0dfc1a2508b8ac615641f84c7782ae09c425280e5230e1a0262ec4f505721b8408e8c4d90de30f640c876c963f18442bf47798ac615643bc857e94a716142bf47798b0a0fc21d7c3af005a294a398c7310ef10ece016832f0ac61564194832707da30bc5888bbb017601d46b98c8f06b60f241bf8d58875f156418f8329163e04cc2b18327016e2d4c5298b11075e0ecc59f4b11985e2eec5884c218e361c6458a870f0ab2154437086db09ce1a7426d8b0c97cb422c2fc4b53864e0c7c0f04b3f8e3e1c642f34b1f805e294a588c719064e0c7c64781e115272c44539803915252c4601a803715cd294e2b1855907da459a047c31f231e156419487190e3e023c5889167026629445298563000a00bc1f64acd9776323a553ccc5079a31da4edc06319511ee618f832703b630bc5dd8cee8ecf158c2ac8327063e00bc0f083ed177630ba047c08f0e521d9c38c871f0e36313c15c84f5012b055408e4093857213d4048c155023d023e38c871f02aa1c74626875b011e2b34252827101c9023e8c787190e3e158c1948327011e2a9c07580ba811f1c6438e871f189a023c61e849710221dc438d8c4f09ea05548c7870f01260bf413389db019e03ac58f851b0a9204fc04a809118b9024e42887190e3e1c74626808f187a125c40887710e36313c27a8155231e1c3c8c480eb0cfa19544ed80cf163e146c2a491410272025462e408f8e321c7c0478be510a21ee438d8c4f057205548c7871d189a1c3c2b18329064e03440698b1f13b6099c16e830d231203ac06080bb186a2a9c24e82150d022d4c2c4915e811f1ee43b8875b0e361c6438f8c4f057205548c7871d189a1c3c2b18329064e09b48ca8acd167e14e424b8c3d01a2034c58f89db05ba0c3409f805f016e2a9c049871f0e320bfc047813f01a22c7a049c7190e3e1c746268b3f0942308424b8c3d0a721d6c8ca8acd04da1ee43b8871b189e0ae40aa918f0e1e03440698b1f13b60b74186813f042a024c5a9801b18b9450640887710e361c6438f8c4f09ea05548c7871d189a1c3c2b18329064e19544ed80cf163e146c2a4813900be024405b8aa6967f1c6438e871f189a09b438d8c4f0c461c3c42886810eb6465456691970b121c6438e871f189a08c408b918f0ac60ca4193832301d602ec5538035228246640db8b3ea333158c2af839f067e03328cbc5890e321c7438f8c4d04da1c6c6278623057213d48c783270646429c0758c5d036e066c5a9519584da055425280e4a263055c89847bb861a039c3dd919390aa1d728c8c56306520c9c03d80b8a1db0014194802521d9463e38f871914a2294c0028027197d46362c185aca1e343c418650c58e3e1c642b190c50bd9462e0ab911ea2931d7442a87508e5f055c42c872f2291462638d87190e3e313c38e8c4d0c42188c61a80c117c91e9e43a87a6a30f21648c2c8190ec1460e10685f8a30300b4002515b8b1e456a8bfc71f0e3207fc2f4516184b619b28a6c2b9023d31b68a68c6d1aa20dbc6aa4b3f8e3e1c6459f858b22c1)) (q (ReplayFast.packedGroup 6 0x164460f4aa98c163522553c6b30d56011a357c6af0d4e011a539c3bf0e41296e38d8c2f17f61a845fb49db878e3302433c5c321311f761d087dc90830d9c19c4813a10a07023efcb7b0d662e423eecaa719911ee664a83cd1b051de66168c290b9a2e423b3c56b20420d4231ccc17170e1734609462f8c5e18e42bf4763844a02da3b0c52d091d0e6e222822d01710e661cc855d07351d7616686ee8eaf10cc86a4755887613e42b345f78e2e17da3a9c443016d1cae10685f48dc318ec28086ec8a8b0ae436f45418b06451a216c4a90a5610d42b343d7866a109c1eb43c58a9245f409f411d82aa0aac08e411f82b200d4279811e876f055415a8033023d0ece38984ed0c4e1b82194c271094a152440980e4809700a41db40478096011c0128752809715642b1804b06520fa4023802d0ea50d0e30a86c88653011c38d871914b2296c1948559064e0c7c61881e117822b3401c8b1521ee04ca025c7190e361564023875300560c7c19480250266158c1938a5b009600b41a180bb0ac61564193831f03c20fb4588437783da42321a1c583071e0fb41a2404b8ea6012c023805f0e361c6438e8c51011e0ca42b1855f0ab20c7c012802b02662c540aa8d410b1616346118b59073a0064003837700362aa4568843104e2129488e809c81d30fb41a1404b808e1c6c38c8a5914b60ca42ac8327063e40a4002802b026607841d940478e361c6438e8c51011e0c9c191804701d2012c0f28ca70b1616346118b5906fe06da0f2c71f0e3a0df48c6419fa2660cea025c0e9194a012c1e28caa81d3011c38d871914b2296c38e83290ac615441938317085a03a41c280b91552067c0f2814f01a2033c5f9867122b231d404690dd19250796023842d01d20e1419487190e36158c19380b915520c5c5908061179a080c38d8719164210b40238563064e0ca4074838501722aa40318c3306ae0df4191855f01ba01845e6804b0ab20c7c0bd824316b22f9c23987190e36012c38e8c51186e1894679816522c9067e38d87190e3a314456884a504e2011c21680e9070a023c2b18327065202e45548431043205642c4870f01ca29cc3b040e9885a1c6c38c871d18a2023c6a0858d16b2023c1938323036e011c1bf87190e36006455483770a82001c38e8c5100362b4425282712316067c387815901d207943b0442d808e0d2c38d87190e3a31440478c23085a162c250872b06ea1f74421875f0a8a315c3aa8ad104e203a23aac7190e36023c38e8c511846162c395854501d631c22a2c71d0e3e011c2d685830e361c6452d804b14b2157c2ac854508e603ac063916f00091cae38d87191846011c025871d18a2296c047871f0652158c2af8559064e0c8c00380b91552056410c808d001600345688b59036e0d742d680d101a615b42b7858316422fcc239826705ba30dc3958c8708ca3242395c08f0e361c6438e8c510b1610b452c8a5b0ab2154418f831721ba001489680291782135c363908d053e0aa46074729a1ba331a2dac46506751516635804b18e60f1638d87190abe15642398465186d079640c88450be9067e018871b0e32296452d85630ab207941f88b15006a30c209ec26f033d039e075801c808f04f438c871b0ac60c9c19480e701722aa438f871d0e52160c2d6871f0e321c6c2b183270652039c05c8aa90e5204f42c1871d078a16bc2c48047011e10c410c8c510e1e157c2a8831f218a17dc0bd81db10822fcc5e0884304ce1ee442b90df186e127433f864b091e45621e2c13d0e321c6c2b183270652039c05c8aa90e52160c38f871d064606bc2d7413d808e039c2b1871b0e3215641f8914f1861011e38d871914b2296c02390ed1641011e38d871914b2296c892871b0e32011c58a8031011e158c193832901ce02e455484310432154420d813d1865046e3ab87c30fbd011e38d871914b2296c08d8b21008e001208dc71b0e32296452d90ec808f1c6438d8563064e0ca407380b91552023c2a88029008e012420d8bc1186230cc2e789da81cf1c6c38c871d18a2023c00380e70b1616346118b5906ee006c00c8ad11552055c13884a50862046c88f41e58652156418f81330ece001208dc031011e1c6438d871d18a2039c2c58c230b1a2d6400c8aa90862006c56884a504e2055c2b1855f0b120e541bb800714b2296c19485590aa20c7c074875d10aa1d4404e811b000a031c8918133083603ec3958c32823700c438d8719064e0c7c19f81e481cf039c1bb83c5071e150438c871b02362aa40ac80070a8a20643aa809f00621c6c38c85630ab20c9c18f83f103cb0794618803717811516073854106ee023c38788668237039c003871b0e321c7462883290ac60c9c05b8019002e2d64568826f0e321c6c08d8c310e3a3144252803114b2296c002804100862c545e084f30b69046e38d871914b2296c08d4541800e1c6c38c871d18a2023c1948563064e15142a0843108522aa461880b70032005c028804f00622d645688bc1162a09bc2dac2b522610f160738377011e1c6c38c870f0652158c2af8551064e0e541e285f70862108c2148aa9186630c405b83df08350f16003871b0e32210442191750ebe315c38d87190e3a3144138913886ef023c38d8719042e08645ac80191551039e38d871922ea1c6c38c871d14b2296c38f80df01ce) (ReplayFast.packedGroup 6 0x42aa8b3c19b02cd4596796915f839e405c80c81bd03ce31d48269158a2b70f1c19e8449075145660bf818502cd455e3a08796a29f07fc0bf514d86b60d8419c514b837a0e9c2eb81e70f0d451e16586f0a273060c0c081e7030a06f4899d05902cd44c630986e30d99448e0de85d703ce17c42f5511983fe2d4a88ac7810f2e437a87ac27d065543ce1e39037074d43ae3e488290bb1438639390df82ce435e0de90bf830a42be0f3817ea15b009c854c32d0009294e196861314a5429e33b8ae722e6197a850c6d10be2174a820c1d5079a17620cbc1971e1940f61f983a6a00f0fec1a9903d074d31de1d3836118bb0efc1a24b51804e04840894875865e4372434c37f003d1ece1e683a6832f3dac34e81cf0f66405c63a9019105241340de81bf21123da46818c0105b6098415382910f5a44740cb81668f67073c573856b202e45cc3929019105206f40df81e705121ecc33086f310bf1714365885d8bde12ec5a847b388fa3d9423d847708ea073c80b9019037a06fc16a8829211215ac3928c010d3a0a9c68190ef07e60eac1d384bd07860a443d9854890ab0fec1aa484f82420332425c155217903a619680e88653055c194484982aa4532421c2b1214d1e7e389879e9073055462e472b8e2e1caa419c71518ed0f5e27583d68a8b1c4c2a248198e2e460a406c71d21e51f0e13d90a08f6b1c7485446818e2a1a0233fc7150cfd04660aa81188dfb1c4437e46ff8e221bfa37cc7110df11bee38886fa812f056404b409982b2026233ec7150cf91b6e38986da813f056404f409b82b2026a2f9c7170be517e638b85f881c7055c07140e582ae0392070c15701c11b7638986dc8db31c4c36c46df8e261b7a2fac7170be91ece3e187b28f4b1f0c3d2479b8f861e6a3bbc8190eed1d0e3da87428e771ed439d4741901a1d0239cc80d0e711fd642187f48fdf210c3f7480590aa2012400c85510011ea642a87a8901721a440547ed90d21fb23d7c8690f5d202643a8808905720e44254829909e20ca39fc84f0e7d209642f882a8e6f217c39b481b90ba212240ac85d105115ae412856a8a93206c2a44811902a1522407c8110a911efe4078548861b1efc18647bd8f7a0c3269fc32d205104e60a981388277054c09d413782a604da04ec159013904fe0a9813e9893172462447578a4a1d5a370c71b0dc134f638e90ae8ebb1c6c3ae476382c21d8a3a9c1610ea5012e198804a96270af487043b385660eca1d7c159075d0476274811c90e71c5c88a4821865a43aa40fc32d21ad207625790de8fd3056c87a47d3865a42b205dc161017502d60b080b48167058405940b982c202e21a2c32d068902de0b080b68267057409943b986620ee21a4c32d06911f062e183a88f2b1c5c8034341865a0d021aec32f06b90d6e197835a876b0cc41da43bd86620ef20bfc16302fd0eee19883ba8de31c6c378469b8e3a1a6a0c0c1630301060e0b1818282fb058c0be46998e3a1a6234bc71d0d2d1a5638e86948d271c74349414f82b6053a386c7190e191bbe38d86ee8ddb1c6c37646eb8e361baa374c71b0dd10e6e0b0839a8a830cb42a047878be20fcc2f5477b861a152485f87c083d307a47e38f2b0ef63f220f4c1e91fa23cbc0c690530ad6207c42f87870fa607bc7538177048a410477a83f3082e1ac45688fbe8ef706340e78c8683d307a43bd81cf20251dee66b8cdb0ad620844278795037a07040e481d31626092412387b683d31fa40e7856b103e208440e885f109e21743c387950ef606fc0f4884d82e2059a0f4c1cf03da07a483281771a7a34fc0c4816b054e1ede18682910f5a1eda3f4c1ef03da07a40f38f2d1d0215ac412880d0fd244648918ec9109a09140a086b116a6035c256852b082e123a426c56b1042213c3ca881f10be21342e28cdb19ae198432f867b0cee21cc3098f30a2470eac1f9911f96a63b22439c6f3097612fc36786ff051221cc0df887503a644763db830ca23311d423e835f1e51440e18687c30f8143b60a08084a1ab009405080588d97171436586d10baa42ae2f885e8a133422c1afc32f06bd422e6288ecca10b2d4c766435f882e0d7a841c41716a541960c68176a0ab16fc2e085b91f3941068298ef503ce07bc7538b5380562d4a810c60d0c1e3f826a4c5bf08fa130c8204cf3878e0ce2675d1432295330680f877c990f2ffc0b34c75903a15aa639d11706a531c681e83aa98d744641a84c57a22e0ce21a1c71b0e320d0a628c14121fd312638d871909a618543634c3f8e3a1c64336866b1643091423a8b208e971ed43a547898f1205e23a4c80d0e9130ee68d8d1f06ce3462403c7f51086201a61cc19302ed218e41c8862986f134c65f4c3198623492619c4d30d8d30c623e8d1a98470d54610d01f0f25303e0e781be98070f1c8254c0182d62ffe2b591030ef52fee2618cc497ef1c7c38d808f18861a8c6024bf3a0ca05e258ac71b0e322c545538c030d4230025f8c7c506792c5638d8719162a2ffa5f3c821210505b60c6816c979b0fcc0f385ec959b1c7c38e871b15992f063ec83548d63050406e46a98d521ac40234823904615aa5dfd05502ed2d6635186a120ed2d4e0a0808896a30fcc1d54b21a0da05e258acc390d4630ea589d05502f1209e413856a95cf207c2b54ad188ea0d52566cc4b16a2))) (q (q (ReplayFast.packedGroup 6 0x91c14887ad19e6338466f911c87fb2b9c8b9900d20d212fc0bc83fd0492091c14887b10f5e1ddc43b813b0dfe01a432d81590e2a434a6a7c477192e074c317847d08ea15ac80b8725203207041448e111a9e3abe79b8e85078e0ea425d908a9c2311f423a869d097e0fcc8778f2890bf1ddc18644778b8a18bc64b81d508ee074c0e4885f0d3a339242fc62f03de079c7578ce310bd11de0f781e708ea11f46a78e291e6e3a1401291a708ee0fcc8188dc6992f18bc708901303de079c23e8ae7203e325a708c62f2026079c0f78e111d5f3cdc74291a707e64212708c1ef03ce17142b590170e4a4064414914b078e3a0c8418eca9a9f43bc671c3f3082e469c74146cb832e0d043658ce28de70d846a746cb83a6072437986cb0c5e1a746728f289a9f117c3e94ce595ce405c80f900d20320d541f983fb10be079c0bc81c10492091c66d8cd70f6d338e0cb83410de61b2c3178ce28cbb407c8b9865d06a9338e5739017203e40640de81e703de3ca464bc35507e6217e88f8e808de718bc34e837d03ca341c1ad852b07e6101c20b86f303de40540e081bd03a612fe573856b20d24034392806f02f20eac16e84bf109b0a4409d87770f611bce64b919e8d9718bc330c4751a0e11f4794447b83de05e223bc47d19c6339423d847708ea2b9c2b59017201a1c9480c88290cc207240e986cb08ae1f02365c3cb07861b2c0bc817703da06443bd46cb8492091c3bd466199c633940df81bd22960a240f783cb07863a143df87f108020eac25d90988c5f073c573856b202e31d48b987cd0e4a4064414904d037e06f4144862f03ce217c379884d0cc118be2e281cf22960f0c1e581bd03de06fc144908908ea11f423b847b22b61b2c3178eaf1a9e1efc3f88401075612ec6288efc8c5f11d431746cb8b8a073c8a583bf0b060d1468381cf037a07bc0f381bf051217141c583870d962cfc89185ef0bd60f3438285f10baa1b447b9857d0d82384477751658fea2042708cc51215a38427b9c5830d9a207c8b285668d970e1c14481cf07420fcc1d584bb0d961c1420d8c511ddd341e1be835c8683065c8d08d071e1a17140e7834115ce405c63a901f22e64064414904d037e06f484481e71ee60fcc8ca85ee9ee7469c1aa8f72868346940e785c50b0615ac80b87fd203220a48cd83f322460efc1d1917506814696573901f06c20d4c7b251a388be0d228d0cd07032e46848d1835b07e6469c8d28f0ea34f0f1c80851a5a3460d6c1f98583233615aa8d1c36106fa3c3c3e28cf2a343073c573856b202e31d48b98725203220a482681bf037a422414481e710be465637986610cb6099c16a869d02d6059c15382090522340c8ca519f8b061f4c1a284a709fe159a8cec4ab0d2d466e3928c5d074d46563d790d29a0f065c23e847708f63d9423a835d21de0d841be83f30ad6405c63a91950f9a1c9480c8829209a073c1d583a722b606fc0de908902d6059c25e83c31a0e0a9c16a820904d21dea8ccc32d0b0615fa8cbc0eb004546568798f0e83d3097413b80d8832f0e8434e864b03d2065a8c7c1ef0326414a8c6d01703de40640de518986ce0d4a8c3c3c723070cf422883a8a2fb07bc0de517588be11728b8c36f06a545be2b890dca2cb057c0ad80d8a2bf2144659462fa1de0fcc317503f87f640fc1d3503d80563d160a080829ceb44bc2fb4851852a2142659c6130b8a1b3c36687070dca0caa627c3f3202130d61e69010977710fc05c4851852e0caa33dc4b9019519e642891130db90f961f283488c5f115c1d54595878e119419b4593879a0fde046803c86e3073c8b3436b86d20d4a1a7d16522be405c80c856b0e4a1f345739173104a407c2e281630b260fdc31781c903a62eec0f381ff0382313c12282d3030206142ca86770cf219ec1b58ed31cea3b34529834f20bd0dae33d8679030206140e981d5039230d41a787c1078e3c9a1a7c715097e12f41a783c706d6165c1b3837119c61dea1b5c58b06710d3e79b8cdf1d061dec1fd836b069d165632d85950de617c42e7903d0bcd313e34e8c4e9777060c0bf82450cc21bcc2f785e90cbf10dc3c3462f8b26457c80b8829203215ac3928ae722e6209480f85c5037a18bc0f3818306aa091432ec3f30cc21bcc2f743f7a2ca15ac2c9915f202e20a480c872515ce45cc41285c502c619740e481d31776079c0ff81c105123d1473a8cb11966197c33b86790cf63b4c3098a531d960f1c1d383a907fa0fdc25d84bd0d9e1dec37982d30cc1197e32f8245030206142cc859506c2173c855d03d06b53d160ea832f02c633c686e8e24989f198432f871105b219ec14887ad0f5e447443b853f0dfd30d60b190ad1c492eee0c1817f048a198437985ef0bd2101c3c3c22b21b119760df81bd0512079c8b74593a2be11f42c98f288c5f17140b181bd03ce060c0bf8245030a42ac33b8f4514a63cdc1e383a70f0e175a2c9c47522be405c41490190ad61c945739173104a17140b1832f06ba43bc1b083f3080e10541d583a708920f341e3865d0386173c2e885930b2e19dc3288185177605fc2f285e3186a313c25785010c5e33c42b3465d865e17140b181bf037a0a240f3818310be0914379865d0cee45c47698a531d9545c60b18f2714a64374718516f90be060c8b5c6f322e142ae32e85950de6) (ReplayFast.packedGroup 6 0x1c7c2b185590aa21a74314808f105616e458786a10d3e1b4c17e86d507ce135461446d5a19611c43908d7485fb2c3c314808f0d421a7438f871d180e0d8431483bf161e20ac1a286d30b72023c38e871b05fa147437a915d0dae0f1c36a8c411ae91b5e04791d91aa51b564158629161e1744047869f0b720f1c6008ce885fb20ac1b083bf161e0d1437b89db0942109c36a870f101e0bf484786d693b7314c1e38c548def276c66246d78ab21a742a883610c5220ac0478b0f0d421b5436b84d5077e1c7c585834501220f541e68d5285fb20ac58786d509421c3c21387bf22f2205c1df86d30c52023c350869d06c21c7c2ac855105fa13545fb834501fa457458d86f702750bf642c887d011e192c33e82fd21212c3e41585b90c52023c34e871f0e3a1c6c38785590aa2312c25084d51886011c553851317f631d4604882f0ba6175421384e5242e2c3c07e91ef1639485e0aa82b5007242f28f7c15305ca1cca415c6290e3e1c6c41591ef18862a9c60492138d3a0c7c18b829aa3df1a74904482b9ae618a4047882b1a41310611886110c81301e2ac855109aa3102415c69f0d4616fc38f871923b2209c1f98727105518a66038628a1030d841b383451ab130362b58725104e1c9c6154c078b163034350869d063e0c5c14d869d0ab2154426a8c06981b1a742ac8551063e0c5c14d84d5181931166058d22985716fc38f8719074e1f041f98aa7105742042f646298b1620ac3144c0b8b7e209c80b87270fca47bc5e6c71f0e3206f45e683aa90571c6c38e869d0ab2154426184d5188918a62c5869d0e3a1c6c2b18559063e0c5c31483e7105648246228aa70536302a415cd730d3a172c61786a1241230aa314cd7306c2484c3078d730b72162c1b088231056432c22f8629242b11c46ba52138da635d4908c47121952d562e1871b0e322d52907c6071a8d41d683a83a6a0ef06340ba4b558d8e1b2425d828920ed2b361b0871d0e362b342c7858b16a94836302856aa417170c80952098ab2154426a44778b8611da83dc18d02ce41ec0ba4c478b86406a23bc477074d301e38e871b188a1a8c6034c0d8e3a1c646238aa71819481e1a88d1aa0171c7c38c8327062e080c20985e686870c7c18b83429893186480543438686312414c520586ce1d9a32dc6770cb544368868338a40717040de52018e3e1c6420785e6a3ff06140e18166a3fb1824232845ca3f7070c899d133037d47c60b3878123e21dfa3cfc26d0f3d47e6889880ea3ef21cc3b683aea3eb117c8f9c7c5067547c63929019075647be55381bea3a30e9c39291d0a3db0eb426a51eb891a43ba8f4d0b12121479e1568866a3cb170c808510ba216059a8f1cae7104a1662838d071074d47866938d230c0e1d9a8efc1631a7d4776897887aa3b712ec14491008ea3027413884a50ea2464c1a351d98d3e1a848234d6f8cee35aa6b1cd6f1ac60d9c6a9461ba032186c80b46ad9ada357c1b38d7c8d4b1f9434f9016808f1a943568046a3af0d9c89a51d5839a321a62bc36718ad474e88b835098af315c1a851d18c0615aa8e7c21f21ba02da8e6c0b7016a08a401151cb82660b1406551c98a060afc09951c7859207828e2c2f5029d329625784a706b1328e6518ca50acd470e17791c184ee09728dfc089010a46f610f80baa37711f41aa51b98e861faa8dbd11321a546d61758298a3670fcc1aa51b185760a628d7c2c304360caa8d6c6cf0d9213ec84151ab8cee16628d4c4bb0f814696309863b0d99468621e90d8a33f0f341e38e4ea337405c2b587e50fb231da8cac4ad091d45d674f83691b4545ae2f88596a2b70fec1d3515981d6007a8a6c47d06a5452e21b835aa24742dc37f511f8fca0ea287ac5eb045a021a855c7e1206a409a84cc1d5007911de23b87ea9d970f1c765508b880e0ff2844c6cf210b1b1c16086f0a1070b1c378503184f21a5a80ac0591d9b3b3402b4f73880e0e041ad4f3786c2061489a4c7787f631da77ec7230efd31de63b83509d9b0b240ee4ecba34e15ac1f987cd22993abe1b090aa9c2316c42d682830d2d353e4178c748c7b18f42c34d07831a3662679c58306fa0d1264bd04d048d065e0cb8c9719e3405c2b587e50f9a460a672c23f0c89338e013812116a2043c06380cd052a0a5c0ad90f499bf0d841ad465d83aa38920cbc1970cb92f062b583fb1781069e0d3824f0301325e0cb83c70cbb325c793434f824e04320cbc197192e0d3c0ea865c8cc31f641a9465d82c60cb46788ec8869f19840cb834f15ce15ac80b91730e4a406441483a9037a06fc2ec84bb03ce0a24368818322d644021a7c197079a0d3c3308c9715ce405c80c81bd03ce337c0c182450b8a197266fc32d02c638a486e8ecc869f065c1a7837d1a0e0d6c1f98cdf074e1f843f5882f0e4e06f40f381830b06058c32585d70be216c42d6827509561a5c670c5c514a5337e1be858318b919860cb834f0cc2325e0e78197202e31d480c904d037a079c0e791588fa707dc0d1c1a302fd1ec616686cc8d97043c0ae81290acd0bee30982fa8c5f1d243cb44bf871e1f4a23bc72703790ff61bc835a86830df41ad42478316059a0cbc19706821b2c6a78477192e074c0e4862f0d3a15ac80b87252032070414483fd048e339475742478ad61f34573900d19c60d6c1b081790492)) (q (ReplayFast.packedGroup 6 0xf0c1e681d50b8a1ab423b4acd8b7641c44edc71f0e320f3463e8acd192a17142f481e713b52b361e68acc8c371c7c38c85ed0bce079c2e2861b079a1ee4566cc7d0c0e2b2e4a78c0a8c3716ec30d8c7d192a204e30390170e42406455381c08c370c9c18f81e10b761c7432686d31a4e07545ca861b03791936193831f03c21c6c4a78b9687870c9c18f81e10e36346c6448d6d03aa0f343698b96808f34ec6a285bb07860bf402385890ac6157c326839d1a760f0c2ca8d450b760efc1e68c911a4635a438d87191026405c57390190fca407c63b8cab004a028402c81c3188a06fc5e691db1b0d204e2b18551064e0c7c409841b004a2a460508a8583ba0162409c71f0e32179c2e2920f1b0d19361e185951a7635142dd82fd18ba011e691864d1a4635a402383f320e1011e38f87190bda179c0f385c51b0e1abc02388128c9b1c7c38c9017202240643f283f31856179c2e28d868b2b34ec6a285bb07860bf42c4871d0e32158c2af855907ce0e542ca84750c9a356c1e38c2f182a19446c290d10cd60fcc8e8464d8ac615641f3855f0b120e5438e87190c9a0f1c5428d191522180c302866b22b92a462dd871b0e32405c5879019097606fc1448aa722022c2a2cac2fd1a8a158c2ac83e70786165469d4a858e3e1c6c548464d864e0c7c542864c8b2b157c2b18589072a16ec193831f0b2a35a46ad83c713ea27dc5429007170e32ac81481e08b2b31242dd8ae70ad6407c3e683530b2a35421e1c3c31a892a9638e871b154a441a1e1c3c31a2d2a962af85590aa20c7c18b86110c26123c6188d2709aa0a6c58a4a918b9e174460f4a858e3e1c6c60985cd182d0f0e1e18a07839e3372415c5cf17ed0f0e69d85bb0e3e1c641e185750c06405c80c81bd0d5b079c2f443c387861c6c69d85bb0e32405c60590190fca06fc5e6828909761ab21e1c71d0e3618fc2c485630abe0f0c2e9c47107290f0e17e871b07861c7c5428c1f0d3e1c7c5038a050afe174c60985c510552a1617e871b064e0c7c54281dd17112a16193831f0b96174c326c1dd170d174e38e871b0c7e158c2ac847107cd0f0e38c8327063e07745c542fd8e3e1c642b1855107860bf432685c50bd2179c0f383f3083645fc69d858914e6174c38e855f0aa20c9c191831f062e2d5461d8cff065a30fc2478c31147e15fa2e9c32706460c7c18b86030ba63402539cd1b13b72d5430185d29057360c1df834516150bf617e8d4d0e3e1c642e285e9167e0fcc0f385490c060c9c191831f062e34042e98d3a8a930cbc2e285490dab058c2bf45d38b861c6c38c88270ad61c9c39281c123b60eaa2a4c71f0e3217142e985e687870f0c2a482fd06c21b546a646d78c2a45b236ac35b0ba71c7c38c8327062e105c2e282030bd10f2e1938323063e0c5c6c18cf9039e349a1e1c5490b16023c1e585130942164417e83610b121c7c387832706460c7c1ad83c3036e0774566817f165e139c15b9191150a0564217880f102e444c43e86dd0cee1be21e1c5d306c216242c585910daa1524197835b07e6023c1e5851309420bf438f871b0e321c3c1938323063e0c5c0ee86d7003e20ac05085e90b8a360c6bc8c5b19f2349c65781cf17722d8456584e705c607ac13886ff10fa21fc40b91030786479a415c3270ac645dc05b46d78ba60d842c4858b0b221b542a4832f06b6158c00f807b239e32fa2e9c5d30302005418f832703ba152419783cb097616242c585910daa128417e85630ab232fc36b810121860fb4415894f99de253c66a81d518f5253e0e781d918f920ae04785130e3e1c6c3878bb915222b945c984e702b210bc37ac2b9006a42f236bc71b0e321ab68808d4c8ba70d842a480d306b915261e584bb0e361c642e9864d0c2a1522326c2fd1a99174e17e83610b12174c3568d89219619dc2388d868ba71c7c38c864d0aea180c2bd86130ba61bd436b882b1aee418c2f383bf189d20ae33b8d468daf35bc6b4464d8e360f2c25d87190a93171436343cb8b12162c2c886d5011e0bf41e586030c9a152436b8d891ad60d9c6ae832d21251b5e2a483cb0c0615a42c4858b0b221b5417e83610e3a1c642b185590cd611d469d86d70d5a35b41a283bf07da40fc69f8cae8daf0f2c30187190e3a19b42c4858b0b221b5438f83270646096c84981b1129d152619783cb0c0616242c585910daa15fc047864d05fa15242e28d888dab1c7c193832302c606c44a645498796180c8b643cb879635cc1b08d210b8615242b58725075618a61f9835a8ba7184c30a8d7f0cee36022a4cd671a4242042e18a728797162c04784a105fa0d842c4871f0e361c3c2b1855f0ab215441938323063e0c5c37a8629104631d42b587fb105e1c942e985d5077e109c1a289db161620ac0e481d50daa0f1c1e58c8507560fcc28e8549227e0d6c6368d51000e417c04f8ca301422a9236ac58906c20efc1a286d48c530bf437a83610b121b5c1df85d1068a2c2c4158b1b161e354c41187fb0c512c6e6b18b0f904e15ac393872517992c2e6bc83c71abd20ae68e83c71a311bd62dd85bd1a391b5e39082fd1af20d842b185590dae0f9c865921508be1c7438c86771aee1854335847520ae117236bc2fd1af20d842c48823068a1fec36acd631aa618a61ae84750e3a1c6c22e91fd08be41846ba42fd86c2) (q (ReplayFast.packedGroup 6 0x2a2c5648b91185e2dec5ca8b97172605642128219094a09c428884e705b20ab43bd44db872e11e40238d3b0e3e1c6455385c50bd2079c1f9816f08f21c7c38e8327064635042d785ad20ce06bc6b38d1b19ce0e3c0e78d51078e11da1e5c4790e3e1c7419383230b5e16b400c81ae872f34ec2b18551064e0c8c18f83170796106c52d83970b8a45fc4094397872e2a4438e871f08f2296c2d781850ac615441e5841b07e634ec6888d2702c633ac2e18cfd1a7e1ee45b04397952211e438f871d14b616b42d785630aa20f2c20d8327063e2a940b18ceb03fe0e5c0ee8d3f207a158c2ac83ed0d3a34ec2a8831f062e0a7c26d813316221f743ef4aa594b634ec1938323063e0c5c4094a9194b6158c2a883cb083634ec1938323063e0c5c409847902c633ac69f894e94b711e40238d408abf35ec69d83c7079a2c546aa43cb88f2011c1e58d0d14b62a44552855e954f171459f455f88f2011c6bd8d1f1a76158c2af8559064e0c7c1f383951aaa0f1c5c68477182207840f38c6d20664312552ca9114b6058c23c80471af6347c69d871f0e36158c2ac8327063e07745d18ba10b962e3423b83ed03ce34fc8624a9188f2011c6b28d3b0e3e1c641fd85ed03fe329a52dc479008e2b7468f43cb9a760c9c191831f062e0f2c409ccff1a1e11e438f871d0b5a0d842d78185064e0c8c66881af039e0e3c5bb8d08879711e438f871d0b5a0d842d78d3b0e32450c67585ed167e17140f381ff02f616dc2ba866d0796346c64d83fb154a47821e5c563064e02e418f81dd1a76296c4a783cb1522204c0e78d6719522b941df90fa902734ec67388131a91296e18f832703ba34ec52d871f0e361c6423b8ba1174a2e8c2e58b2e94b734ec89c881399ce0fec64c4779839e44e237bc02b21d91936305856a872f158c2af8019226e34fc1cb447988f234ec2b6871f0e3217a40f385e707e615bc52d8b550b8619341df86f68c9b296c2e1856d0e321c7c2f383f30ade17a40f38b550c9a1bde23b83a707961fac39381c1154e1abc390464d94b615b438c871f0bce0fcc2b785e903ce2d5432686f70ef2333237bc64d08f22b2c2c286f70c9a204c66446f78ae615c486e86f69597296c3268779199232d466581cf0c0e302a52dc64d102632da4edc71b185e30b43518a5a8ef30c7c19381dd1615193618b856d0e321c7c2f383f30ade17a40f3864d16aa0c7c19183271a011a7e38f871b0ef1193632687b9170e161434f8d7f079a324234fc6070d3e2b2c690469f8e3215b438f85e707e6276a326c4790ac615641f6864d171e16fc23c85630ab20fb4617869f17152eb634f9010971f15b438f87190bd2079c2f383f31b06349c64a8b8983aa11da5c3c32706460c7c18b8b87079a2e246424b8b8e3215b438f8c4f0bcd2e261e38b879ab20f246474b77878e44d25b0c167074e2d6639287808237046c1ba4b2f96b2360a595c3c920212c761378680962b34fc6454b0b804e048402d4acd878e0ce43e685bb0ad511e68968478902715cc8b7462f9a9e176223cc4790ada480468d87190e3e179c1f9856f0bd2402c5858c311a4a0d543ec860d1a4232dc317856b0b72349a23cc56d240211e2356c58f02cd11e62b7856d0e3e1c6423c8d670b7a17a40f3900b161635ac30690131ace15cc2b881d5224a322223cc56d0e3e1c642f4856f0ada402c58584790d5a454423e88128d5b15bc2b6900b16161c7c38c8acd1b02179c30683f306aa407c57385c10d592b3623c856f0ada402c58581cf19ea1c7c2b685bd0e321834573901f2366179a23cc5510abe15bc2b6900b1616123c0f38acd0e3e1c642f3841307e62c548a8847d08f216f465681bd0f264064834806f16562c740474b2ba2a21c642e58b1d185e0eb45db8455202d2c761729091163721f43bb813a962b1c642b6871f0bce0fcc209900b03ce15bc38d8baf176a2c542de85cb171e0eb43638bad0d4236243069012962b1c745d88719176a1c7c5d781e718b232a46c0865306aa2ddc3ea817b0e8e4064595806d00de06ec137858d042e10c417282ad21192b362b7856d0e3e1c6c38c855f0aa22b342f4900b162a2c2c2de848f22a22eca58acacd0ade15b40f3900b161641cc8094b0b8e3a1c648b04add95ba35ea566c5730ae244944a74a919b02204e0e78cf48ecf20a42eb46ad9b063324317c56f0ada1c6c38c8c328c370704317806e8b2b002c8c543c381820362023c2fd0b121c7c38c8d3b1a8a16ec2ca80470786186c54885ed0bce079c2e28813077e1ab43b38d27195e0fec1a887d520320f2c0de47678b76181c56683fb0ecd2b3664d8c0b039e3262409c7190e3e179c2e285ed03ce16ec5668ae51936204c6574ae587f641c2566c7190e3e40ac2f34a918c360f0c2ca8d3b1a8a16ec17e85890ac615441f9841b0d5a29ce1df90708d5b00942b1855f064e0c7c1a28a910739186e2ca83c3008e351469d85890ac6157c2a88d1b0d5a0efc1a2839d14e60fcc20d80250c3602846b680590c0e070c6054a739a361c7c38c85e70b8a35b43038c0b039e339a356cd1b008e34ec6a285bb0e3e1c6435685e70b8a35b43038c0c8d5b011c69d8d450b760fcc1d387e50c362f9c6b6461b8e3e1c642e285e903ce29ca1e1c0471a8a34ec17e871f0e32158c2ac83ed0c360fcc5668d1b1912) (ReplayFast.packedGroup 6 0xe525fbc50507cd1b8616386e097cf43bc2f585ed0b8a1d525e6c601229643625dcc5c708260ee25d9c4ab0d252ec612a8182975f09dc0c04bad873e0d725d2c5050ddd2e8e17c8ba18a6a053a5cbc4fb0ddd2e5637786469727087c03d80b69723149c362870c971f0bcc3864b8b8bce2e1e2f78b85844243625bdc35b21de2a962918aa496ef0f2419c4b618a5e47125aac37306712cfe0468010965f12d434d4b1583fe060a588cfbd06d23ec2587c4ff05450fbe24680da87d70fbc2ab83ea95bb467c7294acb8cda19cc255869a959302347124aa986d20ce2553c28101ad2a96254832a95230f741bd82a294b714cc29a85ee940f325c3c249db8efa091a4a7c3670b2e0d44416c7d91059219e29582a290c71c0c335465f8bd217bc32f817e90c30f1c1d34851a01a407c1a9865502ed20ae2f3807b0bd1204e33390308f7317343dc47f989561a623f3c5c505f51ed614187b48fbf0b4c13090d28fbb13d401c85d10f87024462686de8f73084c2fa47558a5a0bcc334870c8e3f16f40de471d85961bba38dc22d01751c6625484b701b51c3e09580c48d97075484c915703791aa625c869a8d4b171437745758ae616ba2b3c05b00ae089405c4047808e46ba2acc04719c51546023915e88f3011c659442d808e1b2a1a1c04710a10cae0238754864f011c2164323808e436a18fc0470f850c5e02390e28547011c2b342a1808e0caa0e0c2a1061e0a8a047c0f309b5011e6a28d170b7a011c04785c9068641cc80b90190e3e1c642f481e71a2e1c6c0e08289186e4402047c32706460c7c18b8d01011e35346a286a90d4a15d438f87190bd2079c2a890172032281c0de408f863e0c5c14d8d4d0e1e11e404780470d4a15d438f8b3f0e360c9c18f8c090d4230141d68bf90ba207745c244798d4a15d438f87190bd2079c0238b3f07e648046a684790e3a15642d683610f7234846b385c1038230841a847b99a9a16e423c871f0e3a15642d683610d4a15d438c85e903ce15445739017203e40640e080470d4a15d459f83f32402481a2acc0470d4a15d459f83f3240215446a684790e1e16e42ac8d1f19aa346c5738c75203e41341a883611876163c1a283df129e059a2acc70f1a9a16e435285750e3e1c642f481e70ab11c3e35285750e3e1c642f481e70aa2353469085c120351b5e1df86af87e60ee2352c047066211e438f87190b8e17a42bf81632015156680d85518c1e35322a4d109067507861f98350808f011c0f08d4c808f35140238d3b064e0c7c2ac8549000215f435781dd22da1a9402d894f20e6259c1e6870e8a93011c6a28d3b0b7611e455385490aa21b5c1f9860310ea30d4387cd3b1a8a16ec63e81971925158e4a9894d0b9a24c22acc5630ab20fb402384790a9215f4387476f8a420b94873472985ca1bfa387c047065e43742a846b58a420b943bd45518e361c642ac8551063e0c5c14c84d722011abe38d87190af215f436346a58e361c6418f83170af215f4364810505311a7e031806108ed157e2bc857d0d8e042c36444db8142007a1e5c72d0ed50e5e261872085fb17dc0f2d12f10ad07866a285590d3a34ec2a884d50986011c0f085630ab207941f38d3b2426276c1e38d2c853f064c0ba41e183c234840f08d3b0b7e183c26180471a7611e426d845f0e420efc1e383491a31078669d84c30d3a15642a884d51a7616fc38d85630ab207841f3829f075230bc3528c2c853f34ec6a285bf0c1e0f2c5878289105507862af869d064e0c7c18b8d4505fa1a7c4ed8a17053e078217ec3970d6a0bf419f86ae85fb11e417e8d3b0b7e011c38d835b18360fcc5d646af9a7616fc3578720853f42b414f46af88f21c7438d86ae8d6b11e41cb82fd1a7616fc38e871b0e3230bc60e833f0e421abe301863f241d157e23c83bf2346157a1e5c3cb202d157e69d85bf008e183c26dd05708ba11d487783f3208d0f2e4309019037e174435a43979a7616fc34e804708f235ec1cb83f321de11d42af86af0c1e1c3c1df9163079a322c1a4845f24120f2c22e87f92032218426d470f8c1e157c6bd904b1a751abe2af8047072e0fcc1ad83611af634ec2df90451aa9157e2618d3a872f34ec2df839709860eaa1cbcd3b0b7e1a742ac85510fc21f9c3f5882f10c61c9c26a860f0986136c69d84c30ab21a742a884d51af616fc1cb86a30796410464544db9af61a7418f83170d6a06fc2e6829b17ed0f2e69d84c30ab21a742a884d5008e0cbc38d86a3198e292486e43979af6011c19787190ac615645259163185e1ca41f64047808e0e5c0b7871f0e32158c2a88327062e1dba023c31f064e07741cb816f08f2011c69d871f0e3a158c2ac832300be1c3c26d85af0b5a0f2c0d78007071e0f9c86a8b87129e2d745458b93041a10c42fb876d0139136e3878479008e1c7c38c8d1f15ba136c1f985ec89b711e402384db1afa347c69d871f0e3217a460585790d5e157c433470f89b60e5c23c80471a76079c38787b91a3e359456e8d7d1816180c61f8aa88f7311e438f871d0b5e419c0c28d671a36339c6b685bb039e47c2387c31709b60c7c14d84db08f2011c69d85590aa213543878d1f15ba35f43078c0a8e1f0c7c19381dd072e05bc69d84790e3e1c7438d870f0ac6156419185af0b5a0f2c0d7912b071e0f9c86a8b87129e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc6398887ea3b71a0c32251d987e647aa8ebc6830cd51b5632286d50c81474e20b81e297cf105c0ff8be71629474613f87f89af317246bc4b7b8b8e2dea8e7cef92367182c77d503b8b7640ea8d7c60d1f990d7e246835ea1bf16f486f456f8ade12343374d27849e349a356c3d503b21ab2894c67f22520dd2843d0870bad45de2e191772101469e0e781bca15742ac4305191839e091a8bfc3c70b763aba8bbc3c71d5d45be3c08eaf8f9a1c947578338a2db0c4c0ee5163890e10548775161989a15128afc4d30775437e0e790dea2bb183c7e251578ece0cf28a8c5bd1f09450e3068196a27f028402b4d818dba31340494d799af213342638d809af30ef46bc83baa26f080c2f5513185de080a896c22d04560082895d1b90751447e13c869a970f0fcc5c38e78a22b3e2c2c08f8698e30fec6388854a2131bc436451078be230c2819c7410f0107860f09032a2033f442c08fd695a30fcc56850fb87aa076401f4c3787ba30da873c18d18b5438e12d9138a17b42f463a50db845232ba869c01d0ea6008a868c22721b106763ca819d0f1e211a84bd09706a143162de81bea17b40d4420509589a60ef2849c36920c542263688d5ca103073c88a46af877e1abc1a85073830609d40bf507181420152833c48510c5418e8e98aa8a0c30d9c6e5505b84f606c282bc17f030609d40db504b9e5a064c78650458c1a3eda821cf3d0b063d32820c36906a140f600f8f379e6e0072356c56b202e31d43e68829209a1ab419c4d5b9ab6175a818c60f1d59067e232819ea05f1824798502b8c123aa23b3c7670f91404e1b48c6aa017087c15046ad8d5a175a5c3c1e7206515b62b68703170e30c2803c1e7205d18a61b086289b130d8423a835c9b0f137c2cb4d85831a062c6d54d838242031a6c0c02919aa0a8c20183b89aff0f1c6d64d7d8aae13fc2b34d7b844e08b402c4d79881a33525ddc0551776016a6bbc2c303b935d61218d73858a031a6b7c4ad0952031c020801e9adb05740b080548ef3096c3bc4d51858a0b0c6a8831b058a0b0c05c80549ad7066c0b480131ad31ce43c04d678576090a6b2c18502d1358e13e80c68d6b054c35a4d5f825a031a6aec16b0bb2356e414877e9ab304b402d4d5585ee19b26a9c3e700b5354602d843f00a9353e17382a099ab0f6c66a4d4d8706007a6a0c2e71a81351e07580ed01a606040c1821d036d219e1de8c4510cd35161278aa70301350617481829a770bcc2f74d2d8e061b1a693c1a50301349602b82c900b1348e09680cc9a43096c0c04d1f843e02e2391d0270e461f2268ec4fb0dd1346e09684729a333a8c2e18e949a2f1c0c3364b7b881e0ef45bd83b88b4315bc12d87031966060433684850b420a0c34d4d1188e612cc0624d0f89ee13fc1dd40f781ee008a686c5c30755342e29385e69a13037c0094d018676445c8a64cff904e0914837817699fb0e141ae4cf9891a0d7267ac7cd204d33ae1e38ceb19df1144390444d8ad61f34226833a99d716ec1e38bf099d30efc5854ce786ce47ca671d11f0f91303e0e7905b181d337620791ea99ab0f841514cd189b20442666c4ad06b1332e1108202999316f489c46b58e221ad2631c15718c51eee0ab87ba97cb05645f2476f82a61dba663c4f3242d33162dd91a6885b009c2164ca785a6329a64cc15919311f7e15387de95230de45484479822211e20cbc5bb032d32fe2dd904086531c5419448498572212226fc21909bd32de2e290a48fbb0adc3ee48618b76218241cc713107132ae31a8caa9937129464d4c1d89ea30720dac585242106ce0da8321036530c62e28c30996b075438f4cb38c2a4252431c61510c50e9e2e183a68a8b13d42a2480d8506203261dc2f918751ed625a87b48d530a1435448138956204a38dc4450e352e461768b908e3b141438e475d8a121d72428c8510b3132be21c80b68dab0b2c28086ee8beb0cbc36a44df8862026c3b685f489bb137c2a584dc995b096c0c14cab858e09fc37685550d3532a610d8202994f0a9c13087bc99470874177817b0405326e138867e99330aa41089102992f0d1c23387ff0eb51eee25282710f75325621885f497cb08642188be4992700a41dd4c918e061b3a35bc6b7233130d62098c348beb08642fa4c8f8796027a645c4e70d561312644c5810d0616b2642c5810d0616ba63ec18d23ad30a62dc8c288223056c0ae8111197531ee1868c6f987a0252394c5210e5119e633c86808f4f44743d3824c98db169c86c4c6384ca217c09f4c5d89f244c262dc1cd02cd2eb66248bac98b33164637818d18c531660c5819b1a15315607f8c5389fa04ca627c0230171303e2de8c0e9897096c58a4c4986ba10d48774c45877610cc1de4c4383aa0f346104c4186fe0d7261fc1df12cd30ee29a870c986f17248444c358b8e0ef2619c1d902cd30c638185e6985f0d840c285b2985b0da40c5913498571a0c3204c298da6181c3174c218f82170c8214c1f8a420b9409f4c1d85721b7260dc5810d0616ca60bc2d5061930568c980e4972710e45c94c1384f609cc0c04c1189ee148c26b41e3870a0d6a0efc1df0636078a606c023003a12a422182a29817000c114821d010d302610c84310bed301e196832f0aaa155c1ca4c05865e2fee254848e85c30184170813e97f30cb4197854f0a9a) (ReplayFast.packedGroup 6 0x11405b831b043e2abc0dc8ab1020e426a022c15502ae05640258a5d115e22c40a98aab00e6001417890dd008a00a40a78ab50a5214cc55d8ab70746330a03ec15702aa012c45788b102a62aac689807301aa2ae4002815914ba2acc011822919462abc0dc8ab10fd2153c2948533016e2aec55b8359008a00a41a68ab507463582039c15502ae012c457815914ba054c55588b100e20012025c07305e2012c03e82c502a209cc15087a1014e1f6c07d891b044a344c936878f02ae22ea3edc14f0a9604ca3d0c78f00e60b140ab81591a2649b4178815104e60a8446387db116901f63c780731a26055c0ac87a1117e058c46282bf119a2344441807c91a3233446282bf11b1233646282bf06361e843c7804b00e60bc4689815702b2234465188cc91c303ec0a748d18f1e012c86948bf8f1e012c03988d1117e23443d0878f00e6344c0ab8159057e2364441888100fb22d403e800491b31e843c780731a26055c03b8071117523463d0878f009601cc1788d1302ae0564462831b057e44c4466c8b5016e153c0a780fb1175231603988c50f421e3c02582f11a26055c0a892771e060a8407d8103060e087c463c21d003923163c7804b00e60c8418c827521a622fe0a08f029177040c183c307117e001245aca6314c206e453247a18f1e012c03982f102a20b243ed832103b51e3e0678072849f1e3c42d41018f4233b40e68c8c809701cc067815702b2012c050802511062204002404b80e60bc4689815702a204040268041015a013c936824f0542049c166814f0a5214cc081804b1176001491c88b9226222d245dc157119a236445d88e111a217441d18d70849f344c0398101015a49b4020804d05e2055c08188c5000a0c1c1278202918b402445fc8b9116b06e445e4307917606e445f4103918a231c002410180e60bc4689815702a2056493c801d14c209d46518a630372299407e83171746053c11585330bd901ce0ab80eb02a604040398027060d0406039812300e603ac0a98157116a22cc0808d1300e603ac0a98157129e471c55f815914be22d44598151158a06e4560891b04ea29dc5638753020643fa53bc3610045253e0ac815302ae03ac52f8d13044a087c55f8ac103722b14039815302ae03ac45a88b30201246e177900a8a8708940ed410382060012039c0eb00e6054c0ab8307916a22cc00240738a86344c0ab815102b2054c012830701d6297c0538073158206e456282bf1a9e49d23d0c1cf03aa31e211ec86b0f4208f2183c543004a055c0ac81531236297c53a82c9060d246e2a18025014e471c0a9815701d62afa2a1c0eb129d0c2648c891b00090c1e0ac815318a604cc05e80bf14fa142453b8a7b14fe0c1c84d8a78860f189c2a18309060e1aac36e886b0f4208ea4a7c15702b2054c52f894f059201343b185570265253e0ac815302ae297c6898151157e253c56281b91582328c177821f157a32c415082c5158532c60a98157157e09cc561cac302ca32c293dc2bf05311d8e0268762a4f3007413a87daa4ef03f493ad1c9019549ce21f804f0a0e0fb2931c44524c549c6178920e8fb70b2415082230fb549b607e894f857e426a3edc22500391e8e0c6836718ae253c936835118d610a43e887db209a205483781690b3205dc0ba82af04ce189411d872b0f4549be2298ae68e5744bc3954d59805235b41518cd51ab149b662b85cf129d353e1398d4e83fb07f45d85087a10e06f239cc7390f9a004c19d80df20fb117c0654f03818a032c28181329dff062c83e4edf9e06130c77f4ecf9daa130c7674edb9dbe130c76d525d9a1e4972935ced10da63b4a934c27d01ad49961539264a4cf1424099526584d244723cdc79b10fd498e11680b6a4c30bbc11082a0a4bf218c65b8cb304f2160c34d525d894e219a696c5c51a59496e27b84a70a460a8a92cc43906b5495e50f8c3f0b9a286a92ac1631eb5493625586852499494e1e483a8a4a304b4285524f8b6616b411590c8a49b1a4425c80db01b2492e178825ca493311429883bca48f0704922c29b05d6043a921c121021d490629686cea47f15cc13d827f0b652c3e8658345094e2c3a708c5731c2148f60868529022548ee4c989590b9a265a91cc163000948de014802f1c2d2eee0908bba98c70b746314d6f894e35ba5f2c71717c91b2e2de86ca8edf1c443b7523582c64292919c163163d196e302865a90931c4c4244c2b8b0230aa90bc581242d33462de8cd0a2bf00bc8af5095805e4252918c0a100413b5e0178ed6a16706440c790b2999b12dc666522f82420432916c27d048547fe2de8d5ca1ab47fc86a522b899e0ef2914c32f2051489e0148b7aa44b08ac5e65223857a0a6259fc37303362cfa910c40f21dd0bee19881630b920bea90fc1a9030148760b1918186624602615c6111855023e1c9808ea2bf17248af50958b9242526b2c2311ac90a1e0d68286a27744ec1a3521b894e19ba90cc5c7163d485e30886830c7d485611480b8a427110c1cf520f84ea0972904c023003e08a40d852078d8e1b341768298a40306140bb51f199a241547d54cd18b82170c7ff48039006120214ec3150ab60c7414e8cd0a1e308946bb4d5b9ab6059a844d0f10cf91756118908888c720bc2ea446188c611843bd51ef8d0619b28edc61123b5479e84891e1827e)) (q (ReplayFast.packedGroup 6 0x376c069817111e12ee61138d7697272e4c5dc850709f2240a5dcc1df025a2ba25c9c619022e2e4c52484f916f52e4e08b8b890586152c00080930ed630f40ef8d770e5a21bc5748313044a086c1138c1d09f222944c88a450d3a0ebc14d805f00c2044c0a78926971300c40ef4ad382c615e414c8c5d1db52afe56a8ad30062077c55f4b0f844e076a569cb0f0a0613fc5698b7b95d2077a58cc69d02c61aac7678edb031624e2053c511083e029a58bc69d0d560a6c47a4b0f8a0613fc72b8ae98002015c878805a95ab155c2a587da957f2afc28188e909fe259c01a888d15a613dc4b9800100b6058c56a83c907463ddc7c9896b172625640f78eb100f2043c7804ad58af200046878fc915a7140c55f850112f613dc27f89670002016c2bc8d0f0462155c2a5846f0fb62b4c729897b0b9625dc4b9857d0af20f1c1d18e6112d61b4c73185df0d8d2b4e2be857907aa0f3479c8fe71f22303c36982890d9a3fa255fc0010a0613fc02d84f70a0215e468785570a9613843ed8abf158f2b140ea81d91e2d2b1671281cf1c812afe000805b157e23ec72b8ac3958207347ce83c91f252b0679e83c91e8d2afe000805b056a2afc72b8039142e2b047a384c322c20252560c1cd1f112afe50f80391cad2af676786ab039a3eaa55dc9090ba223ea55cc2eb2361010e2c4816300863164667819318c12ade137858d0cfd2ad61068c16956712c40644ab184320272557c52505452ab60a080d89557043c15f829a8ce316ac2f28670954b03ac06c41a5834206941504a918c2a17146484a8d88660e1c1a24a878a560d142198a7a8faf0c6413d8f02860f129c2474041826a14cc03c8439029e4714187831106260bc417580b9016e45a40758307008235bc06280c7151a0a8a3b1c4c3208d1d1e668905523e216ec7cf461b83de186a183c439017202dc3eb8439016e02e423a80eb07e6022c20d85c7066229fc91c800514d6031c0658763025a0c8c12187b3095618640d887470b120c1c081883313d90c1e5438307037220cc4bc47d781d61f5c09680c5018e2a362378242950f22f4419899494ff29dc1dd804f018d1d1e77183550faa1d1c0358e768faf03ac24182a3070649646a643a58c1221543e887d7203e40d43fd8ae7067a0e948fe4a7da0da05d24fbc435088230c248dc9f513ee15fa088c111123529ee0888b0e8fb704443ed437582220dd253cc11124c129de088925c94eb044492448678222219a083c111020d29ae088925a94cb04446a74a5d822235e24a7c11119a9220e088922690d304445bd47b3822230323c6c111154915960888a90808f04440234551822215421a1c11106850cae088832a864f04441934531822214c218fc111063d0a8e08882a2854304441504561805a30d22adc02b029246fa2a9d03307ed0c96196858524650c7626183a8862b170c83a429d805a2ee20ddc1cd1dfa316a0b9c7eb074d057e2dd87b282bb062c0b4415b8f1a05e2088c29d022215846404111853a044418e831502be0a640ad815d14c905860e6818b02e606ea0afcc9f02be220c14e81110512345466c8c670b8607340df87970e8229ac1fb415f9106156c52e83250aa605840ad856502be035c43480d9003a106c23a8ca31a2a327c69885c3129e40fa441ca5d1a6d156e2ad856514ba00c41f4832502c2345469b8d2b19b2327c87c83c9039a220a538c1cf0c5d297614e811102b6057418e8315053229c4087469f94ba41fa14eccbb053a29d46958d37064a345466c816102ba430c64081cd0d3e29ae1e68d428d3f12ec0b0815b0f821f843f5873d0e4e00f453181e714d612ec3e087eb0e4e298c3f0873d02c2056c0af8c9f07ee1a7c6338065162e21a43ab8b18853b134c14e4a75997629d464083331a2a05842b2855b064a34dc1f483c914ee00ac64f8cd9039a43e4441c88318cd29de53a8d371902345425d815b02ba04341448c431a8529d601383251ad929c618e8315005e0a62535c02b010523662c68832853b0a740ad815d063a0c5446c829b005e043214ec5530539299e1e681ef1711253e0b0815b129e29c4533803914ea019c5434a6782c2056c0ae8a6b00ce299a538c15b02ba00dc031803515a5253e5388035129d29c60b0815d151a00e45384a658056043a531c5c3037929861df8c2094bf45f452ed00f08f5253e0ad815d15d2018456a417382e61e4a46cc553063a156c18a829b09aa0442468c1af0b6123360f7907a918b183c5ff48bf8c2a34b245ac10f053122c60f78174864b0c7419281dc8ac315842a9815b063a159418a8111085a0a62457c24720b245f2441c16102be40f23f4c0ef08d6031a3edc46908da0a8a33dc4b10cf51e861b085b28f1f0f2481c4183830208740c1454789524012200c22901750dd6253850105450d6617880da86170b1c37643018cde1c320a8c6bd1875046e130823a82131284006859102360272083c2a30972218a07dc3312241029e1d184e5101e01f640584c480e70d341ba404b869a1002022c54706160c0429f85f723ba1bfa021c0eb009601cc0aa815702a62aac06a8ab905e222bc0ac8a5d116200140228aad044a010c05b8caf0ea6153c21f8ab706b22acc0a78ab5069a00bc0848d6107462aea022c15702aa012c45788b102a62aac6898073000a056452e807d0886) (q (ReplayFast.packedGroup 6 0x2afc285896c9843313460e4ac580022b1256ecc6f10dd2b1615d92468a1711444b944c98a920f840288abf0aae15cc00083490a16016c562896712f623a456e8035111a13242e58977045a310a264cfb307923f242648ef4982f3ecc1e48fc895bb01441f08ac50a922afc4b385730002016c28583491cae38742648adc981f2c740e78e43078e391a58ece27078e38aa58cc8011c2d2b1602880010a92016c5628e571f122b1e0e68f2e958b1524000805100b62b1a55ec1d911ff0754763476981220a4c0ea81cd1ea91b8e2e888388a9315f41f08abf00a208c42bc82c50a0e13f4092812d0a920a640e082ed0d8d15262bc857d0d9a15244b08c61172515262b983490a9225ec56288fe8a9315e42b9800107761d1c1a486e311fe15245618abd142d1b8e2bc8001077625cc4b68ecf163205aa1f2c3e100a22afc270857d02c600042bc83e5058a141c27e8125025a02f412183bb0622097c13f827b05321b34371897b12e622e44b6896112f224c476d8ecf0d56127c1568621031a19e2371c5790afa1b3400083bb0ae60d240b186e311fe2b143b4854910d62b0c8c98a13142e232c49f8edb1d9e127c0c58346958b15e400083bb143e292456181d91d9d23fe2bc80010776395c58e88ff143e292476f83c71ca523fe2e888fe8dc715cc1a489e118c21b8c5618e6e8ed315e400083bb05521da42a48ac30dbe23fe3558a168a9315e400083bb03b217447678a1687cb0f840288abf0afa00042bc80c704fa090c15d88ff07ca1b3436484f900b615244bd8a37143e27bc01c8c0f0b9e293c2f0899713cb06e47204549800201442bc8abf018e09f412182bb0afa0f841f286cd09f2016c47f831b0aae15244378c3d01260d5c6108557182e22322a4c57900a20f8455f80c704fa090c15d857d07ca1b3427c86c90d3a23fc2aa8545183a27944b686210a9225e24f2c5550ba2284c3108a1d0a931c0c34b43e591fe279455f80c704fa090c18d83e100a215cc2a4881f07ca29244b98ac5114a00cc3b4ce5718b22c722a4c9e5157e031c13e824305760f8402880010ed213e4524811312e628c45bd926b0a9211943698f00958b155c60b476991fe0f84028800100b630d43b48ac5007207640ea8a1f1e461b4c7924c6193de17444f04c598da6396258ece35039e39323b4cc3500a20f84000805b11fe2afc063827d04860a9418d855709c2259c4bd896d0b9625dc86c8589188602443b4885318b20cd44b188190b4a24c44bc849d0c422c7262cce610da6398a621c967006a0f541e6888d016e0a747d74c3580a2000402d88ff157e031c13e82430636155c61a896712da395c01a888d0176005c4b183351f6530d6028800100b62afc47f80c704fa090c18d85571cae00cc610c0391136305e07580ba981b050408648ff93ca2afc1f080510ae60004474890311fe13e440f805b11f62aec5c984c91819303e2b9881f098e30365618e6f08ca397a5c9c8011da127960008abf018e09f412182bb0976044c2bc857d07c21b34028845112da28dc4f286ab16f73c1c76a81cf1dd51b8e4f789ed0c4227922a4cf05039e3ba21f0cabf058e14241f08d6304850f8627d8579000214141dd8abf0a120b1c028823109c2186431a86e3047e031c1f08b7b0a92043c17581128a931d1c000805b0ae60d240b181c11d9e3b6c76f880112ce23a44b6897912c20cd42a44b7b89c22afc02882c709f6141428486190c6a1b8c11f80c707c2000402d8579077615cc1a4829b02263b3c76f8b7b1002259c19a896c971323fc19a88fa96f72afc27d85730a0a0d2437184e100a20b1c28486190c6a08fc06383e10af200041dd829b02263b7c0b18edb1d9e1d1c02d823116f620044744b7b900225b44bc89610a93127408e85490ed1200640081d9039a3b9a400ce1f039e386a2a4c853100215240b48b19a09a113c63a480184de063434043e192e6291c5188a1712060ad424e803902aa02443b4876b187a214c400912f08ce0cd45018b1905360f844f44b198e2a0b4418988191292083c137830c9033006c86443e182c60a8410283e104de2524114801b0456087445281b3148a264421585890b9e20621f0c71502c60c3433e82d30c9609744e74357806600d44b3405186ae0144282850916f50d5e1618abf21460c8413e8d5f03b5014655f8b930976014492881de80a335dc0288bb9157e0b0c2be85730c7e09fc5c98619171215542bc8313040a089410d822307c20d5c2d88699163228dc22485e90cc6290258cc0930ed630f4396886f183a1a74355829b127227ac4ee8431001a027a1f0c8ab012630f44378c1d0d3a1aac14d889486af2e241618b931772014410d822303be0f8410283130a0e12ec30c800106ae024c3b58c3d0e5a21bc60e869d0d560a6c4f5811308622c6404f43578ae62afc1f285570aaa152c51b844914822b4c2a38357190a123a58bc9531156293c2b98a0b004216c4006858f1c052b4e2bc85ea80a3141c5dc8909157e23fc161857d0ae618fc13f80c7172612ec0b1800103be35dc1f2805107c20c4c10d8223162e23ac47384491202303447c8c0f190a097447880d102e2043c5694c0f91d622142ab85550afa058c2bc86990a8e199c33188fd209223c4363806502e23a4a606c8e7110a24142b9816306c200342c780210b62) (ReplayFast.packedGroup 6 0x2af4116834291ff23b404b8f2f07ca11b447f4ac788de0f9247fc4e10be615e400083e51a1e13fc04b81d512ce0f541e68f3891db025c00083e509fe140c27085f300b638923fbc46d07c917ce1f2850309fe2dea270c00107ca140c27b809702263b221f2c05107ca01440668573012e141c1a48f2709c2025c0928ed089c315f427e85790002141c1dd85730692014432380970be63d242328a1309c20f5458e45f38afa15cc28380510c8e04b404b83c7143e284c31381251da504b6096809700a215f400085790be6141c27e83bb1362049409792071d9d17ce02880cd00a213dc28187f700a226ec028850311da13fc4d1809700022dec4ad805b0ba200e471744e180a2348a096c05109c1025e0288097025a138628083e58a12033204bc3e509c2025c02880010af223fc27d85f30776077c7c281cf12b523fe02889a3012e26ec2e585d1136a23fc4ad44e1812e01442708ad507ca268c56383cd12b639042e885f313750f9602883e495ab138404b8051039e256c56383e58a0e0f92563c1df00a2268c2f989bb0b9626d447fc22703ba0b2415e87f709ee03323fbc99d137615f400085791362044c36688fe89c3025c2b984e10fee2ad472081cf187e467c2368348956b07641e68c3e8fef138409685f38002142402d805705962b1a270c505025b025c028857d0ae600042bc84e10c8e0334096850709fa077c1a483bb0be6467c7d7872387aa394a2f9ca1f1426259c31381cf1f151386270869d09ee140c27f85790002343c04b85570a9611bc3ed87230da629242618f85039e25ec77885f302251c8e7da8fcb078e130c50b44e18af2000468784e10e4611bc7e5472395aa13dc22f80970afa15e42dd846f1f163ed47ef81cf0e45138611a8233012e1fdc27b850309fe15e40008d0f08be155c2a584e10fb62ad2391c6cd05121c8a55ac5bd039e15f42bc8609156a3f3c80e86cc956b2ad47dc9143117e3eda55ac5bd039e0f1c813915711f61f2438b8155012a406461e81bf156a298a3fbc5790002343c22f80970aae152c7c287db0b763e0430dc3c70c122fc204bcf89012e141c2bc800109fa0eec2818573069204b430d47c3857a076a04bc051018a025c02885570a9600042bc80cd1a1e13fc3ed861b0502000402d805704460054864461b9cae073460b8c3e8be70af4621409780a2025c28080cc89830b2c08ec22703b9025e02884e1000215e426484c11a1e13fc27b811d05121f0c4dd88ed126a268c4d882b902aa061c0c4818b031a17cc0e08c43021e0af409a805b12b61d1c0e68e6701220e8c3b5861b134e1cb404b8e1300f222422f9c05113761c4c270857d0af21a7436386df10da21c4897910303da26042f085f313691f0e08e84c109ee13fc2bc80011a1e132427087c3030e06240c6816516f625ec474896712e605543fb897312f615f42bc897d0d8e1a847ed47f785661c4c62689770bc2177c4ac896b03de07b4288841f0746440c3fb83fe989b0acc214908d03da25642f2896b07463f225bdc001057a077c02b8ac7844a07723e1c95311ce0acc5638b7b057a310c34e87c2988700049234b7b8002016c72b4ac78062073455fc1df1261047626084f7099215f400085790d9a044c08e89531272252447fc6ab1df5142e0e68e56823b06240c384f700a2138428589bb11da267415c811c8a1713dc0c381890002044c2bc857d0d9a343c28589e91de2130c77d450b89ee1384153811d8002044c2bc857d0d9a142c08e871311fe240c35586df1a9646da47fc71302aa31ea08ec9091492055408e8cbd2139152620f83a307fd142e1468efa8993058c7b544c180a203321f2c4ff01990146563850b16f6073c47f80511cad0f8600d81b280a301442a4857d099215e41f284c118ba0aec1f08abf0ae618fc13f84f90d8e0bb41508ac716f6142c0e7861902c6000402a8229015a2e4c7b58c35831637d25c9c9531072239a5bdcf8911fe390492a8ac7157e15242be83e10ae60f9431f827f099215e42608c5d057613e436382ed0542142c028800100aa08b411480ad1632062c6f04b1992a617344a64ac79e2e2b1c47f84c90af20f942608c5d057615f41f08abf0ae618fc13f84f90d8e0bb4150854900a20004712805501463cbc116821f1d0207bc91d4ac782c63c3247fc50b11fe075456348ff9e2e1d960ec8f888983152426484f90a162b1426080310002044c5c9880111fd13062a484c909f22b14285857d07c22afc2b983e50c7e152c2708b19121228dc4f78a49056a02445bd876509821124359917914822964331870d18760b4409d892c96332c642a484c909f22b1447a89030d562dee0008549099213e4562811316f6142a58ccc35188600042a484c909f22b14089850b0afa0f8455f857307ca18fc13f861900a2155c2aa854b048221242e68c4d13d22c646ac8ecf039e130c7724c4d80021aac3518a45124e292c58c8055045a0a8417b85df1322022451281b900ce39da621cc350002152426484f9158a044c285857d07c22afc2b983e50c7e09fc30c8557048221242e68c4d0d561a8c5228c43149531360008549099213e456281130afa0f8455f857307ca18fc13f855713d227ac35089f318872e8c61d82f9242e0a845c2822d0bbe021a61ac50b056e0f9430c84e11b01142e26484f900a2)))) (q (q (ReplayFast.packedGroup 6 0x1a4c43881e7127210ec1dc853d0d162d940c5818f046e3cac7998f171e62170c302901a846f335c66d823696cb15e400083b902c649547b68f6f1e1a3d9c3028165241514f629e853892730a0c29c81630206230e2b985fb0b6121c629c81630f4e040a435c8cf001e27e2349c8c31a1e002422188928d0f09e414280db0d0e15742a780530cc61a4c7b9848e8f4f15e42fd85ea8d0f14e4695853f8af217ec2f3453980a60a0c13f8279050a24d434380e10d2614e429f85108a730384343828300a615cc13c82850a72157421a84370b621a4a343c7a705060a1445b827904be0c64190868d10d614e421c8435086e10cc20e801d111624ec4a6868f09460864343486b8d1a09fc02980510ae609e414280cb01b6198c46f80d70a5e0a8c21e8441068a11ca3d3c283050a22dc0ab827f126a09e449b825f06320c442888809128221ac325868b10e2110c21d8441111624fc4a682190e2e237c331894709322d9449c82d3054e1e9a5b2c29b0d8a1a74053894891bf15e42f34871916e20242b9835b1276002c445843f068a2c42435c283050a22dc288880901c209fc49a827900a61a4c29fc589116e055c49b857906320c442fd85eb129a384480480d70e2e110c0a0888b053208646048939225e329a288c28504f2036c070828504f233b2070c28504f212ac06d405380a20a0c13c82850d22014c29f88b701c21444404c439086a222c3adc00b1275038614182850a7e22dc029869100a209e407082a3083a10e43ad8435094624ea3adc53f0506222c14288b700a62d9412f8319064210dc219894d04321a1c347c93f129a222c0008059126200dc2e78d9a8d0f462c01881da8a730144288c2a301c314cc06b405396ca1a1c3478619050609fc13c828504be0c44029850d0a6e14e4070853f126a250428e851112aa25243868b910d761a7449c8953054e1b7460a886a8a7f1a3c5b28d2b0a7b058c081d04b0316066c7b440e18a7e14f429b850d02c6000446188c1116e233c28e851111c6235c3868b910d761a7408188df05a60a9c69586dd209621c40ca910280a709fc1428319064234c4070875b1196202445c81db00a60312542c00d1191202614280e11a621d6c4658283116e09fc4608b650d1e1a442be857302ca2024323909f06b634dc4644809850a09fc404475b850a0a0c45b827f11821d6c404c63301951d6e44083190642237c35a81dd11711ad61df80010386059401b85d100b238ba070cd3116ca1a3c348828304fe0a1412f831906421d6c07089351282222c212880903b624c415782110d6a24fc01b80cb0c66254c2e88e568d6b014421d82a3073e0e7419f90ef12861e34297852d093e2524486895509c61ad2404c28301c234c413c875b16ca1a3c34882851012322c49f480980020c6419083bf15090386070875b1a622d943478691000209fc13c828506320c840048809150a322e21d839d19da43ba404c89102c6076c696888c81c31d6c6988b650d1e1a44000828304fe09e4142825f06320c8406580c508e218cc1cf843b01ae077407080590eb23c0c62a880901fa34ac6454d63831a3722645c94112a624fc4a489390746322a6b0c48905451d6e2b992110eb5357e6f683671bdd35660c68dd506ce375a691cdc720c237123adc1571a622d943478619050609fc13c828504be0c6418880cb018a18cc3ad8d4d1abe27144cf8a0b112e1c4c10a8d231ab22772691cd23046d357e1ad8d429ab30a6407e80d68eb724dc49a893b12a6222c25182b300160d1c3ad90b50235353e4a0893b069a251a6a6c009001e225a698cb650d0e1a3c348828304fe09e4142832101960314238921306b63534698854f091e036a698d213017601346984d4d916e0d6c6a188c89a9714b43634d439a6e2c446914d319a6224d44cf800f1a55348e0b18d229a6334c449d8d3b962237b46f783671be52c46588836f06e63eb269bcdc31e520dbc7964d3182c634ac00789631a5b05948254d2b82c6370c691cdd3031a37ca68ac93302ca2562687c937001e2712676c051195e0a8a66cc52f091d33564b5834d12e1333e47c8901069a23f2661c07b20112d9614282830d2209e40288023003a110c65d82a2856b0aac15a82b116c932ee65780da996305944214caf8a5e035a62cc16304ea316264fc22b00a2058c2568281054617ec0d84c9182c6483a398c13b0e621bf2646c51b0a42290a642c62504da19f2640c1cf08ed31e617391c098df00040e082e91555319e29685ee98c3332c2f34c5d81de0a8a62cc2f304b9313610e8202988701441ae835b0a562b5620382a2958f058c2bc80d901ba2b0413b8d3b04b92b060b180d92386037255ec163000e002c004899f126a26ee2d581b291ff10ac278809b0dbe444c3a748ed886601623fbc43900ad17ce52a8a370c4a26ea281c573087610f42d640f981f2031a270c94d12a2162c49d43e5844643221acca29069a2822096c359029d025e160829a80a300042bc809707ca13fc28085031a1e13842f9805b025a014450f897b007238bc3fb8b1c825b15e41f2850109fe13842f980010a06016c687809711f623a455d8e2f08da2b02028c57907ca13fc27085f30002140c02d8d0f025a025c02888ed06ae2b1c47f8f1d1e423c8c1e686230da630fc44d8a1d1e4a17340628a1b050a) (ReplayFast.packedGroup 6 0x176c90c85dd00ba05f438881f302022d745b38ae1164a2e341718155056209a48724101960e192c125829b02020ad2125cb0715fa2f6c5a18843153d0406080824a856b2f4459c8af310862a62080c71105b21acc38088772162423c3d783b715ae0404576424b96822be45ec8bf504d20b6471441f380ba2c1c325829b03e6092c16f83a3098a2a6c5e98af5056a2cea262c3a30a261c4416c86b3212221dc858908f0f5e0edc4f2810115dd0ede154876885bf1a5401c803714de29b453486b302ca3d2a125c2df04960b641718bc884971c4438088770496423c57b83b715390b7e5518b0317be2d1c15ac0370d49092e43d872d2162107c15a810115b62a0c1258b32856b107c5788a951786092e01c8065013504060b292650202334a0f9c7110c9607cc5718b8316da2cb45cf815505b214748f4926483e7192c28982b50cce092c5448b7d16e62c8c5ad806505be05c40f9424b8a260b64359909110ee21e440587a9098a0e8c5b48b2716be2dd4134817104950ad62898711056a0b64359909110ee202c26283a3173a11245cd42b597022a2456f8b7f092610ac15a884a93cb2b6c1d18ad882fb0174583817d0cce2a4c14d89e495272d145808aa117b927965498b0513ca1a5457583a3161a1a945a746958d2a391a4f2cbd517c62f145f081b913c92a865508b99108709a40b2803310852c165db8bb508922eaa575cb0516921a961348cb08d2b399c0e78e2a82fb05f414d869500ba1a945f48beb17de2de45f68bc703722a4c4f2c3a31c8d1a9602e86a5168a2cc459e8b3515262792352c05d160e1a945fe8b99179606e40b28f168d4b098454986a502e238da352cb6319622baa34ac05d166e2f745f18bcf178a2f845498171074638e2316d1f124021a6434a85550c5a15fc86c831b0d49480619090d8a3e318c42cd83210d29479e35f8b96a3c709fc31a8242a3bb0b9437e4c219842024a8e3c3d9054537966f283331b8249540b18de903660e640c683671275470e3078c74a37f0ed453590eea363100c1fe519f8242031264bc3d503b243ac19e4c8f8422323a24fc49f192d464e18883190535458621a8443010942ee2c1835d06b62a342c190baa2af03ac26d4ad581d6035a460c5bf1181105620a8ad4a2833104543835aa24b141c1514deb8b7e0fec460407b887201ea127c5c5186217bc1109130827b1644250826d049e04f25d8c5c30b7637aa0fdc1fb1761448649c82f502193ba62dd8ee8a22f2d4c56886b0a1ff0f3481f50b98aba42e2878c52923890d3e012814121e20a841a1834ea1e300940fc80a3010543b615387df0f5e0a42867c26501c942f610884f5191d29760148a5c94cb0aec53246f58e26107c37a43b38a4a10cc151423d8c4e08f41d950bb8a5629ea67ec58319fa12fc8a081e3094e13fc2958a8d0545427e341861123b61404320509d8962486a83ec605032d41d6187831b040541861ea81d50bb1347e1fd835099cb0cc489246918c261a442358ce495530f54554407b80f6347a825c21d035e0c4410150498c0a19dc8f1503d839a298a819c27304ba0c3c121501d86b643bc1bd8d60a01f35a4008500b879a1b2a802c05304a619ba7f4c04923953f9e1a290cb08661f6a7d5c22d21b10e7e1ae8aa501b203bc1cf4bad8e322eb27cfc245240109565d8825505ea035a7cbc0eb1f253dde1b591171551304e6a380cb018e304c7bb4f938046007422183949f23351c6bacd7501953dde16282429e930f540ec8d5c9e730c6c19082429dfb16ec1e390bc9dd30f1c5724ee587aa07648864edf877e457a36bc7d90f9a0d4436b83388d5f2b9c85e901f0d5d398e39b901f06de398c1a84c3789a6457c3818c3698e70d9c63988409dab472c0634ed3895a031a767c02f10d13a4e0ba8e6380ca0042730c0a9010939160dc8f1e9a5b14646964e43845609d41504e298a261c440aa82ab1c51323e1db8033191d31b61158c6c9c6b1c0c2e285e8809710840254e298d66448a3cdc52100ce479a0f9d0910f3607ca70bc281035d128e005826509460d1a6ebc37f06b5371e17b870c9b030c4c3864d11865a34440664ab18c1e3bea3b6cc090eda2ac26bcc5330a5603626b8c00321d935be3048df69adb126c19a90ba9a9b43740a7426d84da1a0269bc6330d35212e01a884a8b37166c86c4d31859a0312696c6510df9343e3198696984b200470b8ec703aa3b42542c31915092c1e6128b0715f6138c57e4b0789ca13ac5834c2589de13cc2748c24990b12746424ced89fe32fe21d82a2991712e414286968097145c0254c1f8cc64672558c4311561305660f8c151f2e07647224c1f9e8638a40ea8f1a982b073c0e68e64972310cc8674b65885e09ac2ca4abd88660c8a542c31b035d24e615d82e905410e5e30783969183183c3b1416982d20cec118907c9177075465f86ab037d21c6306913d229909e60bc900f14c5063e21c840080a709e41428cbb00a5038625a84350545014e0c7805300a215cc13f828501c20a8c21a8433068a014423980ca8d27353454288808d0f15e438485e68a7b085c10789768a23000445d418f831e1442243c48721dd14e643e8777183d063e29c827f050a14f40c788c1157a003c4488443133d14f614282830d0e08de00e84430045063e29c8053000215e41418279050a)) (q (ReplayFast.packedGroup 6 0x199c14c831b146e436421b8445010a093a333c0510ae6134408282a313ee31241a286e28a27014c2bc857d0d921b1c40784b900a21a6c4068d670a260c6c51b85fb0b4a0a8c4fd89631416267c29282bf11f200e42e886270ccd2036029869b00a215cc2398345070e1f6c2d285250d0d1b8e552839912c6282c37188f88a27014c12185128db3247c6468a008a270a6408280cc89e70ee426b436d8ae60d841a285792182014c2be86c90d8e19cc173880f01b212e4325805100021a741b686d90d062424150831714ca28dc152805b101a23f42898427066a13cc23989230ede28e21b6c57306c20d1486080530af215f4364867301b212e41b6869b1212299418b84b900a211cc0664a3780a2058c71a8c310406149450cc40b054524262b985fd0b62087471a436d8af215f436486c70ce60b9c40780d90c96475c1b6480fa44604145bd436d8c320d841ae8573068a1a744078c8d1402242424a8a4112e217447f2836d1fd5280651082e512ff2c6c3944909921213ac27884f3017e28da407c57306c20d14487892d124a24bc48f85d1092a14646ab880e8db343042be867300a615e436482e701b212e434d861906c20d74325816300021a7436c82a103620c5c53282a5057a016c28984f311fa242448788e5125a305401c85d106ce39a2484c42702a632343b7897d14b2174440748fd86c20d741b28495182a25c2279c4f109e62422289c91f144224fc4d1896702a632341728269041e144a36cd0c10afa19cc02985790d920b9c06c84b90d3618642b98361068a1b1c02880010d3a0c6c14c915f09a20414151841d0bfe38d45bd821f043a016436c889b127e00344fe46d986c200845008a0f162e25fc41c8c8d110a2404278871311fa1b62507c57d0ae615e41ea8c0f0b3600344464a0192a624c42e88b9293fb287c4b390bd11f5279638b87151499255e2b9834913be2e242798427066a25b44ab88a093bf058c31889df0336062c7ba49df82c626946fe4849a49a0a8a333c155109228dc5058a2b143e199c52c49c185ee0ba436449a59ab2348a4d0c42f0862109460c45f9842e17e24c3c2e704b923f688985088497242c475824b11f925fe496883911c925be29091e10df5259629082de901f1c4c21384f1101e444c36c450982b212542844957801a323a4a2c4f90a460a8a48ac4b5072922763188d591bb5226629180dc9113003c43dc62d1bfa06346ea472f993612943974671a42e428464446618cc2193212bccf923d6123412d8cad0ce23482128c25704a20a82425ce0903aa3a2235cc665171d1ade35c86b68fdf00b443446af86ce1aba0cec58f03391ea60f7902d22f91e1e09090c282d31cd482690350026037c0b4470586fa42ea1a8c35118d6407c93745a18b4232da2c9c1d90b251be60e78a628c6b21e440284808a9715342aa91ec8a1310bc40744e389c6142427684ef15fd14262718afb09ea309a271c4eb09e213cc584449b852a1b221dbc32f066201e420d427f80ee2d8202ec27f0cf618d416085090a961bbc284850d00ba0cb42808787065e0e5431a833117ee09fc86885770d3a1c1435f8b8521b22e2c0bf8a5b040a0c84116852b0d32008432587ef076e1ea44fe43b7804205fc2bd85710aee138c24d8965123624f44c38899141e2804157826902b210ac24983b68937126c42586f9084e10bc44e44e389d6138c50c484b865a0cbc4ab870112fd1be638886f90ede21f4444880b82b2205a3f7c9a1135a26944e089150936109c275876e8a13017419682a30a12140413f80cc8c6b017419686350f0e0cbc1ca87ef1f5600823f7c05d10161fba280c6330a0211ca421c0032479202e196832f1a751fbe02e832f065a18d41ca827f1342277c3c3893d21b2089c110822d12ca05fc4c3802102ca06e47228f0b032637023d4c32d065e25bc38089448c6b19ec13fc27f0c6a1a6c2aa908280bb0174170c2c723c5017602e805300a215f433d86991a6e0a8c065870905c214bc067867285c3014c33d869900a20a8c69b80cd0e121434065869b0c3215e48b187a9072a0b844d589bf133e244c388815305be268c1f3841117151ea602882a322c615cc86580eb07390b8602882a300a61a648b187091a6e14341ca86a50bc614ac292841107ce0b34325816300a61bac260805100024364377822d1af61a74010879b05c21fb440587ef12e6285c45287a91405202e0b189fb0e0225b2170c8770ee21be4497899905c222b23f7c7ed089225c450a89ff11461ea60b28037163a0f5a3cdc943128e11244a447699a2a0594487897d049625aa380c1650c611bae11581b08d4b15e45c5466788421c4428e82b48c6318b4691837306d23d02316cdc51e76064c78745dd866a13ac24f45db825a03622cdcd8f1b3236540c683671b2217d46cb45138e22448a262c4b9050a1a621dbc71105c614643bd42df884e13ac6b642b589d6126c40887ef07ad092e171879a83e7062c0c68de882fb3c546ef819b1ef9040679184651e310176080831b0642017434d85550de1017602e862d0c6232da080c05d0c5a166c65b405d8c5a32ac02e86110d52040418c82cd15661a6a080c6a919561bb428085090191017602e90d906361baa02eccab0c5a192c30c86310c664364636857f0626081418d8227044208b45d2875d172e) (q (ReplayFast.packedGroup 6 0x1c0600080830872022237ec00d0b351afe24b8495141118d610f82028a770da449d451d82c64822021c04301ba058c17980d904ee1c0c12e451b83e637040c98f1e8a3315cc2d984410ae9119e0b184670326066c73e446782c63a1c0c58e90886315f42b982c522a6090a155c9f30ca227b2048c9ed03722652021c2ab012211f402143cfa0763e02195c6510caa2762127ca570cb2274a021c0430afa058c2bc8ac101ba036413b815504ba1b3c1878313049e3e0c794832b1f7e07740e789588657058c7b28f8300a215e40f78ea10bde10642058c5c847b0d7425a823c8123024452182e5191a1a744bf430984f6359a155c2ab01b90b6622285e68557010c048869d02c6036413b825d05a2055464680011df21c0409d810d13e61dc405e87af137e0a9c148424f86ba12dc11e424b85d241d414c423d80a2312455790ee81230244491892f124a010c2be80010af22b0406e80d9122209dc25981550d920c24687892b0ca23e340dc890f098217a2048c0430afa15e411e8091023e1b3a11ec0430afa15e408f86c882ab058c4c3411f82c6036463c80dc81232494249892f0e221464000869d0d7e0c2416c811f12561944696887710f221f484787ff10a6321448980d9058e014413e80bd0486239430c8155055613bc40b809108ce107401883cf06660fc448f411f925e000435f830905b21c44492804302c6014c1708913054e047c32c891704ba2b0406c830f06262444645861903ba243c0dc8d1301d649540298163035e24340b290b31b81047e34e892f124a146400086bf06120b6437e887d09261c4402180d9097210c4563404380021a7432590c1047a010c1258925125e1464388811f1246124c12786bf06120b6437e887d065610c6292805107660a8c48f841d087213ac4058886849f1124493411f849624bc4928519008608f4860857d0ce6192c0008579023e1b3c16082e70532043c05f80d8823f12c438882e112260144000869d0d7e14941d983090546247c16c82a7086e10e437e8929110e21dc43f821902b2423c881811f04d6239405f88b28497010c11e90c100a615f4339864b00a21a7412780d9097210c428d824b0a4a038415184370a3a1c0451c451d81b212e402985731a6e16c4552821d2191092e325857d0ce64304029823d0086093c17780d9097210c428d80010af21a7436782c10532043c380824a886301442be85790d3a107415185250d9e0b040888a790e02294421888ac8a37192c34e851b0e02290c2248a4a8a37430406c84b9191a054c021823d0c96014434e86bf0a4a0ecc15184370e021cc452189f314a213ac24982d70e2e1cca127c043218208f42be80510ae6058c2bc824f0dca0b0436780d90a4a12e435480e1054610dc2d880eb1509093e021823d049e4302195c4b901b1093e0288e35086e146c02e424b817e28e2022c33513bd010e860823d00a615f4339857900861b3c16085ef14f230c2021c57d0ce6096411e86bf21820b84029857d0ce6192c0b1869d0656010c6468045049e192c00089f3145a26fc4858955059a30c42608a7912fa2664044876900ce06e473f4045808608f4860857d0ce61a74125890b059a0112125cc8d0afa19cc325805102c60b948ee887d0eee04fc02f8ca304960b3455281b30a371a0c3784043a18208f417080530afa19cc32580010d3a0c24492892f11ca244c16c8519059a1bf415090b100862434022ce431861010e102871105b249940ac8043008a221c116892886db058c4dd432b8afa19cc86080d9047a1afc170864b00021a7408b81550656146c388836d0a3214ec18482d90dfa42c428e80cc8a77192c0b1869d049d147625c80530c6634dc06087b50b4a244c4868929042e499228dc23d125e1afc4f982d70d3a0aac521851b10990cae1958a43125e27cc5168a0d0a360b5c1a68495027612044028772865714741b6832b0e0224721b6c70112490cae00084950e020c2449082d9069a18d437e423da18215f4339864b00a215e434e86c90d8e0b9c06c84b906da0ecc877823d0db20cac28e876f0a76282c520892d145612541a6863523b91dbe47289010a3a333c47c91dd092a18d236cc10524f5147629b851c8a7708f402885790afa1b1c86086730d920b9c06c84b906da0ecc877864b0d3a13d4195876f0a3b14ec28c851d0db227fa3b7d0c10af215f436486c70ce60b9c06c84b906da01441d990ef065613d40aa823d0e22192c0b1869d0ede093e17291dd10fa1ddc09f805f049d1dbe49289210ede2472195c0510766014c2be857308760cac268829905761efc34d8915067e191a3dfc5a5186108f602885790afa1b1c860867300a61b2417380d909720db41d990ef0c96290c4978a59145a146c0a987130f7e0a64911831b054a0aec15f897d137e242c27a876f141a10ec40c895504d20594401823d14720cfc23991d71229200e2e68a510b4a46823b7c495069a10843b747bf8e2601441d98a2d09a2041419582a31216283420e84f5092a0d343b7c8030f7d1cc648f8a210e03323417287308ba3173c2e88a4e8a27144c4c446e382c6253450289770e0226d236cca23124228b424a876e8ccf17ec51b4513926626044ac888f0d6a265a1b6c69d218215e42be86c90ce60b9c363880f06da1b6406c84b902c60004289861923ae) (ReplayFast.packedGroup 6 0x1266327819684db09b446e8499001244ea136c4970b1a09b40f2c1e518110a3e0ac805313ca097c20e8a3f147a279c4b8821905521ad44d78239139a09d413b8947046e23542c681650012372a11cc2a9043205641698ca70fbe44bc85a87af192a08e40e7828e8d6b014c51f825f04e609ec4e6894705a615462c6908c88f3024c029857d0ae61904124c27304fa036a049c54f00860be462480510afa15cc0b180010d3a097412485890bf61efc17f861901262e8c06d840b01560a843b882a50dca154414e84470b56090432384d7017e11e402b877324461bd435a889b110a227c452888d074600e434a46b58d6a302441e91130db630742e588fa8d6b286c4a689770d6a26d22a8c57302c610ec2d880eb035d024e021824905f217ec0b185730af2024c219843b0bd616c410e81410405024e021824905f217ec3df80010126138c15082c900ae077a271c21b04461e9c21a88c28127457c021824905fe0be42fd87bf0d3a43a404980ff01fa15442b985fb05fe186417c87bf02c6097462482050156036c05e84e307e6179454680bf045e061434b815904ce195c60a8037181e39c47098e4b1c7a11f40f78a7c89c702fc27186979126224444a811b854e046a271cc4902b20f841338657006e138c34a83a31475195e32b897084cf271c50d89e104ce268a32bc973089225b2271cc150d2a0fec23e8e148127010c12482ff0c320be43ce8092860b17ec2b985af0b5a087421a87a685ff17ec2ae85730af21a5c70885af0ee210d40e3c21d0bd5024e000805b0bf6010c3df85891892107434e87730dea024c0e388fb110a23a455d86be838f308460e835710da39d445340938bf616242ae869d040a0bfc18282a106861dc416786570d2e18dc27186dd10ca21b443787ad225e30f414987dd01260d5c0e3888c8fbb241460488848f7f15e421c847f00ee17aa3cec00102a21aec08947178bf615742b981630af2322c70885af086a412c2f546f5949e22ac50f880512f51afe60a80370cfd046e169811b0f3a1eb4148465793de278447a87dd12c10f864e48a2713c6269c133c71705a643b2124c16300860be412e855d00021a641248ba301b6099c21b843d088a11042ff86eb05420d0c091811300ae1aec0ef82cf0182138c1f08a3f115228a450e890714aa1afc0ac85170de90f860108c49083a1c5432b84a107c21efc4ab889a87c3251c4a0893f11ce0f84498465793fe1afc32b47bf801a255c4fe465793f227d447c896307c3145c663426782c6010c17c825d0492036c5d1855d0d32312420e869d13ca195c23f83e113a2293445382670caa125c0ac87bf0bca080c6548a27043a25dc28b894d0ffe281421d8a1b014e331c52280ff12091ffe24b834d001a164489447bf8aba1a6452681630af217ac4c98435140a1efc4a681710b223dfa3dfc1630ffd0f8623f855d0d32058c12e857907c2274c454880d0bd626542198435101628243df8951044606c23dfc21902e2098c3df480d9152058c2f28203195208744a8880b087628241ac80210b1e00346ff480b92f222a450e90e9100b00dc2e78c150cff11f4738447f82c615e421c86350bd50f862ae869902c6097423f858d0b160f8432a867f0ffe138233fc1630af210d421d85eb040632a410e893121d2222c49f80370b9e39c21f0c163126e0f844e2447f8aba1a644f2816304ba10742b98579100a224c0ac8c09107e44bc429880b0bd610cc21a8345138e271423f826f0ffe24da23fc49700a21a0433f861908e6272c2758335102211fc7f1480b892e058c1019075195208744af893704de2adc34086190486266c0b2847d1e81201624b816304ce19547608f7f1f4a19fc0f78857225e30242fb888f040a080a32bc9e501b6058c4e68a3f0cae251c3ffc0eb0365195e1338a3d083a15e42c682170bee195c2f5898f086a10e40b889ff11461efe006819c8caf20f4889884700862e8c17c8163040632a410f89711146195c4f3873385a6326232bc0430d3a1af407e8a41120217342a242498aba1a640b1804305f20974624805f081602ac0d882a1054a1ed40f385e100ee1efc1248a3f128e28f4451858d101509264f281630e6620144e98a29149a22a428b87ff0cae0924405c1030ed909260ac821704c628a420e80010af2163c504843b077228741ff87bd05a609240b19255188e3d9a1ffc72d0fea44bc04d83ff079a32523ffc1630ffe3dbc0c68f328fff058c3ff4805901a202c4e48805144d203644988a70caa16347e9480b883a202c21d880d138a2814402c6551009203610a834d021120160b188049017058c0008579077220344e3880b143520360ac8517092e153c20e80511006135c0b189cf148a202e32a88058b1a1ffe7bf8f5103161db2399c9e5083a1a7449b89511282253444584970caa145c0ac87ff087624fc399895310061aec4a448038a9213948b247ff927613841a68ff28f7f050402147b5881600042bc8087088a17aa055c40b000207e405580868ee728f44518a411812240441e911318391dc62fd857302c616bc2d68391035d1dbe60e84f515b91da60b18001043a06bc73082028e6713c438b85cb23f21b7a033c06712220194443406780ce018c44745a780a6058c2d386ea8e6311142208020816315e438382a10bfe02c42f584350041)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194c4e6464f85e2324231cc0350af218e421a85e68c7308dc01a86390c9e19563288a4d0b1e2822328c58d0b222812327c035046e18e434985751be518e62ba857d0cd625544a8888b128e22dc270893b0ca2002c70240358e0600d22e8c2710e5d162e0b18e011ac63762287c43310121a3a10cc8d51192086445c45099452233c513894104de163439740a792a2222c45b893f129212940534503887606d41f544f1929a173c498403988f200e447444e79d763ac41e48e1288f3139c019847889cf221401b88fa814f056405340458ae60d2444d8897008a22821f0c57d0af203fc1f044df8ae60efc0b183450b62008426f8a05138a282c4c285cb02e23dec6ee819b1e25137e0b189df09be139c453899313a200340b8889c89cf163c2e58ff106d2380a26fc163149e22ac4ea89970b1e00340b88dda88f300e444d43b1830a00842b985b1068a15f42bc835705fa18e437e889a85fb174417e435782c638f4717818b1b3500e61ab803911190ade4b882b712d509260ef824914550ebe0b18229002a06ba15bc9630a2e1422147c8e9199e3052124ca4112f6086450541518afa4012049c9471262250410c893a806b010c17c8c490002024c18c805304da00d421b843d088217ec2f0811d0932021c02c87310472092451f8a1513fe251c4b8850f0b2200dc6cc403580860be4136815101260c842ae80510ae6058c2bc803500be080c2f584330b1500d60498053006a0c64190828f03ba25e2147c09300a600d4526828f00860be41368109143a0adc21d85031812282424c879509c1042601b85cf09bd00d6049828f021221141d884e70c9e017c32a804308160efc897805313ca0be4136815106320c84624841d000200d4278803100b20ebc0e1847889e30efc0ac805103b61bc437a84f11022145c4b58a27006e0eba32ac319064228f41d78031006e076c4b84035892e129424e8a3d11aa28bc1d78031006a00dc05f81db11d1193e27383bf00860be4136815101260c842ae80510ae6058c2bc82030bd6162e21a834508e6151607680db04e6032a273c109051e024c02182f904da0c6419082b709ce07744b344e7908a0ec441d87f100a610742bc84330876140c2f5900900be151424c84e7128d12660b184988a8b0c64190821501360274018800d03b6258a15bc83d222621141d8828f00860be413681510126014c18c841d00a2058c2bc869d04220adc219843b0a0617ac804805f013602740188033000e06cc0a0813311ce003447c450f93fe00344a344e79282012c49d43e181fa1b3215bc1c300a2000450d80590de2287c2e682b70a8a1b7c47d84e718aa285a084c28f00860be4136815101260c641908051021228f46048c950b1627fc0ee86f1087625c42e88a1482130a3c02182f904da0544049831906420f8408481dd12ee259c604843b0b16258a084c319083a0144108810918121ee42c586f1143e10ec505410980a610740b18579143610cc21d85030bd6289c5029009069a017c084894d09330a0400f81b287c30a3c049804305f209b40a8831906421074028816300021a741df84990386084401b83e100b221b4378872d0ba2026c64a8e4b1c7a017c0f782031325126618c832100a211e464a85cb03ba1bc44bd447986320c840ee897687c30efc0288001038600dc02c86f10ba232547258e2f149e072c27886de85fb25dc2e5897a851f024c02182f904da054418c83210d3a0a3c0ee888c851f014c45488a706321074028828f0de222aa147c5cd056e1ee441e91130db615143118621110a224406188a084db11143df41518126014c18c8c490ae600042bc8151086e10f422085e1023a0ee402c8345010e08e41248971142a288c4c7803700ca303c70942498af200041dc824912c625e44b5895919aa019475c8eb71d2e126475942498ae60d142bc8001077215f460a824912360d345084249806e303c33f42399146223444f889704330d3460a41518c32024c029825f06320c8420e81dd02a2228c45388a9111a125c10981e50b1a222c13a828101b5079617e868082a3024c18c832108f2077435d804302a2014c4f2861904be15cc34e81e50b1216bc13a828104f6143c10c8a3d13ce25c44e68239135d086624b868110ae216489791851812274486788da83cb024c02182f904921a7418c832103ba0a3c0ac805313ca097c136850f092e079410c89d113d625dc4da8655054e0b4c108908884330a3c12f80530a1e125c0ac89e5083a08641f086550cfa215c42d912f0bee32542c5864f12b61ccc4ce464f843205643278961054e0b4c881464f8472173c4f0843b13b90f8602989e502c6273c49b82810366007c21a843b07c2029c4e3450f93ca274c52689ed12f208e44dc41e583ca27444bb89b50caa0594799426d86320c840ee857900023114029827504ee08dc1368a4d129a25dc4da88db02ca0024327426d84ee09d418c832103ba014c12f82190a1e07944dc89ed12f20a9c0b2826c83cb125c2c681e50d01143e11b8053064210740b1857912a2252445b84970a1e1ad434787510866017c89b46b582b2014c4f2841d0af21ad2136c27504ee08dc0ac85790002311402989e504be10741368951129222dc24b850f0c9e1ad6404800b0bd6250449d90090876017c401893e8c9f373c6e48dc11b9a) (ReplayFast.packedGroup 6 0x16b40d981df038e24ec45b893111161384473800b006636620e3c5730b5a007c37e415982c61b7a053c0a7006a071c06880c4814f1d6c31d81c7006a0344028857d0af2032c053813323921ec2053c03501a2071c31d80cb0eb614bc02884a9054611041ac89e502b215e4000832708760ee403981630d3a050c0a0857501fa0f840ef86f10c3211c434b8c310bd63364101821d0706081405386bf04ce07943a8475b8c76071c01a80d10af2000402883270a5e12a4151843b0772031407f8c1123951cce65485ea8c77000401a852f00a212a4151843b00b2015c164832708f207742a28121029d0d66029803500a214bc25482a306b2198c34c84f19ee62fea1acc0350a5e014425482a308820c9c46f41c7800200d4297805109520a8c21d8327038e11042bc835900b203441dc84f105e30b8402980350abe0bc460f435988f2077c6bb854506b2053a0e3c1c7006a14bc02884a9054610ec19380010c76016423c8d770a8a053a31dc1c7006a03442bc800100a20c9c29784a9054610ec1dc844109e3179c17c803500a215f42bc8ed50d0a30448d290830d99102631d80c6838f00d4068857900a20c9c29784a9054611040b184090f660e4413d81c70361102601a852f00a212a41518441064e15e40a0814302c6102479c9136881300d4068857900020144193852f09520a8c21d83b90882058c30c835903be10245fd8379070206cc35f87330ea213c4454888b11b2229a3a8c979126223644bb4733943a286c46c893e89e3058c0d981df03ca13c401b8e568d7f077c45c88b7119607944404409806a014429784a913ee0a8a1acc12115d10bc631b82e107c2031a0f2c037181e0d5a053c0a7128101ce06a8034808710241ad403580a2058c021803500e607941518359097212c406d82f10ba609721acc03500a2079415180730086218c1ac468585320afc15d80c48c9315cc0b190c9036608ac2d646398962174e3428d7482b305640ab88808aeb0b341f045458002089410d808689371b9424d41f9800215e40fc90f4894312c4063435984be0cae07780da84bf058c92541e5808615f42bc85290a6a0cac36382eb0582051414c407383ca01cc01a804300a203d4109c145054507960398319006a010c02891b5065603d4151413d8d26222c3ad88b68217058c58881031275024e25780ca80e718e4085809300e5042e18c8035008601442b9810b0cfa1bc48da869106560a8a039c03500a615cc190807321b216cc02180510a6a0a8c257854480e718e418c832103ba014c1888035008601442be857900e61bc408583e10a6a46d4099814f0546036c366803102a2151424884af18b209cc26b829d009e1cbc44588b7126224d449d821116c901ce04986bf00a615d430c8319064207742be85730c8a1ccc87785d30046084c32a853d00a6097c0f28359027a1a0451e8a05144e236c42b800f084219240394359892e12844ff41e5a1de28fc50488dd06b2003c6ff413d83ca27e44d3896b10d6059409e41e584be108c0f2421380a6097c45b8941126225444a684e10846084c25281e48ba700d425785d28e6715cc01a804300a214cc34882a28e5f008c2ba86fd8d2634aa36dc4f1127d18e606d827301890cae2be85790a5214d4367409384ea036a01ac04300a2000401a8639086e10f4222844106561b6c18c80530216047437880590d6a00e404986f584f60312049c01f1892058c28c80930d261b7e6c88d071b1d1b6e31c85ff0af210dc01a80430db61bd437286de8deb18e42ff843d0af2000421b83b9006a153c028857d0df91b6e1958579006a010c2be86db0d921b1c1758d670db2031236dc0510de2420c698432b8c7210f422280350086014436d86f50e5e130437882cd007217ec21e8001088a01642208437189215f40b186eb0d521cc4049866b0656093c7368d9d033638ca397c6f50c72111421e8437006a010c2be80010af21b2436382eb0db2203c29f80570072033c3548673049e396a37ac6db0c7217fc2bc8001087a10dc1dc80350a9e01442be86f50dfb1b24363834309ad1bd636d86390bfe00d402186e50af210dc36fc2a105ea17ba36dc6390882111421e8437006a312402180510afa058c00083210632014c13b828103ba19ac127851900b2024c08586f10d6a00e47198e3f031a39b2085c319062215f42bc86c90d8e042c14c46bf84e6036a10cc219119d18e60218035021218e223cc30f22d900e623c803912cd1ad6028857d0af219f409986e5057e1b2233fc2e1018919f62be857901fe03f43674651886a007c000805902c606cc28786930ca2162a084c0531892157409a857d0ae6058c00085790bd2179c205840503ce0bd41f98433086a10e41018ca900b208742d880210d3219cc067850f0d26162c08486519b96366455a8e0282131a4c2b9834502c604244d28a048a1f10d421c80210a1e22da084c00100b215f42b985790b1e225c48d8963182a425c0844639806a31242a780430afa15cc0b185790cd618e4195824f0bd2179c205840505ea10cc21a8439040632a48e283450b5a0874010867d09c21944526880b147d19f600080591f4a3d447028e6d1ff23b0487c8fec8657058c17891c0849f0cac1278a3e8c7300d42bc86390872179a31cc57d006a19ac02186390c9e036a195c32b1486)) (q (ReplayFast.packedGroup 6 0x178c04284de808b019c01a80b1095a12a400f811d027a15cc25585b3081215342ae8a7b094e12440ef80310386002c23a80011bfa0854271805f010a104c20b85e31c0237fc23b8a7d077e0f041e380730089138e10d8035016212b400581632262035a10ac13d111e26144ca88bd12660854217826f2315019e01a80b1095215cc25584ad003e04742d9800b00020fcc04284df1266019c251804089bf15f40b185791952270438384c10bcd128e4c289950b2224ca204c4a9095a007c2a685730aba29ec255811d081216cc09e83f31bc60d6c6f24409895212b400f84ab0ae604742d9813d1bd20f940f98dc087cb250449985e309c1047625484ab0ae6058c0d983e50b5a0c6408e40b181621304005803500a2058c000857908f20f8465485eb0bd238d41938c430ec10f86042841914310f6e39486fb1256194c48b43d79b5a3af41b98eb08163077c028800102b20a8c058843d1af63b32058c05102b20a8c0058163000215e423c80b10866021439942f18afa15e436386d90d9102c6005800103be056402b82c903ba086c04182230642081423c8051054600c401a81630af21a7427185eb0bd238d41938407016209743fc843101ae02fc1788045038e137c48f806113110bc6486888b1266254c49f894d126a018415985cb11fd09fe53d83e8838f19540204159806a15f42bc85231a95029e0338921113e01844c5409985460dd42568d7480ef246444a8061130501062338daa801701040058051006a14bc03b8099014e110c1ad855d24c630c42474099808201dc04c800b006a14bc0288001038e0a8c21f827f00b603fc0ac427f8016013401a81c70a5e002c02882a301a210fc57480c4838f026401a84a7095a071c07f80c6838f00d40208077001605662bc827f174617ba020c00b0082014401a852f001601dc21c82a30132134c0ac4099801600d42978051013210e415184a7095a031c02880350a5e002c03b80990872029c1518579009e324c0acc4832171029e15184ad02b1026604c800b006a14bc02880a70abe0be40e3826d0545071e04c80a7006a0f8406884a7018d029e03b80a700161af404c81c716a2498a0e3c0a700ee002c17c80a315a5029e2bc857d0d9e002c03b82eb0146029a0acc0b7016a08a43d940a382c618d204cc077006a14bc2be8579029e2e8c17586ce80ef00d4005809900ee056405181c705f212b42538051018e032c09582a1047e420a0e3c159006a14bc04c84ad094e002c03c80510afa00042bc80c707c2071c02784f30d99056601a809900a212b425381411da901de00580790af201dc2f740a78af217ba04cc00b00ee00d429780510f6a0a8a005c03501a2002a039c09923ee1d3c5028a3314361fb41eb400b806a14bc028857d0af2002c0ac82c5018601cc02984ab05e20b841518ab90d920be45d180ab054101ce0538163003e056404381b3027a002c162800100e60c4418982f904861ad423c80592342099e69584e11be501ce0538163003e056404381b3027a002c16280350a5e0144039867d0266053c018805f04ce0a8c2488d2b027a22dc49d888b01c610bc8a4809884cf15cc8658163003e06cc09e826680e7029c01a852f00e6310c251426782c606cc6958df3127613848a58d5e80e715cc05390cb02c6007c0ac8087036604f4118857d00e618fc3688df51bda34ac6f08dc3039e24ec4a185bd066a3572043c573247e493a039c55d0016056416280a700e600d40288f392106090c6bb83e104f648fc09990d9010e1cbc2b140878a5e0004090814f04ce177c0434267803e099c34986551be50566065800b02b20b3402886f1006a00042bc800b07b603fc53b852f02b20dd4253867d014e18cc09081df0a06102421b835b09471c0c2474409803e15cc0b185ad088e06cc28786550ca10f6e0058159059a00d4297857d000215e40e3926701960dd420482f90d9e30441ed847900b110260ac800b059a014437880350a5e05640658375014e053c02184a700e615f43198d17091d056600580a7003e00d429780510afa15cc0b1857907c2032c25382a302b2190402981c70d922e8c33180ab0d3206bc46141c785d61a120acc0350a5e014425382a307c215f42b9857902b21b1c36682f90d09056625384a280170314000800b00aa015c02881590812451a0accbb9006a14bc02881630af2071c2af82f9018e129c151843302b21cca0e3c0350afa15e455c86c90d9a2e8c0ac8a6b018d056621985451aed002e05380350a5e01442be85730af2002c0628ab902b23b5425382a3038e1b34251cc1108e60f641a241c780a203148418159818a102401a852f0016031455c80a7003e05642be8573000215e436486cd1746071c251863f14d6304421b843d0771128e02884ab054617843da41c78ae616c40e3866323a10d662b9816300a612ac468869a810f1784043415980a2058c13d8649035e3ce431b8ed48017002c17880c48017029c00f815900161bd4324403382c649546df81cd1b21002e00f893b116e222c473800b157e00cc6c94159814e007c2b981850d2616cc0ac83590946164447c88970066077c4b144a39152241c01981df12f10d66053801f0ae606142d986931be5099e0b1801f0ae616b40d98937127622dc44584e1129a21cc42291850945071e0b1801f0ae6) (q (ReplayFast.packedGroup 6 0x54030802103ce019c2be857303de06e40198077027a1af4262863f018219020abc5790bd6111405341378a56319a058c1cd03b23a7203ec00b006a01440b180010af202c403e852b05460b6421c84370bd2412c193915880fb02c4005803500a200042bc869d0bde179c10e85a7026e0a8c286852301f2130418683a305d20a845c5805f07c206b403e8401009e05f209bc5790bce17bc028816300020b6429f90090dd502c6005803500a214b4383870318b20a8c05885e5154e1da2058c051006a14b415181630af202c42f587a70882111424c86ea8163014401a852d05461c0c20387608133054c0ab88b280cf019c05882f10132002c02882ff026e0f94378815885e30c3c17842ff80a21bc401a84ad094e02c404c857d0af21b2418480ca81630264005870318b22a9c01a870301323164296800b008a02c2149c4e10be618844dc40b180a2058c2bc82a305fe02c42ff81b3043a0a4c2f543e580a200042bc82a305b215141d1c16307450b6620582d907c10e8e1748c4c861b00d42bc852b0982137c23b40678132019c1848035023a03141d18099001600d4028852d0e0e1c0c18682a28747000400a809905020ebc02a8051006a047413e857307460f942918a6b193e11cc4fb8c3117220d121f2c0510afa15e484243a3800201440058035023a026414083af07c209f42be8579210a058c53580eb0e2e06ca13ec0c7019a09f46b34067806a019c08e81378af215f436780f90132002c0288163054613cc187831b063204dc33381b080cf002c07c8099006a014438387031922019c186c05102c615e409b83210bfe087417f85eb03660a4e193826f81d6147209bcc91154e02c60b182ff0361026600a800b006a01442be85790d3a026479c840907460f941218d67061e0a9416282c70d92307c06b84ad01820a8c09b8923121a24ac48b892d093a13b43108263016219e42c68928826f1074000810d04de02c409b893112a2254c58c89430c423c1209bc2dd02a60a4c131841f026e14f42a88976826f054c10787bd223a0c3489791790f5a30f409b858d0bed04de09b89ea8163177c2f0843d0161107e0a98293120e25e451a8a55041e13b463d42938e261c5452a413782c604ec09b82930a6e017c0dc8095040623aa137c15312be274c49b89c311e2272c107871504de0b5c2778c7a87cb0264204800b24d1039625280e4874701448418158860701f40bec91f144214e4394409980a202640ac84c10de101f603e817d027e1dd43bb87f510fa1bfc5168549149501f6490892709ca15241d1807d0fe505f60a9830305ca0b745168a571496276420f880304ee12944714099802a0004028803501320a6425482a3087601642bc8327077227dc5fd908b070605f44ad8935112207944d1417d802a014401a8099053212a4151843b0af2000419383b9088227dc5fd908b070611cc2af800b22c217ac8048163233a0bfc83a86f103ce01641f284e10a0615d42b1818b02f915d67378ffb1d863fbc87c8fa88abf000402c896d128622840f28a128a0704042708e311e7e3d4c745808d07aa1b2a270c6270be50f9600a8d2b0d1d0266005803500a202641f2831b09c21bc40ac806689c714ac29685e689c30f941908099006a153c2ae88c318861a6c27143e5813200d402883e5095a310c27084c10546230c35484e389c6123a270c03507ca12b402885790a060a84383855f054614ac270455f8e0e15e427982e90a8b17a421b85ee8a0703b41f244f380a215f42bc910889c715f468b4477801600d4000852308ed138607c84df85d217ba1f2c09907c913060ac82c101f10bc616682f0813300d4028857d0af21304188870705de0b9c36485e90bde03e421b8098898300d406980cb006a129c2b988130b66034c06280350982014426f866905e20b3437844df806a15e424787610a9e14ac5c544c18906310a23bc8b501f1102601a857d02c615e479c8273206629941218669058e1b221f2c00b01ad0186487806111190a662548443054503e601a857d0af2148c92040b18002022402d9263014e00e470740678546011625680d6802b002c01a80510afa00042bc81df008a08940268015064e12a422182a30a4614b40ac86cf021e0b2c14c909b05d2022405c801701ad005600580f90162008c00a80670a3903e60ef8045016202bc050803500a215e425682a30a56056426f84c10bd500560ef8045016202bc2b9804d006a014407c85b10b5a005425582a30cfe056207cc1df008a02c401a80af00a213040ac82a3009a129c07c40b18162011403d84df03be0294026803500a215f42bc83e5098217840ac86c7054629ac76943e583be0114052804d006a01442bc882b0a5a0f92058c0450162077c022804d001600d402880010e02022429583e5854604762538ed2816308942bc839b017210e42f5406784ea035a022c00b000201140f38083006a02c425484ad003e15cc2ae84ab023a16cc09e806700e6434410a40739bd207bc6d54067806a02c425684a9003e047409e8573095616cc0b18ddb042a00d405884a90ae612ac256801f023a16cc2ae90d0808b00d405884a9095a007c255800b0ae6058c0008045023a019c2d9813d00e6376a10ac65509c1011601a80b1095212b400f84ab0016000408e8067008a01ce1f284a30caa) (ReplayFast.packedGroup 6 0x1c7c2ec816702d60b5410482ad0dba09a48db403389560a8a00ac1d9048d003e17a82ef01ad002e005806300ce15f401a8033095615cc2538645095215742568691002a01ec324813d001d00562b9851d0bc616b2007c0870c92010a005c063006a00cc2558573002a1534254855d14f612b42488051000215e40058959132a22f44c28271001e26241f383f1075a00c453f888f085e08442ca400f806a00cc253800b131a13ac2548985066a12b445e84ab132a09c403386190ae61a4424f8007001e1924499400b80c6019c2be8035006612ac2b984a70c7e1b9400584ad0132191400a854d0952157453d84910c32014434e807d04f6192408e8007003e147411485890b5a0a842ef82d10216055c07c82e70392259c48f8a1d1442278410387290e2a08120e4c1c9141a295c0e98a3883931c440e4891d12c628244ee8729040e081613882a9216d07260e4892b1246074e13885dc83931c44290872905be21e451a885304e21a020abc099116623244698acf11c62594465410b809e0fc207cc0f9068e1d648c290b110b20f6c3408a5681f3099413889d280fb00d401984ab0ae612a42d984ad0aba002c03e90d901ae0c841898035006612ac0b1906704b901f601a8033095615cc2be8067094e1914256800b02c615e42f48e350e0e035c139825c80c7019c2be8035006612ac2b984a70c8a00542a684ad001601442bc806300fa017c07c810b0f660e6c2f5410b81f200d400580150066019c25585730afa129c322863f0dca018c2bc827b04520a8438385ee81f300d4019800b002a019c25585730afa129c322863f0dca018c03e805f20120444022407d806a002c00a803300ce153425585730afa129c322863f0da21b9403184a90aba12b42bc807d0b5a16cc91f822b05421c1c2f78a79008901f6118857314f611d4028807d0f6609ec28e407d86b6058c00081b300fa02240f38b8513ca085407c8e031ef63bfc7a640f982c606cc1ad80f91262258c4b688b913be18c419a800f23fe379207cc35b02c603e47a08dcb1e223c7c79d81d303920da448e89f91192056c28f8c6281f3073c92a8eff1bd101f60b181b30736010410a8e9b1d7a073c743406389520d6c2a685730aba29ec25684ab02c60004042801f010e06cc09e8063014e01046d68da1039e367a031c163095212ac04381b30aba010e5c2826680670054005803508ea15cc000857900fa010c019810b02ae0ee407c84450e62110402c835b068a080460a820500c62b0c34a835707f62502031ca11123e018c44d4205982a15e400083b903ca07640ea82051e390806487896b00c622320f2c57900020ee460a8c0f0d2a06e61fd8a1081f3042c021805f006a01442bc82a301f204dc0acc1630371055e08580330086017c03e8067001600d4028857302c600042bc843d128a0a8c433852d02b203e45fb86a502ae0e6c0dc80a682af12fc1c786330b65042e01a80510af2042c27182a2821700cc2a781e5186200d427881e502c600cc618804300be002c0ab90090af2179c383825d00ce15f42b98d3d01ae042c01981e50876010c02f85790bce1c1c23f800b002a0004100810d0d8a043a100c0390002016470f8201184a243c031896a8403226c100888c83cb00cc2a78c3100c200d2085c0bd017e1912019c043006601f400a803508ea0144193852b054615cc2198345086e16c421c8021000201641f98407080a042c4988963111a25dc4b389df001a163c5078e02821715cc2d880210002016460a81e5021649540f98f211e3a388c102c5bb21fd07962b985b10042000402c81631276222c3478a7d011a0dbc71d410b982a15cc1a2810b13ea079444b410b82c6277c318836906ce07346cc404380fa005401a80510ae6000402183270a560a8c21c84370866016401085b1068a101c202840b021508062e788a68087002c01a805102c600042bc8043040210f415189450a5a03e4186813710ce0ba4939822107c2080a100c043006a01442bc84e318620a8c21d806186b6123a021c00b006a0144000857900c20f8410084e318620a8c14c8043091d0806000800b00c20224100805107c207e401a869d088a1784151850d0a46130415080530605018603e803500a2058c2bc8061054603e4271813703730ba46654061802a15e400083b90016058c20e81b91862179c2f587072012028c101825d00b20814030817d121e25ac446897712ce257c28f83ff05ba1dd409f417d82fa212a0dcc57900020ee42b98731088211142fd835b068a0164085c061021601040bec0b1039e384a020c1631262258c0208467134901de0008059126625644c481e5111d00ce03e8015001600d4028857d0ae600042bc81e7006605f404481370bd60a8c3988441088a10f42fd835b068a01641dc807682fb00cc0f3807d006a014429582a300a200d4193857308660d1421b85b10872008400a800100b2002c380857d0af2101c202807780c2042c03b84e707ae246a03bc061002a058c0e78077126236a40c58e8e82173a0c4258e851b3e0da44b1407780c200540b181cf156a24c4705818b1b25018673f8e991d3a2ad4706403383ce01f400a800b006a01442b980010af204dc1518157064e101c21c84370866008446180590bd238d41a2803300c237946f140618ae60d1408540338016)))) (q (q (ReplayFast.packedGroup 6 0x36a46ec81ef1bcd127e7e786d31f910b1e16386ee884b10ec1ca40e98952129c07440a9871202a400f442382c606ca207c1cf0f510fc61ee91c686f31d5461d80d685ff0efc1cb42cf8b761fac3e7918281bf170c0f7827908f61a7c3c482a90f160b5c3928d0d0a2a213200cc8830b8e103c1ad8cdd05fe006487784890882108c434802f059e3bb42f88361184a037c7758f071c4216f41bc40df8b8e103c441835b19ba0bfc1da801921de122422084230b3a21a40178c2503c60cc43f7926309060a8c1f885a5000215fc1678eed03be17c41b083a101be10942e0849f1da20de42a8449f893e381c70c88af1b19127e1bc8e7b1b763b74046818b150110960178e1b1b663b1c76b8e771dce062c26f40df984a07f40bf814f03ce037c30b86e70c8608c421292031c363b1c7728ee6884b1e44826816b1d91108e5e68d81171510866fd85b91be9060643d862d0302066c7ba43b58b524892097c3d5025d0de61ea876706710bfe00c840f0b8e17ac2f382ff1b8d0d1e38682030bdd0d062938b8a853f073424f412fa0f232d206fc1f71a8a0a8200cc40f025e1fbc2e3835b076a131c266922109520a8c22085e70e0e17ac00c8379070227dc84a8b610662002c360857f053e080c190825d01ae037c20785c706b60ed426384cd244212a41518383070242541b082311d9236d46b58ef2853f07dc6a282a1048218f47c84181831618b20becde11b4607bc6e9412f877e0064207909506b643bc24488830aca0d6c1b082311dda3b24400910c816305f470680b11cfd0066207829f061e0c6c18c834101960334666812f00320d6c8778489197d00662078ccd0b8e1fbc1da84cd06b64884151844113ee17ac2f380d304061b0400c81808683103c84a85c708be329452e835b06820ed48df84bb06f227dc776922108ea103c1ad836106761f2c3fd845d0c1a3be21a0c35b067e0d1a14fc341081e171c1ad829f23620cfc8df429f8682103c6528a5d07e248841ad8361212a3c0c22f85c7068e46fc22080eb0bd6079c6a3842106761f1c3e4900d2032108c7c38de1053e3d6a211ce1d196a3bd2210cf0108463e04210871e88471e4c80685531f6110860ea81cf1c4d0d1e1ad843b068d0fc620785c7059e3dcc8df834789fe0fc21a0c40f212a171c06580cd199a29740998c530a0e0ed217fc5c709c64882167c40f068109c60e6878321c109968248d8907b5082610485d5242d05ee3cb87910e821f34826803d067200340b340bb804602ea08dc28505fe09941c38583068901861388346803300642b882f703fe1b1435d821d054205ec030811b01ad01860bd85e50d7600642b882f703fe1b14293821d054203bc075811b01ba01842d181b68237058c87880ff21ba077c167401983fe1b0c293817b02c615fc2fa842321e203fc26580190c32344200cc1ff02f6149c36185f502c615fc21190f101fe1b1435d869d003223dc1d689f08033087417b82a10d7605ec29386c30bea058c2bf81ff0bc20cc434e85e50032046c210442381ae465406e4421819a04bc09184d682370cc427b830709ae037407f811b13ae0eb44794019866226a400c89b7137a108427b830709ae037407f83ad11dd10864de82a5135a13b436e886d225e1ee44ae82c9019900662118421084a2f5c00c8a96853b00b414e8561082613e45a98089029a13622afc47d10a9156e2cf8b2e8aa73d8c14f8dec8aa348dc715454b86c2465a03ad19706b615cc863915900ea436a064c0eb019105a60b487848a9306340f790528a8f33048b8454588ca3402135c17907e609aa29fc229003d10ae30385c118e901c60759159004608a403881b1062209ec47080c484d7079c5a9421187de1aa42b7401386e6066c829882715ce15ac39d878320de20943e680110026091c61c859716aa0844215826b055e1cac16d87bc8a7b16ec81383c721d514e61fd8d488a6f073c2de8c868a3f002c65b450f86d216d2281c1e7207914061e4916f18b513ce0c290d289e3147c09d44ef80560222275cec51fea0fec7ff441784ea105a270c43f0169137e1ea81d90aa630ca0d2c1a502fd1316013922e8983015402b81c314c112f62c285830ae615b42ae83e4894b1724529449f893e12945d386271779129631286231751127e5b88b6f0c422daa074c555095a136c074449d85022eba24cc6090c1e3f7a23fc3c7204e0ce422f83610ce104b624691eb154a03ac299812c88ef0dbc0c9882510a1110e2fe85ae883f11042d2805c882f08740bd81ae8813185461b4401862644821d2c46507490ffe2de908687cb0cb492f43db8c0a429a1ebc4370a1d0ede172896e86a30d9c1a843978b7e0e5a1d9c54f0ab50a4e22f8292860b0c143b843ad85721dba1d1c5bd234d0c361bf9140861316f483043038662486217fc4b10a010bc62a581c885bf14cc1db42d9887a2fda16ac61123ad0ab62c0909e84cf12c46874265896234da115c4350a8d08262c091da840b105c1ad41d38582479a0e4c4f90765042e2578cec81f316f48404099839e3322043c6830c22160431f82c723b501f6337852d0cd9019e0ef82231d99006622180192429018e8c08331000a007c01491cc8087073c3c0879702ce05ac0df871f04d2082411a82d50f6d00d61e381cf2072409c25e87c90f9e40644148783037e) (ReplayFast.packedGroup 6 0x16cc6f9816302fa128a03cc0ef0209013e08280ef009e024c060404f820a002c03d804f095a12141bc404f80f604142a6800b009e2e3c61d80dc809f024c1ae800b049e04142ae80a90afa0004337825900f242e40778023189e036405a831b044a0a6c1378757009e044a137c0a9000215e41dd80ff00b501e62a680a900160144000807908261354555811480f715e441581050af209bc079807a84df024c082824f01ea15cc2d685790a3a01ee03d85e881eb157419080f5189d093e2b980930b5a041400581630af206cc079801f0a3a330c13a80d701b6121461d85e8820b024c054800b00a215f42b98105028605141518437086610e41a280c101a2033c1ae83010cde093c14f82810ae6024c02880a9020a051415184370b5a10e40608433068a03441ae857d019e19bc0a1800b0602093c137829f8ae616b40b1821500423d447bf8fed1fe638140c5853a820b024c028810505560c2c1518437087203b40604105812602a40288001020a0c2c08682a3086e10e4060812301260144082830b05460004054810d0ae610dc2d6826f042a045455e800b0afa02f426280bf0c8a1bb40ef82cb200239a47a6829f1f4109be049826f0c910416049800b00a215cc0b183890a560a8c21b8433087216b408281b1071b0c4c18d829a820b15cc2d680a9001615e410a8021071a0afc082829b18de0bb42f4438d8016000402b838d057a1f0c189829a871b000402b81630072366471d8e2d1cd2062c36d4389801601442be800101ba0b9c0aa829b0cd60afc15e82c10a62177c219843900ae047e01c82cb1cad024e05480510afa0c9c21a80930a620a8c3358145023e0c2a049c4b70e3212bc005857d0ae6024c1398d730486031c3ae91548707002c1c0c2bb0535024e25b809286db0a4c2f9862314690ca628d9254861702a400085250a66045217ec3c71c050b5e4e389a3187e286c44d8261055e2f92165c2fd24ad0b1e20184d4812302444bc42ab8016464a126c0db0ba6097a025c517069a012c403848083d3058c0f4423da0da05da0e0c48504b904fe2f7800f82c615e40078c6081d303643aa80d681cb17bc0b1857920ea402453c85e6818315cc2d68163003e06cc10a813d1be502a600580e505ae002c0728051027e002c0e080c105960394126823d015200042bc83b901d210ec15589150b4a179a155c3df03be25841558f170cba3cba155c2671f1209e60ec8e4084cf073c28540e98182002c0e089e313ce0394126823d01d22772126c00b01ca0144163800b038203044f3857d0cd60aac77c413f8a4a1362060c0e50afa0b2c185824d04f214a419480c10cd62b02060c2790a9e0394271800b11be08841b680c100ba34743ae868304cd0306877800b038204fc060436d8b4a180209fceef06da1a8c09f8a4086db290c1a68a0c84cf014c170826701990ca61268579059617ba126c00b01ca1494126430b81ca002c16bc0510a461362165c0e500160144163c52709b10ad64c4898d066a261213cc00b01ca093602884d881cb002c0e0824d13d23b24054857900020eec1de84e302c63b8476c80e512e61c7452486a3149617944c8841303de39e2126c00b0382138c054857900020eec1de8ee1049a09e42f289f30d4227bc38e896101ca3b2213cc24d001607044c180a91dc2058c76c81ef053a39e2126c0a91dc215e400083bb077a138c00581631d921acc3558ed901ca09342f284131cf207bc4cb871d12b109360058a590e3a25f2072c1cf1de902a600584e31de2130c05483f320aa2ac482340a989c6415400580a909ba3bc426180e5144a0fd41fc8cbd19722ac4411856b18061c843fd87d9079205342268352829b0d3415a845c81cb138c02884c31dde0d6c87784a91ac2058c1c18381036603946958948827f282c074c34d1ddd03064f18a2d0d4628aa054ceed1de202a4271800b09ba130c7648a25018228ec8778eef07f60fd41a68a0300a236d400584dd01ca0e1c1c582a3147607044f484e301d226c409f8a490d46292c29a892705ae05341e18a30829b054c3898517092613b41e2413f8016014416340e99b6a002c26e8ec90ae604fc52480e908e20d240a6871d12e504fe00584dd01ca162409f894906da291c24b879e827f3b240b1818b1db103960b181b302062522060c4e30986002c0e089e904f203044d880e914921a8c525852d01ca0e22074c00b00a2058c37682cb150a03a2072c46909c6130c512800b038227a402887db07fa3bbc24783f907f6039452586a30dd22922072c64b00161d5433189cf148e0984169824d0f5646143bb813f124e034407288d68183289400581c113d201441858a490d46292c296838908d21f6c06080c3083a0ff446b89031dde1d8427a83f90cc60ca4523438980a215cc8658349095232fa13cc00b038227a427180510ae611c40da8349095210ec151852d14961a8c524871d12e605344d882410ddd05362be857304620594322836d129103a64b98165129102a62718ec90aa23bc42618a251de2138c2618573061a3bbc1fd80511cf202a451d834d14062a941c4838d029a0a8a054c1631db23b8402880010af203ac05480e9054614bc09b8cbb07c2079c12280a104f2073470e455180161372271c00b1df5137e0e687a889af19ac88f8672899b0e8c82c8370898f)) (q (ReplayFast.packedGroup 6 0x15cc03c807b01fe027c31f80cb1aea09cc06b409f815201e403d80ff14d6036204bc04f015202d48de84ee80f701ec05480790246018400580510afa15cc0008115012e30ec29a82f9054612148aa80db02a20a846ba84af017614fc04f40bb809e02a403d8001022a002c04b8c3b05f214d405d91eb00a20a8c242857d00c201e42b9915502a235d42578121024615e41de87db07d2077c10c82a1086212440b18443004602d411c813d01c61d7c89780d5170a05f428940d5809e1a3c10a86e3059626842fc40bb8016025c054807b0002045429a82f900a20a8c61d8579009e0ef403c8121024601842be857303f20a840ed80d50cde427425480cb04fe48fc13d87b3017604f486c82150596380a06ac0a900f20484091804f0016025c03d8001022a14d417c81f903b60a8402f8051054615cc3aa827504e643bc06587db095e008c2d980bb027a436411c82150eda1b8a04bc0a900f631440278579027d01ee05480790246002c07e829b05ce035a03cc0a900160144062807b054602441c18ac5029601e2048c0a9000248f203dc0c7018a058c08e846b08d201ec819832a80f73ce4257854d08be08c402780a9001601442be857302c600042bc864b213a2994139810d0226090c85184d5028241d41dc85eb077e43642c485b3030a01ec78b91451f0101ee28885d101210186054800b00a2000403081d7012e01ec06a82a30e1a03d408681c1018a1b8406341c18afa12b4067866e81eb002c3ae40d58a6a149c13e407b809e02a40288579038201ec29782a3095a050409f407b80f607040548051028a0cac151407b8382075c030804f0152014406a827504ee0a4c0a28141001e0a8c257802301ea04f403d40d58afa058c12e80d50cd50a4e00580510afa15cc18c82730c8a1bb20e0c1d7012e0184054800b00a215f42b981630002043416686ed053e0a8c14983750c8a0ad413981c0856b0114149c57d05250a7e0eb827d00c215f429182938cd607a406e40978016025a13ec0a9001600040878115059a0a6a137c2e71975075e028800b061e1bba0abc0a9000202f4086810f14ca2262030c00b00a20184377411f81520514005816300020a6c12e8899022904260278686820b013c05480010af248aa061c04f01520004049c149010901e629180d880c30184054805102c6000416682c1021a044c294884880c30b84054800b00a2000437682cd0582043408985290cf60a8a027c07900c2024c027867f0186024c082807900c2013c02980a900a2058c2bc81df08f2042415184ab155a036406d8ca904be199434490d10bd10426049800108661fda061c0c30126041403c8061009e0144070c4a10545030e04980a9086e10cc21c90e9023d024e0278051012614ac25582a3080e0144049852b009e12ac1518433086e15cc03c8a870152002c090810901861d740ef82cb01c211cc615848e821302a4090807900c20144049852b009e12ac1518433086e014c6ba80cb05c2077c16580e11912123a070c07900c210e400f8163084604f41eb80d39bba37340c68e02812701e4030804f00a602a402880010af2036406d814501fe097c0498c450c720a8a049c04f00a601e403080a901b2036c12f8665028a2ab41ae841b086e042203cc04f00a20c9c03c80e080c3000403080d10152055c087810d00a2013c25c852b054610cc21c8057086e034c029800b16f6074c01c82cb076203ac0eb82c70125075e0548001019a09f41c18619062610048668b9282af002c3ae804f00a602f40308051097214ac15184370ae615f42bc80eb017e191c3548359183e16c410e85e880f30c2c03c82bf0209018607580608277305c4b340379122256c01b89a280c30d7402784b900a2024c03082e1017a04141518437086610e457481df023d041605480010209024e02784b90152014400080bf01260a8c082c1450a4a043a049c45f009e0fcc00580510ae600042a78437086610e47f3805703be00e404982cb0c661ba2049cd9b1cbe404c73240618152002c028857d0ae603340918b9500c101e6054800b028a0c2c06e82e70535018602780a9019a048c25c800b00a20004645806101ba096414d830b022a0a8c20284d480c3013c354858900a202a4066812300161bb4645884f0afa15cc86584b9000215e40a08145019e03fc151867314ea10dc21984390bca16c403382cb00f213240308f8880f315cc86582b51f6501860f681ef09ce0b5a027c079009e018411681050aba024c0eb8023027606b486c413b820a075c0498023009e018411680a90276050c0a085df0542436c0938157023a036a127c29306da26aa0abc57d01aa19ac327413b82c6013c030822d0126075c01181b10b12041400384910152002c00080d901ae129c242875519220554168811505e2032c0b190330c32055c07188330eb2295c49591790a4204ea0ebc061009e0414054839b0e362ab42538d82813f09d43244061820a024c0b1824f095a129c00f80610366192491f80ca80c30414127804f0bbe024c256801f0906129c2b98a87092216cc09e85e3019635cc695813d0ae616cc00f893b12a222dc445893312aa2d5c6918061085e082c171875f0f761cb404f803103ae2c3c498424f809e04142ae80930afa15cc03c80d901b6177c335864f04be16cc900407b8ae6) (q (ReplayFast.packedGroup 6 0x439c7ce404182c6380c7348f7b1e9a02340c5906a8073013c00580170a9e15e42f38033087610fc01c80db0d72030201cc017087e00cc21d804f0af217ac2f3800b0a9e371c33180c0806f00cc00580e8806703ac01980170a9e013c054800b00a200042bc8037088a10f404283b909aa04540878159057e01ec14d4037806e00cc00b854f009e02a40058051000215e42f580390dee10fc1dc84d5009500e602785790bce002c2f582f7002e153c3868663015201442be857302c6000405190090406412c654830501c21e1c08a810d09aa02f405f83b90c8a10ec3ae8215049e39ac75f8f4f1f46073410040378066005c2a7804f0152002c0288163000215e406e803722c210ec22083b90bd644c407084d5022900de01980dd006e09dc02790ef002e058c00085ff088a385c0429131014e058c8988573002e10f41a28445009e00042bc87a70bde0bcc1508d2503be02c402040378066037413b8245002e013c877854f0152002c028857d0ae6058c000857900a6179c2f582590d72105c1828215007244c483a8ca9014600dc07087870402043405e80bf0c8a432c37686e30492093c2e690008073013c2bc85eb03ce005c0548163000202ac37b82a1087e0294091810d021e2c4c0e9828905963d347018e691f4205847bd4037842a013c87781c71a9e3ad2019c01701520504067814301a203ac019831b0bfe014c00b804f0152002c028857d02c615e4337826d0bd6412c6548787009a10ec37782cb1d4e02a43c380370072395a01bc5790ae6000402783b901521e1c87780bd017e03fc1a4879b06ae00dc09d8165182a2b0c0dc8f46809b02a43c3804f21de15cc2d886a90c3206d402680bf01fe1e6c03b80610cad01de6a1889680c30ca402790ef0afa15cc0b1857900c2003431881cd0b3501864ff8a03089227ea026c04f0ae616c4877800b00a2058c377828f0472092415c8713107213d42b180950652423c15b81cf0b9a18c4502403381d6013c06890ef0152050c0678141002e10742be8163000215e470b8203006619bc0a882a104da17ac3d382a50246110421e86a9036a0ee469286190482077c11c80cd051e00e403b820b02360464124876b211e1c4c41c84f50e5a0adc0f2809a806702a40a08060802f013c026801701520144000857900f200cc151809f01ba045429380e4806703bc01940798066014462e80e10122013403c81510066027c06e8157062e0332048c04d009e005c01980a900a2058c000857909660a8c05f809f0122043c06e80e10a4e44c42f740798066014403c831306360c8408f8c5c80f3013400b804f0af2018456080dd0bde0bcc0f44061809e02a400581630af205140a1834680a7013c00585790bd6179c61d8ac0809b00cc02780a9001601440008579095a0a8c29785230a5a045463785ee802f00cc02780a9001601440008017095a0a8c297852309de012e6378114802f00cc02780a900a20004877804b096e0a8c0a480c309de005c10f83b30d622b040a8811102ae131409080cd057a207402d404b8066018402780a900a2000405d807900a612e4151850d01220524061811509de0ebc2938ac1009e02a4277804d00be15f4325867302220a9416280b70e260354071804b123a28344ee86a3076d01e605d8033009e02a4028857d000201e4337866b04ee31440a08b530dee149c08681110546049c079809680f3013c054800101ea01e40a3808880f303d4177807881eb00cc03c827704be07a205dc0bb009e00cc054800b00a215f40a08b53158231bc335852718b902ee07082ab00be00cc030804f0152002c02884b90546143409f81490b4e13bc17485e112720a6c15282bd00f2055432580b70e260354071804b133e2474506893b0176258a071c04f145a24844d38941017625aa06ac925148626bc4b889470177054c09c82e504d2083c42f40b7809e28ac5058a410097125402540798d6202a2019c0a900a201e406a80bb0b4e00cc09f82a309562ab2019c07900a6035407080a900a2000405b84ab00660a8c297810f062e32ea05bc0bb00f2058c02980d501c206c42d580b701aa0bac06c40b781aa03840b1807900a602ec0d7801f016e002c14d83830e1d0386005838c8177035403c805101760a8c25584b101b202a407e80c68177035403c805301ea035403c804f0152002c028809f01c213bc05d8c6e81c3027c070802301aa013c0848159073604f40538da281c301e40278051096a0a8c07080e30b4a1a1c082413f809e02a400580010af2052404284ef18de149c415410580a201e425a82a301aa014c07ac1551975038e02884b50546014c0278699090e0e72070c05100f212d415180d500a60184027801d01c21a6434d8487122a038c137800b0afa15cc000829b07060c6c15f82bd0c8e1d4c19f805a81c701e402884b50546038404f80d5009e02a4005857909de0d0463740e180a201e425a82a301aa013c054800b0af216941c780e1029213bc6858c6e81c301e402884b50546041406a800b01c209bc14d40e180a2000418d82bf057a354c3a940d58152000406a811500a2084c06a8079095612c40548001022a014c12640d580f202a402880d501fe14a407040d580a201e405dc0d90067148c019409f828a02a203dc2ed0bdd0136164804d0a8501e603080a90afa) (ReplayFast.packedGroup 6 0x3bd2082c3c7059d03a60fa81a2814708145f383b5229d00160028ed8806b0cb42c28150800b041401a8ef103a607940028ec901623bcc0968c75209a06341968efb1dde130c77a8c3320be028a002c1e5000a03a477841e583a6001477881e503d23b24054818d025a2b9c7778177a01a407c38185c502ee05d412281e719662b442f741e9820a3bca0f2c035000a074c082832d013e147a0e9cef1000a00d4082861101ea2ac41968585026616dc7798ec918ea41340e98ab10ad61c944138727031a3bec7708ef5098647542a486f91a1a2e1c70e41d383ca3b82082cec91de2001401a81d3156202c47708c75209a3bec08281e59dea46446da41dba09a05720ebc7272189021e0388471010e2e9490b41d38b060cb428f40e983a63bea01aceed000a00d455880e91de23b2477d81d31de616fc8e1904d20a206340b382af15ce403483b8bbf072e230465e8cb91dde0b6c103826107820fe42308ce681d303a477641d3a3b22302074c035000a2ac477880b103a6076c77781d701d20146261805083b702c477d84c323d633e41f9836107561f8481a85b51ded074e7648ef103a602c48e19035105e11fc77a40e98c1e03a478241d79e0e044478441d39dd6046c78340518ad61f343fe85b5208e0d348fe40359dda00147648ef100a200d4779818d1dea0f1c0848eee838f114c19d403580a23b2401a8ef0823f16ec7654035823e02a434e86191de606340e38cbd19723bd477083c7006a073c227816716b21f020e3c18d015231d42b5904d02ce30940e98549039e071a0e9d17f1dcd071e0aa8e7a813f123467c821110c6094c2ad4051800a3b24778809f00a107062328cf50085014608f86150d061c0c431866d08ea0914028811b1de901462c086831dc63b9c02880ba8003000469f41b980021292031c00100c5068600090a882fb00042d04163800235320b0c0010605056600083e482af00048c040fb800203ea0aac0012451054e00090a482a3000458f414b800240a20a3c0012331050e00090ac827f000487b413d800221d209dc0010e9904e600090dc826700042bf409f9de2027c08f412d8c123bda08fcef702223bd208dc1cf00e5046686a9230822316ec232861a82130d9c4208c570f8e0fcc412916b186103fe3d1907a81a7123467c859f10c502ee2dd87c7106211fa039c3c70b76082422f853d221e1b441188c2a800b3b640028ef880e311c44104005813603847788ec909ba042405880ff1df602ec3068ae7201a3bcc0c684c322e60cb4069807300023bdc824800506c201c2069c0611b6902ee779818d1df602ec77b904906c2034a07fcef10162183477d84c310461fec07f87051ddd042677880d59df6161423882ff0691030641187fb01fd01ce0d98db71b7a03046dc847d031a035432d407180e601c2082c2ff0a8103fe306847d0cc21bcc22e40bb81763bec2df8ae71de611dc777407195aa45a4297807081fb062c8ea40f580023382070ceed01c23be2074c4c31805038e2df847d0c9a1ff407140e1813603848e78ef11df63bbc072c5bf10461fec261847d01c721c422e8335072d038604d8ef11df616fc8e1903501a60d8419c83c71de9034e069835a81ab194c32c8b4d17662d2a069c3f31181030e1e3915a818341946dc40a38002028a05fc2310e7102ee302860b1e1102de1e381cf180618bc3559110816316fc2e18eea81570f1c2dd803508a633ba04dcef91de2183404d40a98b76170c77340a780021f9a051ce792052387204fc001065e1f9a04dcee1032e3bd204bc18b177d024606d81851a1101fe61486d3077e468c315400f8002161419680eb000a11c41a4879901960b14007407b86fa33e203cc001036a11c41c583871042485c0438505174a0a8c35b848b05a901de03b914c80c30dfc0304077905a46aa00acbff00290136000804d218d01ce8ac8073232d01868ac919700c201ce11482750361018600090c722d22b54244807080a70da42a24051a03e40341a98c2f02ed013e40987a0809b12348f5812d00fe2a92025c001218d012612d921e808311f41ed403986ce3ba201bc00119c900ce2de918c802f15a400b8353089611546718336802f1f443ea90350fca0cdc22787c0801f141c0248132801702b40d0801c80130014000c017009e02a42b98163006600242208445087a0d6c1a2801f0dee17ec0d9813d001e002c01b80011276222c4a080651b4e0d9c6d24001806e005c00484450066110400f804f01521bdc0008579087a0ee40b185fb036604f4007800b098e15cc1a2835b030226944fc889713ea01946bf4037801e002c00b8009088a00cc2208163003e17ec0d9813d009e02a437b80731bb5003e02780a9002e002422286f700661784007400b802e002422280330882058c00f85fb036604f4000804f0af210f41dc8573068a0d6c45e893313122614444858b134a0bf2004c033002e153c02780a9001601440b180010af2179c2f581e71b8e0bdc32591eb006e00e40a0826d077241d41018ca9088e08748748361046e1bbc165804101b6198c28c85091d4e0024069868e8013002460a83fb1f91002645c888d001224c2020c0170a9e002c12286b90a3201046d180b108ce24c2020c16300823fc47a18f79182a41ea020c16300823dac0bc8bf30f0a0fec8268f471cce))))) (q (q (q (ReplayFast.packedGroup 6 0x396c6418e550c1a065c0094277800e2c44100c399127a00220edc5c3040105d601d8f8d1f0e18341b98acd1f11004e63a801303b5012e13780ab025e05d4002802b009607a60158def1ca203ac0a0812103da136c556878d021d05d601d80ab025e001401581750b86012c7de81e502f706348ea417580963e0a07bc1ad01ed00ee05581e90056068401d415b8b86140201dc03b02b602ac0f4812f1bda3ebc0bd8f810b86062c0fa8e4f014b170c0a084c5014a0a240f3902302e907d68ea8c5b0c1a1df40bb8fb682f708447d6415b807602ac0f4802b02b609dc0fa836902d2170c12683bf078e0f2472b818b02422c2c02b81c30116403c1234169815605a472083c90eca30b20b4c18b02d2079c052c121029200ac0a08b530106043c1f980a5099605ec15141f583d202ac13c85c3031607a4055824d077e0f1c1e481f5065e08f20face5102822c2c0fa84c484f308447c1427782b604bc13783691f0a3f240c585bd039e21c41238fcd02ee1df2108c32f027d056e0ad8de10b8609341e38df484030f24126415b825e37c2047c475048a1ac201dc0ab03d2056c015803b1c9e048404780a103da05043cc84ff07c100ee0ad80ab03d200ac01d8f81001204bc01881cd1f660f34100415b8076056c2e181e9015609341df83c70792395c0f6c02b024244fa0c4c0eb1559056e05581e9005606240ad8e40831302ac0f4802b007600240978031079209dc7c4403b825e00ec7d74149805613440a4810e807709bc05581e9025e09e4015803b1ca6056e09080a10f0e015c0e183bf01d6084201dcd391a6a07340a080eb154a2b5423a8245221606140c48187232e00741b0808b06a6056c3e881ed0e7a413401e803b02d60f4c1588c7a84f304bc7c2427783b20802137c0ab03d200ac025812f1f7509865739047203e115c1aa424d99e2114c22d9038847b052c72b421181423cdc26d420187d6077c4b441f5851247ea0f4c12f0009037e23a836101bd078e6c291d51b1507060f1838522b2436c8cb40dfa32e3e7c8b440ab81be3a5409780ab01be3a8c75385bb1d4a06340e7816722661e043bf904d05121c9480c8c750e3e079c10c85c50e06217454840df815604bc00281c103d2063406f81ef0b86233410090530386099c392845b19d21f0206fc18d1f1216ec06f86150b8a1c0c0fa81e71c6a17bc2f8843721a24364190822d04223e0401a823d1f1508462dd83c71ab61e1c13c41f58b76063482986091f16114c22d8035079d037e7c6860d04721e0c06f8c331f02050c72041e99f9207a47c241c1815604bc7e380051f0e3f440f781f5039e09dc3c88231209a059c12381851be603ac8cf801d1caa022c80540df8b7633aa055c5c504de070406f8e951d4e328464e869d22863aac30a814701563a7a06fc3fb0b8a037c2dd827d049a09847c682111f0109362dd83fb078e331422c903e81bf0fec2e2869d1f1207bc06f824504fe3f6430a8703049a051c6598fd71f6611d41d2427f8b8609f20e0c5c504de04bc34e827f193a32847508e951a323a9c19780a71d5241f47558615028e070474f427f8b8a09bc097800504fe0cbc14982a503ea073c8a18791209a091c147829f1bf10a9619780a71f1604443828f8085270cbc0538f891fae1824149429f81a6147a149c5c3065e463409c826684ff3efc7c1827f0b7607d430a81470f2e3eb43e68725230d0a3e67e81f50f2e0cbc0f1813907e645fc5338e4e84ff3efc7c191431f8502ae08880aa84fb157c306913c84ef417437c426f825e3a8c0978f851f9200cc0e785bd0c0618343048a5f1f9a3f2c122870323dd09b6219841a84c307bc01983a308b2308a12fc1b121a5093e18d8f391e05093634182d5164219b20acc5c5065a147c01a8159217212f2124c60d0c123f7211ec60919fe2b2a02ec24502f2079c71a85ef086e017420d8525117d08e62dd8826846f17140a340c38b76030a100c1ef0f161e5c10042198c1a3aaa10ac331027104be01b812e842318540a3412f81f604bc764420b8b7a209a097c157025d05ee0778aad01ae11d4122823c825f0cc41038e1d0662081c0978ee11cf206dc0bd8ef300c636d20bdc1cd0316281c4584063871e03ac2a083d900c504be19882070412073473c8eed03de3bd42de83a307aa04bc26f817b06c206148cb8db484130cc47708207805e00220b4c18b06d205a40ba4201a0ee0e8c7e84033839e00ca0fcc331001107d60f783a283d306342de840e83cb18347e141d3831a14da0dbc1cd119903562e1856b0fb231d440a904d0e6a066c1b783710022475468f8d8681830f343e040b187f601c2054c49d036d01c62c28471036a0d241b08a72800b01c40028ee11d92096c04c8ef481370cb407a817c80e33be406a80051de2026c0548071016203047798efb1dee3bbc0208539048a2c5473c40c1a3663bec26180c11ddd01c604d80d51de202c40548071034716140da84710342003c1a4843b073a15540778fe90fd101c60da807106c20efc77d84c307521f8c80f914d1ddd035677c80051de2026c05480d51d9246cc058870503a63bec46086290345035604d8ef101aa02a20e9c37f06b6310438280eb003e304c24484390fb5068e57388251dee36d4779867703361662070c54722cd02a676480e1000a3bc40548ee10ef2) (ReplayFast.packedGroup 6 0x3eb42f883c71ab503a60cf80e91f123c5c2dd81051f16182408f81111f01047e7c4914f030a477c08f8e40820b3e248a780f518963e047c683c70c1a11f477e8f771f0e06a46f040e9a29e07fc2e18229046e04147eb860906023ecc2328ce71fa23bd40d480e9031d0c068a7818523be475472b4105a29e06140098c4b020908de2e28f2f05fe3cc430a87030cbe17bc11b83f31e4e119485542298b86453c0c280f518960bfc0828fd90c1a475477a82291cad04168a181cf1f6e059c3c1810485ff3cbc8a18f32833f453c7958f851f763f242de81cf05fe3f2c0cf8faf009a3bc20cfc609030a11940cf8ce706d23f1c0d48df085ff3cac7c28ef101ea3ebc30c85bd0d3a07041148e5285fb099c89c42db90c21c9407c40e981d205040d3834309890afe0e68e68845307fc83981fd069d075e0e781d704150026004921d000907ee23e864d0fb20dac6da4009814607ec16d800883f70bf40ff822920e603a40a082bf03f6446426282a105e20af458542db8282096c56a400980560024198814105b50bf60ff818f8282063a176c0cd09ee3442175c5250765063e01584ef0106063c0bf42db857e0b6c55242bf828200ac628810f057e350414d42e781420072114d14f03fe00ac82b82291e890b963078f8e85c7066c8ea42e1822a0c5c087424da12a457c206824d09060fc2153c369054d0b7e079848515590b6e29184d50aaa123a0e8c1d110bd0b5e01792388123096c0488d2085a3183c79a41c9887e072437b42cd827e068a163c42b0da6118a162c6090c1e3d6215ccf2b056f07e40178ec8805b00b400442a78dae15aa147c02f034109be67c848d04b62eb20f8c13500d1060e26a84fd021902a612d8d21030602a41f741eb8e8a01b208fcbff1865018608f80611e563bc419781391ca63e1403080071f9e183c66881cd02f63f1c8e9918d1d45047e0308f85065e3bc409c8e531e563d9c08f85690c12183c7e58fc903820ae47d741c1839a09c407c83d5106e1d0416385d8823f01847958f671f0a01841978ef10272018472982c51f91018608f8061000a047c197813903d607042e1832f027207c4137828f05223cbc22d845320750a461e48cf0851f0f2400382b7072e3f52137c5c3065e04e47128e55000e397430785490422383a0f8cfb11e4e393c8738007209a470c7dc41eb823e00140f58f8107920e5c78b80071f1d07ae19781391c81047e002811f028601d208fc0050422047a0dfc3c90b860a3a08fc11f0b860cbc002813904de3d8c6828d031d1a3c3471b81cd02b60f2475787810f2e05ac81e81bf04d207ac0f882a7223a1eb41cb829084df0cbc09c82cd003609bc19781391c4a0b3e8bb8e56859b006c165426f8556183413742cb8b863c9c727904504fd047e7c08f5b00363e34306811f1f1101d61bf807506190b1e1d6803e858b082c29b8727030a42bc65a42c18b7a1ab2030ccfd02de018215cc58506190ade0c6815a856b130c92942af879a0e5a0e0c32f027e0702155c3c90b8615ac8f287cd07e6337c5bb42a587920e5a14fc1cd037d0a4e2658a9084ff209c8ea8727030a09fa00dccf91a42096c00d83ee84df09bc799428f82b63abc0c2879704ff140c0bf425f804a13e427e913e84ab0f1c0f78314838f093c12f81c721a5002e12a800b054109e671681931b1d07560ea81d91e1509de0fb8f1c84df45dc7ec424d86ba43bc20685648457170408341f78b7616fc7aa41a5854207dc0d2406582be0f3465a80652131085e2e18f888403170c2df8f8e83eb164c72040e5839e1e043cb8167217e1be2071c60d01c5034e30680e4813f034c04f41e9804e2eea0cec2170339076e1888400838f0a043eb41bb88720b7a021c5bd008505a62df88ba820f09c441340b78b8602da07fc27d1e6502ae3048f56814b370c05086f6809740dc1d3403b82963922003c04b000e07a401d810701fe3e04727818d015604bc052800481ff00ec0f48007015604bc1b3800501fe170c084901f201a4624047906482131f1c0e38ae681ff04bc00381e9000a00ec08380ab1c8203fc0b48de0820f06340838f810b8607d2083c18d03b60f240848c7308fa3e3201dc1e9000e00ec055812f1f0e3ec42e1800503b639540838df303160292083c0ab028200ac01d814b014206ec6b880831fa60fcc0f38107030a414c22c8a7c820f0284918801d17f2301c8b0822b020d07a6003834b007602ac097816f1f0a3f1c7d7818d06ce07a47298025049a03fc0d9820081ff0504012814b014235c404183f303ce03fa126c12f1de107a67d781cd226a0f5460b41bb8c1a44f40b7847d229a0d541b083f309b648c40788c0b036105d62b4824c809b00ac0d04007800e012e055812f002706840158004800f02ac003801306be3eb2009c00704de00ec0558fb11f023eb47db818d0b86055430691d51c9d001e137803b015604bc0b780130096013400381b302ea1234624839f028200120bac18b000e3ef4588839902ea24f40c4c14b1ca10136055804b007606ec0aa81e9031a056c6c9848d031201320f4c32f001237cc015804c837702ac025803b025e3ef40ba81e9000905d60c685c30792439c0dd878105121c948d48a9080970d7c7c1401384de00ec055812f02de012c003818b036605d42e180050056076c13b815518fe)) (q (ReplayFast.packedGroup 6 0x1da08fcf87039e3f4203bc147003601dc01483fb0932080413e819b0346096c0a182fd1f12047c72041a384021d8c7f0419b840237d46f087791bf1051e00d807707f60cb40148147013606642e1827d1fb2047c16541999f123e342dd827c832b0fec130414780362ec46b78260813307347294077805201dc1478fc880ef026403b8029003612640278fcb1a6a3e143a38fcf037e050c72980b3839e075c29b8c29058e0a2c1468199032a0f44846409980520a3c6f840778052006c04c80b30b8a01dc0a3812d1f923f4401784d3212a457c62285830335051e2e2832d028e160c91a8fcd005e134c84a915f188a066e20883dd05460e2c7f341479f8e10247e9412d8c1a038610585370e4e061485783a280ef0dbc0cd81bf1f923f5c20480771fb102ce7c48f85212a457c20483f3077e0f7c7c68e41237602340ec87d10e7a00f204ccdf71be237d46f09095081216f41f98df9241a1f648dd409186a611d404840798fa60942029c3bf07e6418a027c28f0053006c7708e79000a00a40208eed1b6a0cc401b8e1d039a070477982fb0b02171c0a88efb1df217040fd4041869606d40d1836105f601e477c81ff10e100a600d80051b6a3b8477b80291dda143c02987cf1df21e0c6908037030a316c70e40299dee3b8400d8005034200a470e81cd0b8e013c77d85c12272091412d8ef90c2e01040a38ef2809f006c7708e79000a06840148e1d039a36d4046812d066205f477c847d01c23bcc2c187d31dea077c05985bd0a6e02645478871030a013a0ffc5c10b7a3f6a0fac3fb06d243ca0f2cfcb0a1e3eba0e0cb3f1ad2459a0dfc19b06e21334731877c833f3ee40538fb0832f16e47c44133866201ce2e38132803701cc7948073065e065c00c8f2b003604e47128f35055e3cba0cbc0731d91057e1e38fbe8147360c916884e80e701cc00d8fc51dde3e0c2e0815f1f76130c0cb8fad054a39440908139014603ac0058799233e117c1618ce92071065e7dd81111ca23f141cb83cd1f7d057e7e28f8322ba00dc1158e50823f057c8dc8592816b04e4051c0270242028c5a8884309aa155c27c85668147350414d82bd063607a2039c01b065e028c0398ead016a3a8c182860f0b8209fa05ac0371d5a183c1158e0e80e7047c00c80730146065c05a81bf059d02d6199819f00c2394c0e6808d1ee602d4729833307d6077c7e483d51515067e03082711be1065e00c80a3003601cc0cb8cd10c1e1c147d7827f1c9d065e3828fb880e701cc08fc03701cb0cbc15540738146039400c85c10c1e047c0cb8e5504ce01ca0cbc5c10c1e047c171827f1f8d047e03081971be10396051832f0036039472e8037055504460a1800481cb3f5400c81cd19a2018489c8dfb0336096c81091d48147028c00c832f055639047c282af1f1102a616b8ee08147006c7c74073918a459a00dc1f5003601cc794801900c23cac0cf82fe80e7006c794870500363ca403981ff01520442039c24d1d91006e0fa801b01463eb4072811f1f763efc6978d330d3a073c1e391431f8601cc7e0846503730cf4021c7cd0085047e17d8fc11a5e34cc34e8465023e010c7df411f8f9a047c19e40e58036028c0fa80e51f763eb47df81cf078e450c7e185c50e06197c16d81e707e6441c1ff40e58036028c0fa8fbf0b7a17241988fbd1f5a1a7407292350b0e186401b81c11ca1047e76f8eee81cb079416080371ca1028e00d8fbf0036028c7dd81f52286026c7e140a3803607d47df80f51f82182405185bd1f86409410590190f060e8c0f3817f006e06146198e5081471024777401b83ea047c00d8ea701463a7c8bb80191d45028e75381cf0b7a06e475191432272096c755401b823e0cbc053826f03ea006c1d08061033e0e8419780a31fb2183415580e480370c0c00d819e86070c0c00c8fc8860707fc18180191f8e3f340cd860d0a6d0c0e00c8df084df03d408fc32f03ea09bc1d0811f06063a7c0df83058556383a181c7050742018405483019d56450c75342ab8272001208fc26f0742018408f819f0e0a047c13783a100c202a208fc26f07420cbc0fa811f000a0aac7db81bf059704e472d42ab865e04e48a182cb037e395a138c3a100c237b40df8d9281cb039472b82ab1f65047e137811f03e9099620a901c832f0e8403085c304fe364a08fc70504920e8403085c3000a050c08f82fd048a03946fa8fd904ca3f42072c3a100c2065c0728df91cb61d042c9411f8492170c08f426f83ea00647e480191f960cbc2de8099048a09bc7d7827102fa3f32138c0611be209943828fc684df0cbc23280f91de21f3419e81390e4509960cd826484af184c24d424188be04843cc4239909e12cc8cf423787920f1c71742299c4e019479e41f59f060cbc1148f171f023a5400c8f8500c237847c485bb078e001409c81f51c821144895859283eb409c3e481390e7e07d2114ce95045203d47c58f8503fe378478b8005028639043048f890b261d0c11c4229849a3b820ffc01900c106a6120870e801703ac693800a833f095c137418f9ca6073486b91d482e73f2429b8f84823f09fc72c40a3a28645dc7db400981460022088cf1705fe3caa055c60d0155041613883c902e503a622f8ce68013487400481ff229e06140cf80e91f063ca47df85c32286073c7e180131c6a) (q (ReplayFast.packedGroup 6 0x1400c802900c201040278f351b863c5c66d8cd71c4a014c26181ef011a1fac02e86290021014e79a8f27056a3892025cf271b863c5c7128f2f046e023402540418032006c030800b0b0a449c0da843b06f60df40a184e1003201840d98f351b86014c71282650986023440f8a82803700d4794812f1e56006c0278041205e3c9c1488e24809f04f47644041809e006c02040538206370a020c041025e00140a1870500a602ac03a8f2d1b86463c78b4053865e027c28f404b83de1b2a020c0351e52012c0208f35058a16fc261806500d2470c39e8053072d01a60808f190f1e388a029c8270e4e15ac39282370451010602582c503ee010479281ef19ee33ec413918d2036414c83782a9041e11ec16982630f6d0106025804100a601961d080e480bb07ac686405391820e5c1df82c503ee209c393906f0ad61c948e1873d0e6a0fcc6eb805319e60fcc6eb833321de0d6c845848906c21f6c7498349032609e482180651e3d014e6e08d8f00ca3732008c08d03de1cec3a5906f0e4e0044036806908f645f4107819105ba0744278404b9e560064020cf29006b00d401cc00b1e1900d602582b9008200d41fd80f51e66183401c403580960ae402083fb006a006c02940358b8a00d425d8a9105123c5c79382551e5d014e38185c507f60e841a583ab18e21f8c23a900d10c632cc16a805c8097002c786804b009e0fec8178038809f04bc795404b80163c340978f2b1e5e16ec02580ab0329012e025812f1e560d2c0ac847510aa1f6400d902f0ad5012e16282b700520654795404987f6411a020cdeb1e6900e67938cc51e5d006e2dd8f2e8017002c01c8f350c1e012c79584c300823c9c00d8e8107f63c5c68687e320d2170c9028f2d0a723ccc7648cad0092079c6e180b5159201b201cc00b1e2e012c79580411e4e3a0400d85c50b860fec764835103fa3cb43e981a706860a84091804f0e06185401c8293235a34440be404f8b8603fa025c00b056d01060058e81003601047958f171d920fec0258f35098614e46868f330286096c65687e31c4a079c834806f00da04d40468ad51b85012e78b85c3013603fa020c00b051e3b2201cc7030c2a1714341825700f219b2014c1f704ee17047a5400b807200a400d80410096013c75690311d2a170407d8ea30986038c1528eab1c1e012400581271d4a03a43cc404f8072012c0148e9501f63a8c02780490601013e01c804b00523a5407d8ea30b8a07f469381a506021c0c30a825b04ae2b2a025c0391cf1010601c80411d3d00e600d80410072012c2b4845b08b231c47e481a3235d012e02580370c1a15a422c8453009e446c133836721c6092481082fb1fa5012e2b48f81208a1de47d94039808200a400d8053008601c401c8fc907f609f49028fd900923f4201cc039039e03e439280c30086438c0b98fcd030a152c43840399f0a012c01c80491f0d01c602181951f5d014e198805305ae3bd2029c037009e0cc42de82d7020e3872027c3310151010602780411d4e15a410c87791d29013e0208ea71d2a082c0e785370e4e06140bf81e714c632d475180371c1d0106020801b00a615a402780f501620702029c0410c0604cc2c2804f8932026c12440418082006c02781430086065480b9019031e3e12027c0fb0081010e02185bb042d010e8a88fc88083006c02180410009010e0218004809706647c24043805200dc0218e1d1dc203ac8ea824f09e5010e77a85bd1dc101060208ee08053012c021801b005245d474f83a11b4634644388eab0212407c39b80908053010c0258da30052013c75684c30b7e40c4753856b0e4a050c74a80c11c1d013e196801b01ea1714754902b1d2a0354752858302a63aac83e8ea68097010c75180290036368c02791751d3e012c01785c720623ab415385c11d29012e0258e9e809f010c0278ea280974254029915e808701c400d802900860fec03b80a71f660da47c485c3020a012c13e8e57077e3f6458581c321c5029e2dd81f504fa3edc3bc8f8080ef37b46fa8039078e16ec13e8df322b637e43f09035105e409c23f84651bed010e0218fc91f0a04b42de81cf21c63f32021c0430c3201c400d8029066200bc2e38077014e02cc1b4819701c23f6c30788710d5e3f64880815081c3065c1b485c7066203842e383310c32183c357819f02a204ec88a811f21c5067e1b488711f1a03e401b87cd1552396a070cf8f10e206fc7f0813b1fa902ce6fa84211bf6066c8e19017209a406486f8de0814f3ecc0a380e11f0101de198869d014e42548af83f3077e01dc62b8f871fa2047c09685bd21c63f4a03bcded1f66067c0df8f808087006c014807100ee010c0598fcb1f5e3f247e7849f08ca16e464b80b51ca502ce2e380b3005e12640cb82a6816712646948fb91f663ed42dc8f81037e02cc01b8e4e8087006c34e81b91f9634d469c8fc903ca010c7c241b9803642548af83f3077e424c7c08fb3025a16f40e790e31f6d01de6f88df51bee37b423281b9084237ec3698c9700ed06e66328c690d3a457c6f083bf037107063078fce828f183c7dc4077806e364a038c01b00ee051c07a83fb040201c20a3c0770b0a051c19281610b6e3f240d1c7791f09051e00d802900ee051c0da8361032e21c407d8fcc832f07fc0cb8f8e8337183c6fd414781ea) (ReplayFast.packedGroup 6 0x2fc48f983bf06c2046200dc0151e52001c8ae40179e5200560368017003600540128037202e40640fc802f1c3a39e40e6917c804b055c00ac015000a00940188c75209a15ac3fe8725000e009c0908091007e3a8c7568c9d1942368c05b84c3118201741fc8799006a47d2012c025231a012404c40259d4600f470740158076001401281c3002a31d4826856b0e4a001c585803f077e37c403b8dfa804b009488882890242303201dc00504ce001c01d91108057364c1488df0803700ac01b801b002e001c0368051009a2ac2028c00700c6001c0e0902100a201a2026c017000e01b4015804d00c7073c034404d800e40840a0804d03360284043806505be023c37b404d809a276a028c3c70236023463e8ea48057006c00b800700da00ac028806f206206dc03183310c0601ca037c1570057001c0e080510792073463e802b00c7183c7ea402ba042046c034401b802e006c04980370662055c1038e1d039a463473c401b80da005c049856b18ea1f34826802b00363f2c0318ea30b6a00fc1b091571be1018e77880270121006e0368017012600ac002800718ea41342b5803f00de009c090809100c63ab400d8ea880c731d48269017203201fc03181c302ce05c4531406f9bf6006c6fb402ba02e4064003806f1ca6073414f918d05123a8c0158ef080df001c024803d1cba02dc72b404995ce403480b90190ad61c943a487d903de46341fd80491a3e456c83f847b116240f40e581c500de139428a836506c60b4c1318c8318fe1dea049c017000e126200bc2b91d92024c712806d002e0044573826107e601340524093802e0a440364017856e3cac764806d0126004400b8dc306d201340844017802202840f683bf002e0d848ac4093856e01b4712902f1e560f24168860d002e3ccc1b083671e5a306c0c28f2f02ee02ea048c121202e40642b5874903de463483f81c305120154262808b03e100fe0c58369017e057201ecc75209a15ac3928741039a475459583c9007a00fc929824702d6061c1fa809d09d20ac41e58094811f102c216408d83de0fec640406d80da003c74f80111f66001c0a3803280f307bc8c6816520a501b603c800f1f5a055c7d780071f72051c41388c120de0fcc776806d02822d4c6f6900715a901b60c58ae7012e414c80f806c810f137412f806509a901fe5738bbf203e40340c281792462079c1b081e080db091403640738b0201ca03cc00f1e4d01de2df831c80eb0bbc6aa407186d23ba2026d01f009a023c1b54065804e028420c809280c700948384053879a31d480b8721105e40640b440518c1e3972027c7c51551013680f900d04d64102025c2ef15a900ee144802a805b0484013924516a100ae628802b0282303409284d50a462a9417540299d9e018200ac0a10f0d004e573900d0ad61f645e080df1a3d003e0078007025e012a007c0291f12005401482e5009e004c016819700760134147800e809b05bc0ab828f01d6071a01dcc75209a07cc6198e40805b00dc009401580520b940278013005a018c0cb8e41002a3782016c2151dc100a601d8069009e00a401d8013065a00b47e88ea7032e152201dc04f002600a401d8157006616f401b8ea502f6383a01dc499204216140b040298052018c0094029805200ec009804f032e0cb4026802d1d4d0136413906f186a22c2014c013009e018c014803b8932021c8104029839e00cc1058783048e0cb40168da2802700a47c4801300520b94029804f0e8e31d4826832d00760634619804d1f0a31d4826818d18660cb42618f8320be3a540a58e40809b393409c8eea80773e547cd8fa70986413c82f803b1d3500a6009874700a6013c196802900a2449c1df80690ad61c94032817b0a92013402e8fc880cb3fdc02e900280a3013c0298747002600a424c8747065a3f440bd8549047a3a9a026cec5029639ca014c051036a449c1b083bf005245740e08ae5009a40c2014d127077e06d41b08471039e31d4538904d102a1b44014818d02da166411886750c85014624c81d3005300cc1968ea5027e3bca009c0131f12004c17280530b061d1c7c18029065a3e147c784c302960142014ce9523363e12009c013071e150425f846d022201c41f64013809e014c3a38029010e06d41b09127077e004c81080751f7e2b9c80f8065229a3ff203ad02118ea41340e78033048e368a014c74700a6013c00984990b0600a47df8fc90ad61c94573901f18ee3a9a038c43f22b101b60f3911680cb15ac392805d09d64042014c8270e4e31d440d904d0b0616240e78033048e36bc6d88c5f1b520b1c61480290df210a4106823504660dda029c0190e0a013c3a3806100a60b9408881f318ea41347208c331f11014e0888705009e019402980698c1e3f6a029c06100a5019608881df02de1c1403081b3009e073c0298499033611c408184531651014e3a3832d00a601940348d8523aa384a034d18d0a920afa032cc75209a073c019824703c5017626187c080a704fc0024051a09e3902027c32d002200b4025404d865a0b32025c005009a004200dc5bf003501062ae81c880130024005403989f2136407d84d4806b109c0a640298c0e01fa008c0111d01006e3078050802300e401a8f2900323cac00d801101ea3b2400c8061065e04e402540118022006479540118032)))) (q (q (ReplayFast.packedGroup 6 0x2b401487090e16000c15081a902561c3c06390a30216016a00fc0290e160074056801f0e12001402f802b0cd200842ed402b80521c2c00e80ad003e001402f80d717460086034831f233d007e2bb8025005617ac002805f00121bac13a827b00a2035a00ec577004a00ac2f5802900120cb42bd832f00421104017801f003a0e5448a86eb095209d433740218aee009401585eb00521c2c004832d00060cc4896804300420a840d88d250bf60f9c09884ff00aa0c7c066402f8aee009401585eb00521c24196832f0006110425b83950bfa405422082a30006042c283805503ba0b0c066402b80521c24385800500be00240018203043a086c01580ad0042015402c84b708764492002c0250026002474680a10dee0cc40024029805e00a4012857701d6017401585eb0bfa012c17c82f315a9012e0758009065e012c01183930ec2036c552825d04e601468cf8ba28097002419781ad00c60a843b0812b0239007e00f85a9003900ae00482f7040602b44634029801200942bb85ef0bce088489880290405009600980091db200941978577066200ac05780ad014206ec20d81370a4a012c0788d788097000c025402b804a000c7a28025065e000c2bb8331024200ac02b8a5b04d9012e17080dc80870084140801e802f005c010402b82420cbc198804d0a4a00ac057917a80570cbc001805701061d5a012c009065a0cc403280430832102c01281ed00560f9a021c00900ca012c10180ad065e0cc485c801100121794009857b000615dc1018ca9043a01443c38055003a00841c8824b064602f4367804280cb0cbc001833105ea06ec0408533195223b420d402b8aaa00aa026c0032485010e19884dd1db6010a012c01300123b62009c031002a004c19683311f023c5c00382e5004a0904002402f81420024197800301d60b9c26d8063095233642478d790109004e008804d006203ac01d9021065e0cc4032806d00263eec7e788711de2470c1b0919f209a35940114013865a0cbc0338031065e0cc480b80130fca00bc0af807680db00c419783311f86004c7e640679f5a14e47dc4065865a0cbc1988ea31d423a7c75680d31d55017600480eb00ba018c0328caf17f209d400f80ad03610196004832f180a0c1c00f80cb015a416a031d16924e22a9202ec0eb065a0cbc7cb80230a9a12a42578d830bb50136004832d0af60cbc026830f06220c4c12c805d048645a456a848505f219b434181b11f2d0176026825900ba00240268311062601940d8832d0af60cbc2b8806700c61912033c009009a0c4418981b104b20cb42bd832f213a3e5a032c04d061e00ec0328c2b055a1bba032c04d04b20176196857b01d6032c062909d1a35013602e804d00ca017403682a10586019a036c03b0af6000c12980f1009200cc13d80db00fa053c23a87b3025201b402d838109f2044a036c27b00460d840e18231007600440b58031065e1df4826901f18ea0d4c8ae40698af6019403382a104a60124019823f01ee01f40a780a302162c2a033c0eb065a000c1988319035204ac6ba805500ce016a032c0eb0e1e0a841298049050d01360268065065a0cc40758d830f0e2c2c033c0af09fe0f9a032c05d00120cb4197806500ce094c07581b10bb615347c940678af603745d0867280cb0174034404d80ba0134032806700d3122c242814f01d60024196832f1f26035c12981b080cf15ec07585db01b2153429a84d680cb01340e1805d00760024196857b065e000c1988065054206c416482bd021a210c08984d50aaa1a6c7c980cf01a219ba032c32d007612642bd832f04a603c4024866f090a3e4c0c28031190e0042026c05d065a15ec19780650542094c07880490cde01f406b8485029e01347c9406580ba00ec004832d0af60cbc2b88319058606c436a8063a49a3e5a02ec0ad00ba088c073405d815a0c6c02e803b0006016402a850700ce01940d580630041019e198854d01e6121426a802d0bb50196056800300b20cb4197842522b1018e1968003066208bc02c80550882141c1f3405d865a000c198805d015a086c10e802100b20154283843b07cd0176004820280a30cb41978003015a086c010842500b1013613d919e80930cb41978283050a1a343458f92808726cc4a5816512e900fe018856a807b00c4882403b800e004200dc01b1ebd00d61128f44806709cc9344031806216f402180fb1de900c61048042805f01847e2402b84be10b2014c2f515a9006e78d80071f3100663068f6e802f019c02c4015802a006400b801b0052209c3c18015005e00ac0c5815d23aa01e4707813d1cf100ae030832f1b6a04e4015402f802e006c01488270f06001c00a802f048e0554133402f80c237ec6f88397079205546c94029802a006430780170036001c00a80610336062c014903109be3bec09e8e5c8053001c030819b03160704307815b02aa397200dc015001e006c09e8eec8037003c00b80151c9e006c74f84df03163bb40148dec8037003c00a8017000e051c727817b1f62006c8e98dec8037005c0078e4f000e051c07e4017802a00441088ec8802b006c00b802f002a00d40188ea100663efa01ac01b002e209c393802f000e00540e681bd231a079c14e8ea080630cc40c4402f802a3eec00a8017000e3f14036801b016e3efa012c8270f06) (ReplayFast.packedGroup 5 0xe0018f82804f0a3c76c401d9ba60dc47b4401b8c123db2009c0011c6d004600a8f84800700547b24001803a213c0088b0b00261e1c01480270242006c0878053000613141c680b909fe0a8c267800107cd007601480030022014c58587870242009c00e84f905e20a8c29484c507020c4c0ed8013011202e2014c00300222c2c2a68239007200760018b51057600b2001c01100a62c2c00184f909a20a8c00e87db00a900760088b0b0006134c02984f907cd000e0138121021e006c0a18002803700440298b0b109e08e427f82128007009c090810f00221e1c87e80030ab2087c11681390aee06ec2f5400396a20a5c14a80270242043c0088053161613fc001824308d60a8c1f385332129000e0088b0b09fe0c8411f81e908e6000c2a68162802311e40188011038600240908027002604f400d8135028a00cc18d8319057a354402681af16a208e422f8d7d09760a8c0d08139006e15c426a803b1ece3a347b283fb003a1f8c3f09069209a01ac0b3808b00ae0efc21e881d005216c40c0403380660024023801b006232a4090824305421fa40278227028a253c09e803508360a8c27c8041005900d62ab8433008200d2023c01b028a004c004803119520484013884f233e08e46be80ed05460a8409c804f044e15dc21985ea806b1354016401b802600240188ca90242009c262810f05120af414d84bb09a61b1426584d100763d9c00d8239054601447ad401b898a0af400d80338642077200dc0310012131415e829b00763a340138121021e134c7b384d109961a7425d8289027a004c12182a10fd2013c11282a309820f8c7b0801b1ba201c47ae4031804e00c4161814100660a840238034808317142f54031909e00c42378239233e04840138c0d028203b415e829b021e0d0c0a4804f00820a8a018c141006101560778d8280a71e1c21f8b0a80a313041cd84390bd9013e090802700ae08945854023a09a008a026c12b0f323544066403182960484176804c802b00c400a404b8062013a024c03100a501160188194808700c414f402f80620a42015c0311e9100a60189038804b00c44134023806231d2010c031202d007e01885d6803b00c41d54017806206f2009c003027100160188c0080070024196857b000615dc1988013004a00a4002805f003a17bc2f38221040644c417a807505d219cc022848b003e1b3c4e084fb05b2107c15180af002d007e0018331003e060c26e401f8006045476c401d81d600a4010825300521c0c385802106320a6c024801f004600740568709000a017c2bd80030cde0a6406b8ba303ba04a408984f900b5008600f8023003a)) (q (ReplayFast.packedGroup 3 0x1a9c2f88f711c6a0062005c00507aa07543e4833d0056002c41a874107aa1f2419e845f03aa1dfc0b582310672059c84c90fb001a045c0648dd280171dfc0b5816704d20f543e483390612007c1598795108e1e9411d400583aa00d400183d5007e00840128005007a1d04414878306c2007c0b38269033a0fdc102800a806b0f540258021004a001401e88290f06007c0b38269033900be0178031804e3d9a017c031000600bc01a8ed91ec60cb409f8045001500d601786090c1e3db47b1803381ea3dc2017c3c902ea00ba001c009000500c60098ed88057187430f802a8017002c746402d802a3d8a014c0151e19) (q (ReplayFast.packedGroup 2 0x1c104800f00023e047c78e41054a0042000c0011dc1000e7b580031eb6001401640038016000c009807b0016000c0138061001a3d6c011801c802700c40068f5b1ede450c7b880491db2050c71b400d8036183c019400b869600ba002ced900263d6c00283d503aa002c80c8829002e010c184801f03ce) (ReplayFast.packedGroup 0 0x6005400040038012000c00080090051000678b80090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34951 : (runProg 6 (evenMask 217) (s34951,get4 s34951 0) p34951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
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
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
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
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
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
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h67 h74 h75 h82 h85 h89 h105 h115 h118 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u41 (R u9 (R u1 Z415 1) 9) 41)
  have u11 := (R u41 (R u9 (R u1 Z421 1) 9) 41)
  have u13 := (R u41 (R u9 (R u1 Z424 1) 9) 41)
  have u25 := (R u41 (R u9 (R u1 Z426 1) 9) 41)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s34951 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z3710,(R Z7834 u118 118),(R u65 Z29 65)⟩,⟨(R u119 Z1194 119),Z4568,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z2002 u55 55),Z5741,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2892 u118 118),Z6857,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z346,Z3974,Z346,Z346⟩,⟨(R u96 Z1456 96),Z4784,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2214 u11 11),(R (R Z6058 u25 25) u89 89),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3078,(R (R (R Z7084 u25 25) u82 82) u89 89),Z3078,Z3078⟩⟩,⟨⟨Z652,Z4166,Z652,Z652⟩,⟨(R u32 Z1630 32),Z5164,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2386 112),(R Z6404 u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3236 u55 55),(R (R Z7448 u13 13) u118 118),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4370,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1850,Z5458,Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R Z6684 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3495,(R (R (R Z7633 u25 25) u85 85) u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3769,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1236 96),Z4618,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),Z5785,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2958,(R Z6945 u13 13),Z2958,Z2958⟩⟩,⟨⟨Z380,Z4022,Z380,Z380⟩,⟨(R (R Z1517 u85 85) u89 89),Z4875,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2259 48),(R (R Z6127 u25 25) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3108,(R (R Z7119 u25 25) u89 89),Z3108,Z3108⟩⟩,⟨⟨(R u74 Z702 74),Z4222,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1652 96),Z5312,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2411 48),(R (R Z6476 u85 85) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3320,(R (R (R Z7507 u82 82) u85 85) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z1021,Z4432,Z1021,Z1021⟩,⟨Z1871,Z5484,Z1871,Z1871⟩,⟨Z2669,(R Z6736 u85 85),Z2669,Z2669⟩,⟨Z3566,(R (R Z7673 u85 85) u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z275,Z3829,Z275,Z275⟩,⟨(R u74 Z1352 74),Z4686,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2073 112),Z5863,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2994,(R (R (R Z6971 u25 25) u85 85) u89 89),Z2994,Z2994⟩⟩,⟨⟨(R u74 Z501 74),Z4070,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1549 96),Z4923,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u41 Z2307 41),(R Z6312 u13 13),(R u41 Z2307 41),(R u41 Z2307 41)⟩,⟨Z3143,Z7161,Z3143,Z3143⟩⟩,⟨⟨(R u75 Z761 75),Z4282,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1759,Z5382,Z1759,Z1759⟩,⟨(R u48 Z2462 48),(R (R Z6512 u25 25) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3378,(R Z7533 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4468,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1925,Z5508,Z1925,Z1925⟩,⟨(R u49 Z2699 49),(R (R Z6794 u82 82) u85 85),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3619,(R (R Z7702 u25 25) u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z308,Z3869,Z308,Z308⟩,⟨(R u32 Z1414 32),Z4736,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u41 Z2138 41),(R Z5973 u82 82),(R u41 Z2138 41),(R u41 Z2138 41)⟩,⟨(R Z3025 u51 51),Z6998,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z4116,(R (R Z586 u10 10) u11 11),(R (R Z586 u10 10) u11 11)⟩,⟨(R u32 Z1580 32),Z5093,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2348,(R Z6363 u82 82),Z2348,Z2348⟩,⟨Z3184,(R (R (R (R Z7423 u13 13) u25 25) u85 85) u89 89),Z3184,Z3184⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4326,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,Z5427,Z1818,Z1818⟩,⟨(R u112 Z2483 112),Z6569,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3437,(R (R Z7573 u85 85) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4518,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1959,Z5631,Z1959,Z1959⟩,⟨(R u119 Z2822 119),(R (R (R Z6818 u25 25) u85 85) u89 89),(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3661,(R (R Z7732 u25 25) u89 89),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3733,Z158,Z158⟩,⟨(R u32 Z1206 32),Z4578,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2010,Z5748,Z2010,Z2010⟩,⟨(R u49 (R u41 Z2901 41) 49),(R Z6887 u82 82),(R u49 (R u41 Z2901 41) 49),(R u49 (R u41 Z2901 41) 49)⟩⟩,⟨⟨(R Z352 u67 67),Z3984,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1466,Z4802,Z1466,Z1466⟩,⟨(R u75 Z2233 75),Z6068,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3086,(R (R Z7090 u82 82) u118 118),Z3086,Z3086⟩⟩,⟨⟨Z659,Z4182,Z659,Z659⟩,⟨(R u32 Z1637 32),Z5176,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2390 112),Z6412,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u119 Z3254 119),(R Z7487 u13 13),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z991,Z4386,Z991,Z991⟩,⟨Z1857,Z5471,Z1857,Z1857⟩,⟨Z2628,Z6712,Z2628,Z2628⟩,⟨Z3501,(R (R (R (R Z7638 u25 25) u85 85) u89 89) u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3793,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1244 96),Z4638,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),Z5807,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2967 u50 50),(R Z6950 u82 82),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z386,Z4038,Z386,Z386⟩,⟨(R u32 Z1521 32),Z4903,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2273 112),(R Z6152 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3114,(R (R Z7125 u25 25) u89 89),Z3114,Z3114⟩⟩,⟨⟨Z706,Z4238,Z706,Z706⟩,⟨(R u96 Z1657 96),Z5320,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2431 112),(R (R Z6493 u25 25) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3331,(R (R (R Z7513 u25 25) u82 82) u89 89),Z3331,Z3331⟩⟩,⟨⟨Z1025,Z4440,Z1025,Z1025⟩,⟨(R (R Z1896 u5 5) u33 33),Z5492,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2673,Z6740,Z2673,Z2673⟩,⟨Z3575,(R (R Z7679 u85 85) u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z282,Z3842,Z282,Z282⟩,⟨Z1378,Z4702,Z1378,Z1378⟩,⟨(R u41 Z2084 41),Z5868,(R u41 Z2084 41),(R u41 Z2084 41)⟩,⟨Z2998,(R Z6976 u85 85),Z2998,Z2998⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4082,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1559 96),Z4957,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2330,(R (R Z6332 u13 13) u118 118),Z2330,Z2330⟩,⟨Z3153,(R (R (R (R Z7400 u13 13) u25 25) u82 82) u89 89),Z3153,Z3153⟩⟩,⟨⟨Z765,Z4294,Z765,Z765⟩,⟨(R Z1763 u66 66),Z5396,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u48 Z2471 48),(R (R Z6528 u25 25) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3388,(R Z7543 u82 82),Z3388,Z3388⟩⟩,⟨⟨Z1099,Z4482,Z1099,Z1099⟩,⟨Z1931,Z5537,Z1931,Z1931⟩,⟨(R u113 Z2724 113),(R Z6798 u82 82),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3635,(R (R (R Z7707 u25 25) u89 89) u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3875,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1424 32),Z4752,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2177 74),(R (R Z5987 u25 25) u89 89),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3044,(R Z7022 u118 118),Z3044,Z3044⟩⟩,⟨⟨(R Z591 u10 10),Z4130,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1600 96),Z5107,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),(R Z6372 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3205 u118 118),(R (R Z7431 u13 13) u85 85),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4336,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1822,Z5435,Z1822,Z1822⟩,⟨(R u49 Z2499 49),Z6592,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3454,(R (R Z7582 u25 25) u89 89),Z3454,Z3454⟩⟩,⟨⟨Z1149,Z4534,Z1149,Z1149⟩,⟨Z1972,Z5662,Z1972,Z1972⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z6823 u85 85),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,⟨Z3668,Z7747,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3759,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1215 32),Z4590,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2017 119),Z5753,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u113 Z2921 113),Z6892,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z357,Z3998,Z357,Z357⟩,⟨(R (R Z1489 u13 13) u25 25),Z4809,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨Z2242,Z6092,Z2242,Z2242⟩,⟨Z3094,Z7101,Z3094,Z3094⟩⟩,⟨⟨(R Z667 u73 73),Z4198,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1644 96),Z5189,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2403 48),Z6448,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7495 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z997,Z4402,Z997,Z997⟩,⟨Z1863,Z5476,Z1863,Z1863⟩,⟨Z2648,Z6718,Z2648,Z2648⟩,⟨Z3517,(R Z7644 u85 85),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z247,Z3811,Z247,Z247⟩,⟨Z1307,Z4654,Z1307,Z1307⟩,⟨(R u48 Z2050 48),Z5816,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2983,(R Z6956 u82 82),Z2983,Z2983⟩⟩,⟨⟨Z398,Z4052,Z398,Z398⟩,⟨(R u32 Z1531 32),Z4910,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2280 112),(R (R Z6293 u13 13) u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3120,(R Z7132 u118 118),Z3120,Z3120⟩⟩,⟨⟨Z717,Z4254,Z717,Z717⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5326,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2435 112),(R (R Z6498 u25 25) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3339,(R (R (R Z7519 u25 25) u82 82) u89 89),Z3339,Z3339⟩⟩,⟨⟨(R Z1037 u82 82),Z4450,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1906,Z5496,Z1906,Z1906⟩,⟨(R Z2677 u115 115),Z6747,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3595,(R (R Z7691 u25 25) u89 89),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z289,Z3859,Z289,Z289⟩,⟨Z1395,Z4718,Z1395,Z1395⟩,⟨(R u41 (R u9 Z2090 9) 41),Z5872,(R u41 (R u9 Z2090 9) 41),(R u41 (R u9 Z2090 9) 41)⟩,⟨Z3005,(R (R Z6983 u25 25) u89 89),Z3005,Z3005⟩⟩,⟨⟨(R u75 Z545 75),Z4092,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1572,Z5056,Z1572,Z1572⟩,⟨Z2337,(R Z6352 u82 82),Z2337,Z2337⟩,⟨Z3158,(R (R (R Z7406 u13 13) u82 82) u118 118),Z3158,Z3158⟩⟩,⟨⟨Z777,Z4302,Z777,Z777⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5413,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z6536,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3394,(R Z7555 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z1103,Z4498,Z1103,Z1103⟩,⟨Z1940,Z5599,Z1940,Z1940⟩,⟨Z2754,(R Z6806 u85 85),Z2754,Z2754⟩,⟨Z3642,(R (R (R Z7718 u25 25) u89 89) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z328,Z3879,Z328,Z328⟩,⟨(R u32 Z1432 32),Z4760,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2182 74),Z6008,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z3050 u115 115),(R Z7029 u118 118),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u75 Z599 75),Z4142,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1604 96),Z5122,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2362 48),(R Z6390 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3210 u118 118),(R (R (R Z7436 u13 13) u25 25) u89 89),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z941,Z4346,Z941,Z941⟩,⟨Z1830,Z5441,Z1830,Z1830⟩,⟨(R u113 Z2509 113),(R Z6609 u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3462,(R (R Z7587 u25 25) u89 89),Z3462,Z3462⟩⟩,⟨⟨Z1162,Z4548,Z1162,Z1162⟩,⟨(R Z1976 u118 118),Z5704,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2840,(R (R Z6831 u25 25) u89 89),Z2840,Z2840⟩,⟨Z3680,(R Z7782 u118 118),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3763,Z186,Z186⟩,⟨(R u32 Z1221 32),Z4604,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2023 119),Z5764,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2946,(R Z6933 u13 13),Z2946,Z2946⟩⟩,⟨⟨Z375,Z4012,Z375,Z375⟩,⟨(R (R Z1513 u85 85) u89 89),Z4850,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2249 48),(R Z6116 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3103,(R Z7110 u85 85),Z3103,Z3103⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z4210,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R u96 Z1648 96),Z5214,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2407 48),(R Z6456 u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7502 u82 82) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1003,Z4418,Z1003,Z1003⟩,⟨Z1867,Z5480,Z1867,Z1867⟩,⟨(R (R Z2652 u50 50) u51 51),Z6725,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3525,(R Z7659 u85 85),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z267,Z3823,Z267,Z267⟩,⟨(R Z1329 u25 25),Z4670,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2065 112),Z5855,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2989,Z6963,Z2989,Z2989⟩⟩,⟨⟨Z404,Z4062,Z404,Z404⟩,⟨(R u32 Z1535 32),Z4915,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2287 112),(R (R (R Z6305 u13 13) u25 25) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3133,Z7143,Z3133,Z3133⟩⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z4270,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5364,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),(R (R Z6503 u25 25) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3357,(R Z7523 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z1044,Z4458,Z1044,Z1044⟩,⟨Z1920,Z5504,Z1920,Z1920⟩,⟨(R u49 Z2686 49),(R Z6787 u13 13),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3615,(R (R Z7696 u25 25) u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3863,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u75 Z1405 75),Z4730,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u41 (R u9 Z2099 9) 41),(R Z5934 u118 118),(R u41 (R u9 Z2099 9) 41),(R u41 (R u9 Z2099 9) 41)⟩,⟨Z3018,(R (R Z6989 u25 25) u89 89),Z3018,Z3018⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4104,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1576 32),Z5080,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2344 u105 105),(R (R (R Z6358 u25 25) u82 82) u89 89),(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3179,(R (R (R Z7412 u13 13) u25 25) u89 89),Z3179,Z3179⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4314,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1812 u115 115),Z5417,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2479 112),(R Z6552 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3432,(R Z7565 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z1114,Z4510,Z1114,Z1114⟩,⟨Z1951,Z5617,Z1951,Z1951⟩,⟨(R Z2759 u50 50),Z6810,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3649,(R (R (R Z7725 u25 25) u89 89) u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z335,Z3883,Z335,Z335⟩,⟨(R u96 Z1446 96),Z4773,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u41 Z2200 41),(R Z6045 u82 82),(R u41 Z2200 41),(R u41 Z2200 41)⟩,⟨Z3060,(R (R (R Z7071 u13 13) u25 25) u89 89),Z3060,Z3060⟩⟩,⟨⟨(R u74 Z606 74),Z4150,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1608 96),Z5157,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2376 112),(R Z6398 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3232 u55 55),(R (R (R Z7442 u13 13) u25 25) u89 89),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4358,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1845,Z5453,Z1845,Z1845⟩,⟨(R u113 Z2517 113),Z6628,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3467,(R Z7600 u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u119 Z1184 119),Z4558,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1988,Z5721,Z1988,Z1988⟩,⟨Z2866,(R (R Z6837 u25 25) u89 89),Z2866,Z2866⟩,⟨Z3701,Z7806,Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3716,(R Z7836 u118 118),(R u65 Z30 65)⟩,⟨(R Z1195 u85 85),Z4570,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2004,Z5742,Z2004,Z2004⟩,⟨Z2893,(R Z6869 u118 118),Z2893,Z2893⟩⟩,⟨⟨(R Z347 u67 67),Z3976,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1457 96),Z4794,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2224 75),(R (R Z6059 u25 25) u89 89),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3080,(R Z7085 u82 82),Z3080,Z3080⟩⟩,⟨⟨Z653,Z4170,Z653,Z653⟩,⟨(R u32 Z1631 32),Z5167,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2387 112),(R (R Z6405 u25 25) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u119 Z3248 119),(R Z7452 u13 13),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4378,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1851,Z5459,Z1851,Z1851⟩,⟨(R u113 Z2551 113),(R Z6688 u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3496,(R (R (R Z7634 u25 25) u85 85) u89 89),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3771,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1238 96),Z4626,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),Z5788,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2959,(R (R Z6947 u82 82) u85 85),Z2959,Z2959⟩⟩,⟨⟨Z382,Z4026,Z382,Z382⟩,⟨(R (R Z1518 u85 85) u89 89),Z4878,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),Z6130,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3109,(R (R Z7120 u25 25) u89 89),Z3109,Z3109⟩⟩,⟨⟨(R u74 Z703 74),Z4226,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1654 96),Z5316,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),(R Z6484 u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3322,(R (R Z7509 u82 82) u85 85),Z3322,Z3322⟩⟩,⟨⟨Z1022,Z4434,Z1022,Z1022⟩,⟨Z1873,Z5486,Z1873,Z1873⟩,⟨Z2670,(R (R Z6737 u25 25) u89 89),Z2670,Z2670⟩,⟨Z3568,(R Z7675 u85 85),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z276,Z3830,Z276,Z276⟩,⟨(R (R Z1355 u82 82) u89 89),Z4690,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2074 112),Z5864,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2995,(R Z6972 u85 85),Z2995,Z2995⟩⟩,⟨⟨(R u74 Z504 74),Z4074,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1556 96),Z4924,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u41 Z2312 41),(R Z6317 u13 13),(R u41 Z2312 41),(R u41 Z2312 41)⟩,⟨Z3145,(R Z7164 u118 118),Z3145,Z3145⟩⟩,⟨⟨(R u75 Z762 75),Z4286,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R Z1760 u66 66),Z5385,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2464 48),(R (R (R Z6514 u25 25) u89 89) u118 118),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3380,(R (R Z7534 u82 82) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z1095,Z4470,Z1095,Z1095⟩,⟨Z1927,Z5516,Z1927,Z1927⟩,⟨(R u49 Z2700 49),(R (R (R Z6795 u25 25) u82 82) u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3620,(R (R Z7703 u25 25) u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z309,Z3870,Z309,Z309⟩,⟨(R u32 Z1418 32),Z4737,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u41 Z2141 41),Z5977,(R u41 Z2141 41),(R u41 Z2141 41)⟩,⟨Z3031,Z7000,Z3031,Z3031⟩⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z4118,(R (R Z587 u10 10) u11 11),(R (R Z587 u10 10) u11 11)⟩,⟨(R u32 Z1581 32),Z5097,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2349 48),(R Z6365 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3190,(R (R Z7425 u13 13) u85 85),Z3190,Z3190⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4330,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1819,Z5430,Z1819,Z1819⟩,⟨(R u112 Z2484 112),Z6572,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3439,(R (R Z7578 u25 25) u89 89),Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4522,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1963,Z5646,Z1963,Z1963⟩,⟨(R u119 Z2823 119),(R Z6819 u85 85),(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3663,Z7735,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3735,Z159,Z159⟩,⟨(R u32 Z1209 32),Z4582,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2013 119),Z5750,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u49 Z2904 49),Z6888,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z353,Z3986,Z353,Z353⟩,⟨Z1475,Z4804,Z1475,Z1475⟩,⟨(R u75 Z2234 75),Z6080,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3087,(R Z7092 u82 82),Z3087,Z3087⟩⟩,⟨⟨Z660,Z4186,Z660,Z660⟩,⟨(R u32 Z1639 32),Z5183,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2399,Z6425,Z2399,Z2399⟩,⟨(R u119 Z3255 119),(R (R Z7489 u82 82) u85 85),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z992,Z4390,Z992,Z992⟩,⟨Z1858,Z5472,Z1858,Z1858⟩,⟨Z2645,Z6713,Z2645,Z2645⟩,⟨Z3505,(R (R (R Z7640 u25 25) u85 85) u89 89),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3794,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1245 96),Z4642,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),Z5808,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2971 u50 50),(R Z6951 u82 82),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z389,Z4042,Z389,Z389⟩,⟨(R u32 Z1522 32),Z4904,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2274 112),Z6160,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3115,(R (R Z7126 u25 25) u89 89),Z3115,Z3115⟩⟩,⟨⟨(R u74 Z714 74),Z4242,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1658 96),Z5321,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),(R (R Z6494 u25 25) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3333,(R (R (R Z7514 u25 25) u82 82) u89 89),Z3333,Z3333⟩⟩,⟨⟨Z1034,Z4442,Z1034,Z1034⟩,⟨(R (R Z1897 u5 5) u33 33),Z5493,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2674,Z6742,Z2674,Z2674⟩,⟨Z3578,(R (R Z7681 u85 85) u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z283,Z3847,Z283,Z283⟩,⟨(R Z1382 u25 25),Z4706,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u41 Z2086 41),Z5869,(R u41 Z2086 41),(R u41 Z2086 41)⟩,⟨Z2999,(R (R Z6977 u85 85) u118 118),Z2999,Z2999⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4086,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1560 96),Z4962,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2331,(R Z6340 u13 13),Z2331,Z2331⟩,⟨Z3155,(R (R Z7401 u13 13) u82 82),Z3155,Z3155⟩⟩,⟨⟨Z766,Z4296,Z766,Z766⟩,⟨Z1765,Z5403,Z1765,Z1765⟩,⟨(R u112 Z2472 112),(R (R Z6529 u25 25) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3390,(R Z7545 u82 82),Z3390,Z3390⟩⟩,⟨⟨Z1100,Z4486,Z1100,Z1100⟩,⟨Z1932,Z5558,Z1932,Z1932⟩,⟨Z2748,(R Z6800 u82 82),Z2748,Z2748⟩,⟨Z3637,(R (R Z7709 u25 25) u89 89),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3876,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1425 32),Z4754,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2178 74),Z5992,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z3046 u115 115),Z7024,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4134,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1601 96),Z5114,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2359 48),(R Z6380 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3206 u118 118),(R (R Z7433 u13 13) u85 85),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4338,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1824,Z5436,Z1824,Z1824⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6596,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3455,(R (R (R Z7583 u25 25) u89 89) u118 118),Z3455,Z3455⟩⟩,⟨⟨Z1151,Z4538,Z1151,Z1151⟩,⟨(R Z1973 u118 118),Z5679,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z6824 u85 85) u118 118),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,⟨Z3670,(R Z7754 u118 118),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3760,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1216 32),Z4594,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2019 119),Z5757,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2924 113),(R Z6896 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z359,Z4002,Z359,Z359⟩,⟨(R Z1490 u13 13),Z4812,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u48 Z2243 48),Z6096,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3099,Z7106,Z3099,Z3099⟩⟩,⟨⟨(R Z669 u73 73),Z4202,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1645 96),Z5191,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z6449 u25 25) u85 85) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7496 u82 82) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z999,Z4406,Z999,Z999⟩,⟨Z1864,Z5477,Z1864,Z1864⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6720 u25 25) u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3519,(R (R Z7647 u85 85) u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z261,Z3813,Z261,Z261⟩,⟨Z1322,Z4658,Z1322,Z1322⟩,⟨(R u112 Z2058 112),Z5837,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2984,(R Z6957 u82 82),Z2984,Z2984⟩⟩,⟨⟨Z400,Z4054,Z400,Z400⟩,⟨(R u32 Z1532 32),Z4911,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2281 112),(R (R Z6295 u13 13) u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3121,Z7137,Z3121,Z3121⟩⟩,⟨⟨Z721,Z4258,Z721,Z721⟩,⟨Z1712,Z5335,Z1712,Z1712⟩,⟨(R u112 Z2436 112),(R (R Z6499 u25 25) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3341,(R (R (R Z7520 u25 25) u82 82) u89 89),Z3341,Z3341⟩⟩,⟨⟨(R Z1038 u82 82),Z4452,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1907,Z5497,Z1907,Z1907⟩,⟨(R Z2678 u115 115),(R (R Z6781 u13 13) u85 85),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3596,(R (R (R Z7692 u25 25) u89 89) u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z293,Z3860,Z293,Z293⟩,⟨(R u75 Z1396 75),Z4720,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u41 (R u9 Z2093 9) 41),Z5914,(R u41 (R u9 Z2093 9) 41),(R u41 (R u9 Z2093 9) 41)⟩,⟨Z3006,(R (R Z6984 u25 25) u89 89),Z3006,Z3006⟩⟩,⟨⟨(R u75 Z548 75),Z4094,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1573 32),Z5058,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2341,(R (R Z6353 u82 82) u85 85),Z2341,Z2341⟩,⟨Z3163,(R (R Z7408 u13 13) u82 82),Z3163,Z3163⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4306,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5414,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),Z6540,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3395,(R (R Z7558 u82 82) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z1104,Z4502,Z1104,Z1104⟩,⟨Z1942,Z5600,Z1942,Z1942⟩,⟨(R Z2755 u50 50),(R (R Z6807 u25 25) u89 89),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3644,(R (R Z7721 u25 25) u89 89),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z329,Z3880,Z329,Z329⟩,⟨(R u96 Z1440 96),Z4767,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2183 u105 105),Z6020,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨(R Z3051 u115 115),(R Z7030 u118 118),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u75 Z600 75),Z4144,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1605 96),Z5139,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2363 48),(R Z6392 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3211,(R (R (R Z7438 u13 13) u25 25) u89 89),Z3211,Z3211⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4350,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1834,Z5443,Z1834,Z1834⟩,⟨(R u113 Z2510 113),(R Z6612 u118 118),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3463,Z7588,Z3463,Z3463⟩⟩,⟨⟨(R Z1173 u55 55),Z4550,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1977,Z5707,Z1977,Z1977⟩,⟨(R Z2862 u55 55),(R (R Z6833 u25 25) u89 89),(R Z2862 u55 55),(R Z2862 u55 55)⟩,⟨Z3682,Z7785,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3764,Z187,Z187⟩,⟨(R u96 Z1229 96),Z4606,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2025,Z5781,Z2025,Z2025⟩,⟨Z2947,(R (R Z6934 u13 13) u85 85),Z2947,Z2947⟩⟩,⟨⟨Z377,Z4014,Z377,Z377⟩,⟨(R (R Z1514 u85 85) u89 89),Z4851,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2253 48),(R Z6124 u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3104,(R Z7112 u85 85),Z3104,Z3104⟩⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z4212,(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,⟨(R u96 Z1649 96),Z5303,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2408 48),(R Z6460 u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7503 u82 82) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1005,Z4422,Z1005,Z1005⟩,⟨Z1868,Z5481,Z1868,Z1868⟩,⟨Z2665,(R Z6726 u118 118),Z2665,Z2665⟩,⟨Z3543,(R Z7661 u85 85),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3826,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R (R Z1330 u10 10) u25 25),Z4674,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u112 Z2067 112),Z5856,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2991,Z6965,Z2991,Z2991⟩⟩,⟨⟨Z405,Z4064,Z405,Z405⟩,⟨(R u96 Z1546 96),Z4916,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,(R (R (R Z6306 u13 13) u25 25) u89 89),Z2295,Z2295⟩,⟨Z3134,(R Z7147 u118 118),Z3134,Z3134⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4274,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5365,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R (R Z6504 u25 25) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3359,(R Z7525 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4462,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1922,Z5505,Z1922,Z1922⟩,⟨(R u49 Z2687 49),(R (R Z6788 u13 13) u118 118),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3616,(R (R Z7697 u25 25) u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3864,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u75 Z1406 75),Z4732,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u41 (R u9 Z2102 9) 41),Z5950,(R u41 (R u9 Z2102 9) 41),(R u41 (R u9 Z2102 9) 41)⟩,⟨(R Z3020 u51 51),(R (R Z6990 u25 25) u89 89),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4106,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1577 32),Z5083,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2345,(R (R (R Z6359 u25 25) u82 82) u89 89),Z2345,Z2345⟩,⟨Z3180,(R Z7415 u13 13),Z3180,Z3180⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4318,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5420,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2480 112),Z6560,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3433,(R (R (R Z7567 u25 25) u85 85) u89 89),Z3433,Z3433⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4512,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1954,Z5620,Z1954,Z1954⟩,⟨(R u119 Z2815 119),Z6812,(R u119 Z2815 119),(R u119 Z2815 119)⟩,⟨Z3651,(R (R (R Z7726 u25 25) u89 89) u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z336,Z3884,Z336,Z336⟩,⟨(R u96 Z1450 96),Z4777,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u41 Z2201 41),(R Z6048 u82 82),(R u41 Z2201 41),(R u41 Z2201 41)⟩,⟨Z3061,(R (R Z7077 u13 13) u118 118),Z3061,Z3061⟩⟩,⟨⟨Z646,Z4154,Z646,Z646⟩,⟨(R u32 Z1627 32),Z5158,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2377 112),(R Z6399 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3233 u55 55),(R (R (R Z7443 u13 13) u25 25) u89 89),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z967,Z4362,Z967,Z967⟩,⟨Z1846,Z5455,Z1846,Z1846⟩,⟨(R u113 Z2518 113),(R Z6656 u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3488,(R Z7618 u118 118),Z3488,Z3488⟩⟩,⟨⟨Z1191,Z4562,Z1191,Z1191⟩,⟨Z1990,Z5723,Z1990,Z1990⟩,⟨(R u119 Z2872 119),(R (R Z6838 u25 25) u89 89),(R u119 Z2872 119),(R u119 Z2872 119)⟩,⟨Z3703,(R Z7809 u118 118),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3719,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1201,Z4574,Z1201,Z1201⟩,⟨(R u119 Z2006 119),Z5743,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u49 Z2895 49),Z6872,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z348 u67 67),Z3978,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1458 96),Z4795,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2225 75),Z6062,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3081,(R Z7086 u82 82),Z3081,Z3081⟩⟩,⟨⟨Z654,Z4174,Z654,Z654⟩,⟨(R u32 Z1633 32),Z5171,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2388 112),(R (R Z6407 u25 25) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u119 Z3251 119),(R (R Z7480 u13 13) u118 118),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z989,Z4382,Z989,Z989⟩,⟨Z1854,Z5460,Z1854,Z1854⟩,⟨(R u113 Z2556 113),Z6704,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3498,(R (R (R Z7635 u25 25) u85 85) u89 89),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3773,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1241 96),Z4630,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),Z5797,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2962,(R (R (R Z6948 u25 25) u82 82) u89 89),Z2962,Z2962⟩⟩,⟨⟨Z383,Z4030,Z383,Z383⟩,⟨Z1519,Z4899,Z1519,Z1519⟩,⟨(R u48 Z2261 48),Z6132,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3111,(R (R Z7122 u25 25) u89 89),Z3111,Z3111⟩⟩,⟨⟨(R u74 Z704 74),Z4230,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1655 96),Z5318,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),(R Z6488 u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3326,(R (R Z7511 u82 82) u85 85),Z3326,Z3326⟩⟩,⟨⟨Z1023,Z4436,Z1023,Z1023⟩,⟨Z1879,Z5487,Z1879,Z1879⟩,⟨Z2671,Z6738,Z2671,Z2671⟩,⟨Z3570,(R Z7676 u85 85),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z277,Z3831,Z277,Z277⟩,⟨Z1360,Z4694,Z1360,Z1360⟩,⟨(R u112 Z2076 112),Z5866,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2996,(R Z6973 u85 85),Z2996,Z2996⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4078,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1557 96),Z4926,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2319 u13 13),(R Z6320 u13 13),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3147,(R Z7166 u118 118),Z3147,Z3147⟩⟩,⟨⟨(R u75 Z763 75),Z4288,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R Z1761 u66 66),Z5389,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u48 Z2465 48),(R (R (R Z6516 u25 25) u89 89) u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3384,(R Z7536 u82 82),Z3384,Z3384⟩⟩,⟨⟨Z1096,Z4474,Z1096,Z1096⟩,⟨Z1929,Z5520,Z1929,Z1929⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z6796 u82 82),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3632,(R (R Z7704 u25 25) u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z310,Z3873,Z310,Z310⟩,⟨(R u32 Z1419 32),Z4740,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u41 Z2144 41),(R (R Z5985 u25 25) u89 89),(R u41 Z2144 41),(R u41 Z2144 41)⟩,⟨Z3032,(R Z7004 u118 118),Z3032,Z3032⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4122,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1582 32),Z5098,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),(R Z6367 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3191,(R (R Z7426 u13 13) u85 85),Z3191,Z3191⟩⟩,⟨⟨Z894,Z4332,Z894,Z894⟩,⟨Z1820,Z5432,Z1820,Z1820⟩,⟨(R u112 Z2485 112),Z6580,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3451,(R (R Z7579 u25 25) u89 89),Z3451,Z3451⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z4526,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1968,Z5649,Z1968,Z1968⟩,⟨(R u119 Z2833 119),(R Z6820 u85 85),(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3665,(R Z7736 u118 118),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3756,Z160,Z160⟩,⟨(R u32 Z1210 32),Z4586,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2014,Z5751,Z2014,Z2014⟩,⟨(R u49 (R u41 Z2907 41) 49),(R Z6889 u85 85),(R u49 (R u41 Z2907 41) 49),(R u49 (R u41 Z2907 41) 49)⟩⟩,⟨⟨Z354,Z3990,Z354,Z354⟩,⟨Z1481,Z4805,Z1481,Z1481⟩,⟨(R u75 Z2235 75),(R Z6081 u118 118),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3088,(R (R Z7096 u25 25) u89 89),Z3088,Z3088⟩⟩,⟨⟨(R Z665 u73 73),Z4190,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1642 32),Z5186,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2401,Z6428,Z2401,Z2401⟩,⟨Z3260,(R (R (R Z7490 u25 25) u82 82) u89 89),Z3260,Z3260⟩⟩,⟨⟨Z993,Z4394,Z993,Z993⟩,⟨Z1859,Z5473,Z1859,Z1859⟩,⟨Z2646,(R Z6716 u13 13),Z2646,Z2646⟩,⟨Z3506,(R (R (R Z7641 u25 25) u85 85) u89 89),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3799,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1247 96),Z4646,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),Z5809,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2973,(R Z6953 u82 82),Z2973,Z2973⟩⟩,⟨⟨Z391,Z4046,Z391,Z391⟩,⟨(R u32 Z1523 32),Z4906,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2275 112),Z6164,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3117,(R (R Z7127 u25 25) u89 89),Z3117,Z3117⟩⟩,⟨⟨(R u74 Z715 74),Z4246,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5322,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2433 112),(R (R Z6496 u25 25) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3335,(R (R (R Z7516 u25 25) u82 82) u89 89),Z3335,Z3335⟩⟩,⟨⟨Z1035,Z4444,Z1035,Z1035⟩,⟨Z1899,Z5494,Z1899,Z1899⟩,⟨(R Z2675 u115 115),(R Z6743 u118 118),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3589,(R (R Z7688 u25 25) u89 89),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z287,Z3852,Z287,Z287⟩,⟨(R (R Z1383 u11 11) u25 25),Z4710,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u41 (R u9 Z2087 9) 41),Z5870,(R u41 (R u9 Z2087 9) 41),(R u41 (R u9 Z2087 9) 41)⟩,⟨Z3000,(R Z6981 u85 85),Z3000,Z3000⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4088,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1561 96),Z5053,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2335,(R Z6348 u13 13),Z2335,Z2335⟩,⟨Z3156,(R (R Z7402 u13 13) u82 82),Z3156,Z3156⟩⟩,⟨⟨(R u75 Z768 75),Z4298,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1770,Z5409,Z1770,Z1770⟩,⟨(R u112 Z2473 112),(R (R Z6532 u25 25) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3392,(R (R Z7552 u82 82) u118 118),Z3392,Z3392⟩⟩,⟨⟨Z1101,Z4490,Z1101,Z1101⟩,⟨Z1934,Z5586,Z1934,Z1934⟩,⟨Z2749,(R (R Z6801 u82 82) u118 118),Z2749,Z2749⟩,⟨Z3639,(R (R Z7710 u25 25) u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3877,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),Z4755,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2180 74),Z5996,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z3047 u115 115),Z7025,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4138,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1602 96),Z5118,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2360 48),(R (R Z6381 u82 82) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3207,(R (R (R Z7434 u13 13) u25 25) u89 89),Z3207,Z3207⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4342,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1826,Z5438,Z1826,Z1826⟩,⟨(R u113 Z2507 113),Z6600,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3456,(R (R Z7585 u25 25) u89 89),Z3456,Z3456⟩⟩,⟨⟨Z1159,Z4542,Z1159,Z1159⟩,⟨(R Z1974 u118 118),Z5686,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z6829 u25 25) u89 89),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,⟨Z3672,Z7757,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3761,Z184,Z184⟩,⟨(R u32 Z1218 32),Z4598,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2020 119),Z5758,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 Z2930 113),Z6899,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z360,Z4006,Z360,Z360⟩,⟨Z1502,Z4833,Z1502,Z1502⟩,⟨(R u48 Z2247 48),Z6100,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3100,(R (R (R Z7107 u25 25) u85 85) u89 89),Z3100,Z3100⟩⟩,⟨⟨(R Z670 u73 73),Z4204,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1646 96),Z5192,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z6450 u25 25) u85 85) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7498 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1001,Z4410,Z1001,Z1001⟩,⟨Z1865,Z5478,Z1865,Z1865⟩,⟨(R (R Z2650 u50 50) u51 51),Z6721,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3521,(R Z7654 u85 85),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z262,Z3816,Z262,Z262⟩,⟨Z1325,Z4662,Z1325,Z1325⟩,⟨(R u112 Z2061 112),Z5849,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2985,(R Z6958 u82 82),Z2985,Z2985⟩⟩,⟨⟨Z401,Z4056,Z401,Z401⟩,⟨(R u32 Z1533 32),Z4912,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2285 112),(R (R Z6296 u13 13) u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3130,Z7139,Z3130,Z3130⟩⟩,⟨⟨Z724,Z4262,Z724,Z724⟩,⟨Z1723,Z5339,Z1723,Z1723⟩,⟨(R u112 Z2437 112),(R (R Z6501 u25 25) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3351,(R (R (R Z7521 u25 25) u82 82) u89 89),Z3351,Z3351⟩⟩,⟨⟨(R Z1039 u82 82),Z4454,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1918,Z5498,Z1918,Z1918⟩,⟨(R Z2679 u115 115),(R (R (R Z6782 u13 13) u25 25) u89 89),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3613,(R (R Z7694 u25 25) u89 89),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3861,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u75 Z1403 75),Z4722,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u41 Z2095 41),Z5922,(R u41 Z2095 41),(R u41 Z2095 41)⟩,⟨Z3009,(R (R Z6986 u25 25) u89 89),Z3009,Z3009⟩⟩,⟨⟨(R u75 Z557 75),Z4098,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1574 32),Z5065,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2342 u105 105),(R (R Z6356 u82 82) u85 85),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3166,(R (R Z7410 u13 13) u82 82),Z3166,Z3166⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4310,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5415,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),Z6548,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3397,(R (R Z7560 u82 82) u118 118),Z3397,Z3397⟩⟩,⟨⟨Z1105,Z4506,Z1105,Z1105⟩,⟨Z1943,Z5607,Z1943,Z1943⟩,⟨(R Z2756 u50 50),Z6808,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3645,(R (R Z7722 u25 25) u89 89),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z330,Z3881,Z330,Z330⟩,⟨(R u96 Z1444 96),Z4769,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,Z6024,Z2189,Z2189⟩,⟨Z3052,(R (R Z7068 u13 13) u82 82),Z3052,Z3052⟩⟩,⟨⟨(R u75 Z601 75),Z4146,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1606 96),Z5140,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),(R Z6396 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3223,(R (R (R (R Z7439 u13 13) u25 25) u89 89) u118 118),Z3223,Z3223⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4352,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1843,Z5446,Z1843,Z1843⟩,⟨(R u113 Z2515 113),Z6620,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3464,Z7591,Z3464,Z3464⟩⟩,⟨⟨Z1180,Z4554,Z1180,Z1180⟩,⟨Z1978,Z5717,Z1978,Z1978⟩,⟨(R Z2864 u55 55),(R (R (R Z6834 u25 25) u89 89) u118 118),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3684,(R Z7790 u118 118),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3765,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1232 96),Z4610,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2030,Z5782,Z2030,Z2030⟩,⟨Z2952,(R (R (R Z6935 u13 13) u25 25) u89 89),Z2952,Z2952⟩⟩,⟨⟨Z378,Z4016,Z378,Z378⟩,⟨(R Z1515 u89 89),Z4854,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2254 48),(R (R Z6125 u25 25) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3105,(R (R Z7113 u85 85) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4214,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1650 96),Z5308,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2409 48),(R Z6464 u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7504 u82 82) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1014,Z4426,Z1014,Z1014⟩,⟨Z1869,Z5482,Z1869,Z1869⟩,⟨Z2666,Z6729,Z2666,Z2666⟩,⟨Z3563,(R (R Z7662 u85 85) u118 118),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3827,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1333 u10 10),Z4678,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2070 112),Z5859,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2992,(R Z6966 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u74 Z497 74),Z4066,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1547 96),Z4921,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u41 Z2300 41),(R (R (R Z6307 u13 13) u25 25) u89 89),(R u41 Z2300 41),(R u41 Z2300 41)⟩,⟨Z3135,(R Z7158 u118 118),Z3135,Z3135⟩⟩,⟨⟨(R Z748 u13 13),Z4276,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5372,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2459 48),(R (R Z6509 u25 25) u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3372,(R (R Z7526 u82 82) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4464,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1923,Z5506,Z1923,Z1923⟩,⟨(R u49 Z2688 49),(R Z6790 u13 13),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3617,(R (R Z7699 u25 25) u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3866,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1408 u89 89),Z4733,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u41 (R Z2104 u33 33) 41),Z5956,(R u41 (R Z2104 u33 33) 41),(R u41 (R Z2104 u33 33) 41)⟩,⟨(R Z3021 u51 51),(R (R Z6991 u25 25) u89 89),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4110,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1578 32),Z5087,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2346 u105 105),(R (R (R Z6360 u25 25) u82 82) u89 89),(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3181,(R (R Z7418 u13 13) u118 118),Z3181,Z3181⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4320,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5422,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2481 112),Z6564,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3434,(R Z7568 u85 85),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4514,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1955,Z5624,Z1955,Z1955⟩,⟨(R u119 Z2816 119),(R Z6813 u118 118),(R u119 Z2816 119),(R u119 Z2816 119)⟩,⟨Z3656,(R (R Z7730 u25 25) u89 89),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z340,Z3885,Z340,Z340⟩,⟨(R u96 Z1451 96),Z4779,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u41 Z2203 41),(R Z6056 u85 85),(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨Z3075,(R Z7082 u82 82),Z3075,Z3075⟩⟩,⟨⟨Z647,Z4158,Z647,Z647⟩,⟨(R u32 Z1628 32),Z5160,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2378 112),(R Z6400 u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3234,(R Z7444 u13 13),Z3234,Z3234⟩⟩,⟨⟨(R Z984 u115 115),Z4366,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1847,Z5456,Z1847,Z1847⟩,⟨(R u113 Z2519 113),Z6672,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3489,Z7620,Z3489,Z3489⟩⟩,⟨⟨(R u119 Z1192 119),Z4564,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1992,Z5724,Z1992,Z1992⟩,⟨(R u119 Z2873 119),Z6842,(R u119 Z2873 119),(R u119 Z2873 119)⟩,⟨Z3704,(R Z7810 u118 118),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3721,Z141,Z141⟩,⟨(R u32 Z1203 32),Z4576,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2009 119),Z5744,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u49 Z2898 49),(R Z6886 u13 13),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z349 u67 67),Z3982,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1463,Z4799,Z1463,Z1463⟩,⟨Z2232,Z6064,Z2232,Z2232⟩,⟨Z3082,(R Z7089 u82 82),Z3082,Z3082⟩⟩,⟨⟨Z658,Z4178,Z658,Z658⟩,⟨(R u32 Z1634 32),Z5173,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2389 112),Z6409,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u119 Z3252 119),(R (R Z7482 u13 13) u118 118),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z990,Z4384,Z990,Z990⟩,⟨Z1856,Z5464,Z1856,Z1856⟩,⟨(R (R Z2574 u82 82) u118 118),Z6708,(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3500,(R (R (R Z7637 u25 25) u85 85) u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3774,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1242 96),Z4634,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),Z5800,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2965,(R Z6949 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z385,Z4034,Z385,Z385⟩,⟨(R u32 Z1520 32),Z4900,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2269 112),Z6148,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3112,(R (R (R Z7123 u25 25) u89 89) u118 118),Z3112,Z3112⟩⟩,⟨⟨Z705,Z4234,Z705,Z705⟩,⟨(R u96 Z1656 96),Z5319,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2430 112),(R Z6492 u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3328,(R (R (R Z7512 u25 25) u82 82) u89 89),Z3328,Z3328⟩⟩,⟨⟨Z1024,Z4438,Z1024,Z1024⟩,⟨(R (R Z1894 u5 5) u33 33),Z5491,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2672,Z6739,Z2672,Z2672⟩,⟨Z3572,(R Z7677 u85 85),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z281,Z3832,Z281,Z281⟩,⟨Z1369,Z4698,Z1369,Z1369⟩,⟨Z2079,Z5867,Z2079,Z2079⟩,⟨Z2997,(R Z6974 u85 85),Z2997,Z2997⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4080,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1558 96),Z4927,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2329,(R Z6328 u13 13),Z2329,Z2329⟩,⟨Z3152,(R (R (R Z7399 u13 13) u82 82) u85 85),Z3152,Z3152⟩⟩,⟨⟨Z764,Z4290,Z764,Z764⟩,⟨(R Z1762 u66 66),Z5392,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u48 Z2469 48),(R (R Z6524 u25 25) u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3385,(R (R Z7541 u82 82) u118 118),Z3385,Z3385⟩⟩,⟨⟨Z1098,Z4478,Z1098,Z1098⟩,⟨Z1930,Z5531,Z1930,Z1930⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6797 u82 82),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3633,(R (R Z7706 u25 25) u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z320,Z3874,Z320,Z320⟩,⟨(R u32 Z1420 32),Z4751,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2162 u10 10),(R (R Z5986 u25 25) u89 89),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3035,(R Z7011 u118 118),Z3035,Z3035⟩⟩,⟨⟨(R Z590 u11 11),Z4126,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1599 96),Z5101,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),(R Z6368 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3203,(R (R (R Z7429 u13 13) u85 85) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4334,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1821,Z5434,Z1821,Z1821⟩,⟨(R u112 Z2487 112),(R Z6584 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3452,(R (R Z7580 u25 25) u89 89),Z3452,Z3452⟩⟩,⟨⟨Z1148,Z4530,Z1148,Z1148⟩,⟨(R Z1971 u118 118),Z5652,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z6821 u85 85),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,⟨Z3666,Z7745,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3758,Z161,Z161⟩,⟨(R u32 Z1212 32),Z4588,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u119 Z2015 119),Z5752,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u49 (R u41 Z2910 41) 49),(R (R Z6890 u25 25) u89 89),(R u49 (R u41 Z2910 41) 49),(R u49 (R u41 Z2910 41) 49)⟩⟩,⟨⟨Z356,Z3994,Z356,Z356⟩,⟨(R Z1488 u25 25),Z4807,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R Z2236 u105 105),(R Z6084 u118 118),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3093,Z7099,Z3093,Z3093⟩⟩,⟨⟨(R Z666 u73 73),Z4194,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1643 96),Z5188,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2402 48),(R Z6432 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3264,(R Z7491 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z995,Z4398,Z995,Z995⟩,⟨Z1860,Z5475,Z1860,Z1860⟩,⟨Z2647,(R Z6717 u82 82),Z2647,Z2647⟩,⟨Z3515,(R (R (R Z7642 u25 25) u85 85) u89 89),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3810,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1250,Z4650,Z1250,Z1250⟩,⟨(R u48 Z2048 48),Z5813,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2978,(R (R Z6954 u82 82) u118 118),Z2978,Z2978⟩⟩,⟨⟨Z392,Z4050,Z392,Z392⟩,⟨(R u32 Z1530 32),Z4907,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2279 112),Z6168,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3118,Z7128,Z3118,Z3118⟩⟩,⟨⟨(R u74 Z716 74),Z4250,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5323,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2434 112),(R (R Z6497 u25 25) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3337,(R (R (R (R Z7517 u25 25) u82 82) u89 89) u118 118),Z3337,Z3337⟩⟩,⟨⟨(R Z1036 u82 82),Z4446,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1901,Z5495,Z1901,Z1901⟩,⟨(R Z2676 u115 115),Z6745,(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3591,(R (R Z7689 u25 25) u89 89),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z288,Z3854,Z288,Z288⟩,⟨(R u75 Z1394 75),Z4714,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u41 Z2089 41),Z5871,(R u41 Z2089 41),(R u41 Z2089 41)⟩,⟨Z3002,(R (R Z6982 u25 25) u89 89),Z3002,Z3002⟩⟩,⟨⟨(R u75 Z544 75),Z4090,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1570,Z5055,Z1570,Z1570⟩,⟨Z2336,(R Z6349 u82 82),Z2336,Z2336⟩,⟨Z3157,(R (R Z7403 u13 13) u82 82),Z3157,Z3157⟩⟩,⟨⟨Z774,Z4300,Z774,Z774⟩,⟨(R (R Z1786 u33 33) u51 51),Z5411,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z6533,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3393,(R Z7554 u82 82),Z3393,Z3393⟩⟩,⟨⟨Z1102,Z4494,Z1102,Z1102⟩,⟨Z1937,Z5597,Z1937,Z1937⟩,⟨Z2750,(R Z6804 u82 82),Z2750,Z2750⟩,⟨Z3641,(R (R Z7711 u25 25) u89 89),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3878,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1431 32),Z4757,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2181 74),Z6005,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R Z3049 u115 115),(R Z7028 u118 118),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4140,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1603 96),Z5119,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2361 48),(R (R Z6384 u82 82) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3208 u118 118),(R (R (R Z7435 u13 13) u25 25) u89 89),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z936,Z4344,Z936,Z936⟩,⟨Z1828,Z5440,Z1828,Z1828⟩,⟨(R u113 Z2508 113),Z6608,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,(R (R Z7586 u25 25) u89 89),Z3460,Z3460⟩⟩,⟨⟨Z1160,Z4546,Z1160,Z1160⟩,⟨(R Z1975 u118 118),Z5701,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R Z6830 u25 25) u89 89),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,⟨Z3675,(R Z7760 u118 118),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3762,Z185,Z185⟩,⟨(R u32 Z1219 32),Z4602,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2022 119),Z5759,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R Z2942 u89 89) u105 105),(R (R Z6932 u13 13) u82 82),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩⟩,⟨⟨Z374,Z4010,Z374,Z374⟩,⟨Z1508,Z4834,Z1508,Z1508⟩,⟨(R u48 Z2248 48),(R Z6114 u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3101,(R Z7109 u85 85),Z3101,Z3101⟩⟩,⟨⟨Z671,Z4206,Z671,Z671⟩,⟨(R u96 Z1647 96),Z5213,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z6452 u25 25) u85 85) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R (R Z7501 u25 25) u82 82) u85 85) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1002,Z4414,Z1002,Z1002⟩,⟨Z1866,Z5479,Z1866,Z1866⟩,⟨(R (R Z2651 u50 50) u51 51),Z6722,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3524,(R (R Z7655 u85 85) u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z263,Z3817,Z263,Z263⟩,⟨(R (R Z1328 u10 10) u25 25),Z4666,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u112 Z2064 112),Z5852,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2988,(R (R Z6960 u25 25) u89 89),Z2988,Z2988⟩⟩,⟨⟨Z403,Z4058,Z403,Z403⟩,⟨(R u32 Z1534 32),Z4913,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2286 112),(R (R Z6304 u13 13) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3132,(R Z7140 u118 118),Z3132,Z3132⟩⟩,⟨⟨(R (R Z745 u11 11) u13 13),Z4266,(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5351,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2456 48),(R (R Z6502 u25 25) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3352,(R Z7522 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R Z1041 u82 82),Z4456,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1919,Z5502,Z1919,Z1919⟩,⟨Z2681,(R Z6784 u13 13),Z2681,Z2681⟩,⟨Z3614,(R (R Z7695 u25 25) u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3862,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1404,Z4726,Z1404,Z1404⟩,⟨(R u41 (R u9 Z2096 9) 41),Z5930,(R u41 (R u9 Z2096 9) 41),(R u41 (R u9 Z2096 9) 41)⟩,⟨Z3015,(R (R (R Z6987 u25 25) u89 89) u118 118),Z3015,Z3015⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4102,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1575 32),Z5079,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2343 u105 105),(R (R (R Z6357 u25 25) u82 82) u89 89),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3167,(R (R Z7411 u13 13) u85 85),Z3167,Z3167⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4312,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,Z5416,Z1796,Z1796⟩,⟨(R u112 Z2478 112),(R Z6549 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3399,(R Z7564 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z1112,Z4508,Z1112,Z1112⟩,⟨Z1950,Z5613,Z1950,Z1950⟩,⟨(R Z2757 u50 50),Z6809,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3647,(R (R (R Z7724 u25 25) u89 89) u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z334,Z3882,Z334,Z334⟩,⟨(R u96 Z1445 96),Z4771,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u41 Z2192 41),(R Z6044 u13 13),(R u41 Z2192 41),(R u41 Z2192 41)⟩,⟨Z3054,(R (R Z7070 u13 13) u85 85),Z3054,Z3054⟩⟩,⟨⟨(R u74 Z605 74),Z4148,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1607 96),Z5143,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2375 112),(R Z6397 u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3224,(R (R (R Z7441 u13 13) u25 25) u89 89),Z3224,Z3224⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4354,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1844,Z5448,Z1844,Z1844⟩,⟨(R u113 Z2516 113),Z6624,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,(R Z7592 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u119 Z1181 119),Z4556,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1981,Z5720,Z1981,Z1981⟩,⟨(R Z2865 u55 55),(R (R Z6836 u25 25) u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3688,(R Z7803 u118 118),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3767,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1235 96),Z4614,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),Z5784,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2956,(R (R Z6941 u13 13) u118 118),Z2956,Z2956⟩⟩,⟨⟨Z379,Z4018,Z379,Z379⟩,⟨(R Z1516 u85 85),Z4871,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2255 48),(R (R Z6126 u25 25) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3106,(R (R Z7118 u25 25) u89 89),Z3106,Z3106⟩⟩,⟨⟨(R Z697 u10 10),Z4218,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1651 96),Z5309,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2410 48),(R Z6472 u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7506 u82 82) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1015,Z4430,Z1015,Z1015⟩,⟨Z1870,Z5483,Z1870,Z1870⟩,⟨Z2668,(R Z6734 u82 82),Z2668,Z2668⟩,⟨Z3564,(R Z7666 u85 85),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3828,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u74 Z1349 74),Z4682,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2071 112),Z5862,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2993,Z6969,Z2993,Z2993⟩⟩,⟨⟨(R u74 Z498 74),Z4068,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1548 96),Z4922,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u41 Z2306 41),(R (R (R Z6308 u13 13) u25 25) u89 89),(R u41 Z2306 41),(R u41 Z2306 41)⟩,⟨Z3141,Z7160,Z3141,Z3141⟩⟩,⟨⟨(R Z749 u11 11),Z4278,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1749,Z5381,Z1749,Z1749⟩,⟨(R u48 Z2460 48),(R (R Z6511 u25 25) u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3375,(R Z7528 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4466,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1924,Z5507,Z1924,Z1924⟩,⟨(R u49 Z2698 49),(R Z6793 u82 82),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3618,(R (R (R Z7700 u25 25) u89 89) u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z300,Z3868,Z300,Z300⟩,⟨Z1413,Z4734,Z1413,Z1413⟩,⟨Z2136,Z5957,Z2136,Z2136⟩,⟨(R Z3023 u51 51),(R Z6996 u118 118),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z565,Z4114,Z565,Z565⟩,⟨(R u32 Z1579 32),Z5091,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2347 u105 105),(R Z6361 u82 82),(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3182,(R Z7422 u13 13),Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4322,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5423,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2482 112),Z6568,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3436,(R Z7569 u85 85),Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4516,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1957,Z5627,Z1957,Z1957⟩,⟨(R u119 Z2821 119),Z6815,(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3660,(R (R Z7731 u25 25) u89 89),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z341,Z3886,Z341,Z341⟩,⟨(R u96 Z1452 96),Z4782,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2206,(R (R Z6057 u25 25) u89 89),Z2206,Z2206⟩,⟨Z3077,(R (R Z7083 u82 82) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z648,Z4162,Z648,Z648⟩,⟨(R u32 Z1629 32),Z5163,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2385 112),(R Z6402 u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3235 u55 55),(R Z7445 u13 13),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4368,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1848,Z5457,Z1848,Z1848⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z6680 u118 118),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3491,Z7621,Z3491,Z3491⟩⟩,⟨⟨(R u119 Z1193 119),Z4566,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z2001 u55 55),Z5738,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 Z2876 119),Z6850,(R u119 Z2876 119),(R u119 Z2876 119)⟩,⟨Z3708,(R Z7811 u118 118),Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34951 ok34951)
