import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s27164 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 7379409283991684235292) (lf 1138821) (lf 1138821)) (node (lf 8120639543) (lf 8855401038958056620110) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003799) (lf 891820483057057800) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827243499579) (lf 7748542345840383574084) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 44533509398537) (lf 7527046288075924013086) (lf 44533509398537) (lf 44533509398537)) (node (lf 516153) (lf 725160913396727822) (lf 516153) (lf 516153)) (node (lf 8389369885) (lf 9932292116) (lf 8389369885) (lf 8389369885)) (lf 3440913)) (node (node (lf 102815008792731) (lf 8855220876281263800364) (lf 102815008792731) (lf 102815008792731)) (node (lf 114912455614661) (lf 1157555956453589018) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117020815994978472) (lf 15972810774) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3227987)) (node (node (lf 1425576) (lf 9298239976024551850036) (lf 1425576) (lf 1425576)) (node (lf 122609439662223) (lf 1098993768604794962) (lf 122609439662223) (lf 122609439662223)) (node (lf 1126035163149394130) (lf 16375513124) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3383707))) (node (node (node (lf 1677860873) (lf 9297933718055750565916) (lf 1677860873) (lf 1677860873)) (node (lf 67624059232283) (lf 9298239996915272777818) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401625) (lf 78074720927756) (lf 5973401625) (lf 5973401625)) (node (lf 8389615733) (lf 9224471026222716846154) (lf 8389615733) (lf 8389615733))) (node (node (lf 1243039680132481045) (lf 8043618172535514284062) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 2105529) (lf 1125988427059118094) (lf 2105529) (lf 2105529)) (node (lf 17114587343) (lf 909808493555646484) (lf 17114587343) (lf 17114587343)) (lf 3375389)) (node (node (lf 1286173) (lf 9371783753541599313964) (lf 1286173) (lf 1286173)) (node (lf 120410416455883) (lf 141304022384676) (lf 120410416455883) (lf 120410416455883)) (node (lf 7181279277) (lf 1071965570347876374) (lf 7181279277) (lf 7181279277)) (lf 3490145)) (node (node (lf 103365905588364) (lf 8855337977568157040698) (lf 103365905588364) (lf 103365905588364)) (node (lf 16174948559) (lf 9395339272) (lf 16174948559) (lf 16174948559)) (node (lf 139104664461493) (lf 16509747250) (lf 139104664461493) (lf 139104664461493)) (lf 9371630615761105649680))) (node (node (node (lf 112709673787531) (lf 7527109337371195686940) (lf 112709673787531) (lf 112709673787531)) (node (lf 8389107765) (lf 137449759055994) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978075) (lf 8559955861018387841038) (lf 67626206978075) (lf 67626206978075)) (lf 115457138711704186634747998)) (node (node (lf 117110136283269) (lf 8855419026968287068190) (lf 117110136283269) (lf 117110136283269)) (node (lf 117111747322053) (lf 1157552657516003348) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105553) (lf 7748542319452104507412) (lf 2105553) (lf 2105553)) (lf 3195187)) (node (node (lf 34636696870935) (lf 9371909854331165917228) (lf 34636696870935) (lf 34636696870935)) (node (lf 6241755211) (lf 141300398063666) (lf 6241755211) (lf 6241755211)) (node (lf 13503521126143666798638) (lf 111061009776666) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3285391)) (node (node (lf 11879702697) (lf 9298239979323086733370) (lf 11879702697) (lf 11879702697)) (node (lf 133604958691475) (lf 107756703105032) (lf 133604958691475) (lf 133604958691475)) (node (lf 1684415537855774774) (lf 115462277578826) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 9371909838938003128336))) (node (node (node (lf 7527046286980775231620) (lf 9298077833243826683932) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8523341883) (lf 141304022384648) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855819) (lf 115458251046926) (lf 138003407855819) (lf 138003407855819)) (lf 2105597)) (node (node (lf 13745439023113) (lf 8043681228427855724584) (lf 13745439023113) (lf 13745439023113)) (node (lf 5839118407) (lf 141302814277654) (lf 5839118407) (lf 5839118407)) (node (lf 62129453998121) (lf 1044919782924828694) (lf 62129453998121) (lf 62129453998121)) (lf 3260741)) (node (node (lf 999903581619609742) (lf 9298086850338686091310) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 43435743043599) (lf 1157540566243360838) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211049) (lf 8560181047596826542106) (lf 7584211049) (lf 7584211049)) (lf 3506553)) (node (node (lf 64324987297813) (lf 9372081006510169096264) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 137447141048328) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528305946681) (lf 135255903092846) (lf 66528305946681) (lf 66528305946681)) (lf 9371765728147973521432)))) (node (node (node (node (lf 1597579) (lf 7895918118056491204636) (lf 1597579) (lf 1597579)) (node (lf 8120639529) (lf 9372026966613175435342) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415303) (lf 1071965570347876360) (lf 135804250415303) (lf 135804250415303)) (node (lf 13946306040904549089338) (lf 8781560015069509140550) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 82209907429036952849055752) (lf 7600842271570151194654) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 96718788214909369626001440) (lf 1157509776159227918) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087583) (lf 1044916484389912596) (lf 6376087583) (lf 6376087583)) (lf 3293461)) (node (node (lf 102814874558603) (lf 7527082324569524437036) (lf 102814874558603) (lf 102814874558603)) (node (lf 128107668906183) (lf 1157560354500165658) (lf 128107668906183) (lf 128107668906183)) (node (lf 1007723) (lf 107756703334422) (lf 1007723) (lf 1007723)) (lf 3391829)) (node (node (lf 57727649128485) (lf 9371846809433940754486) (lf 57727649128485) (lf 57727649128485)) (node (lf 8191291231262545068174) (lf 1157559260223012968) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528305913909) (lf 909835981346619428) (lf 66528305913909) (lf 66528305913909)) (lf 3506559))) (node (node (node (lf 40134926082057) (lf 8043564128240474112028) (lf 40134926082057) (lf 40134926082057)) (node (lf 138001528610971) (lf 9372081016405773746266) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973286937) (lf 84671790792716) (lf 5973286937) (lf 5973286937)) (lf 8389566557)) (node (node (lf 117108257235091) (lf 9371783745845017919518) (lf 117108257235091) (lf 117108257235091)) (node (lf 9445588753034933305504) (lf 1157509776561881108) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778321) (lf 111060607123476) (lf 778321) (lf 778321)) (lf 3490077)) (node (node (lf 85835946946058649289785356) (lf 7896125292435443646508) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 120410282221707) (lf 17248600134) (lf 120410282221707) (lf 120410282221707)) (node (lf 8389238829) (lf 1107996566926999574) (lf 8389238829) (lf 8389238829)) (lf 3195235)) (node (node (lf 11142328850567662002190) (lf 9150503897146556252218) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 16174948553) (lf 9529573384) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040563618513076) (lf 127556503011396) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 9371648630159615164432))) (node (node (node (lf 86321394720901) (lf 8043618171436002656284) (lf 86321394720901) (lf 86321394720901)) (node (lf 12685107381) (lf 17247158280) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195803) (lf 693632411296284686) (lf 67626341195803) (lf 67626341195803)) (lf 115457138711701987074490430)) (node (node (lf 7822230218758660702340) (lf 9150666011339979096094) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 117111478853765) (lf 1157559254585868308) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 9002956945263654748180) (lf 1925349) (lf 1925349)) (lf 3391797)) (node (node (lf 52231030431771) (lf 9150666019036560490540) (lf 52231030431771) (lf 52231030431771)) (node (lf 6241755205) (lf 141302814277682) (lf 6241755205) (lf 6241755205)) (node (lf 140203907735759) (lf 134150754304026) (lf 140203907735759) (lf 140203907735759)) (lf 3539313)) (node (node (lf 16174686381) (lf 9298077857433082495048) (lf 16174686381) (lf 16174686381)) (node (lf 8043744303020015894674) (lf 135247849242632) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204310421719) (lf 135253487173706) (lf 140204310421719) (lf 140204310421719)) (lf 5829873772398985314328))) (node (node (node (lf 43432789811215) (lf 8043744272225569259548) (lf 43432789811215) (lf 43432789811215)) (node (lf 8523341871) (lf 1157509776025010188) (lf 8523341871) (lf 8523341871)) (node (lf 1126021967331868874) (lf 135249460641806) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3252619)) (node (node (lf 84628054252200188107194376) (lf 8855364989270316662824) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 113263121064130) (lf 141303619682326) (lf 113263121064130) (lf 113263121064130)) (node (lf 1621361843598065704) (lf 294934) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3424585)) (node (node (lf 270361) (lf 9298276001523035996206) (lf 270361) (lf 270361)) (node (lf 100949364644900102929432590) (lf 1157560357452955718) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991730552880) (lf 7748542322750639390746) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3244411)) (node (node (lf 134153036562613) (lf 8855392030659290234956) (lf 134153036562613) (lf 134153036562613)) (node (lf 134704470319253) (lf 13556596744) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775554793) (lf 137455463252086) (lf 136905775554793) (lf 136905775554793)) (lf 9371927857734559154200)))) (node (node (node (node (lf 13221601413) (lf 9297870667660967264284) (lf 13221601413) (lf 13221601413)) (node (lf 12416639129) (lf 9298239993616737894484) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571270) (lf 945866977925742600) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138004481663163) (lf 9224444002425929318470) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10403094675) (lf 6863008537417445982238) (lf 10403094675) (lf 10403094675)) (node (lf 1564833) (lf 1157533965415399438) (lf 1564833) (lf 1564833)) (node (lf 6375989279) (lf 84672327663636) (lf 6375989279) (lf 6375989279)) (lf 3424537)) (node (node (lf 120407194820755) (lf 9371756731943835041836) (lf 120407194820755) (lf 120407194820755)) (node (lf 1044953874766045382) (lf 17247387684) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 8255266891) (lf 130849266090006) (lf 8255266891) (lf 8255266891)) (lf 3539287)) (node (node (lf 15637881001) (lf 9371864823832450269238) (lf 15637881001) (lf 15637881001)) (node (lf 7583965263) (lf 1157559260625666158) (lf 7583965263) (lf 7583965263)) (node (lf 1675407238955171892) (lf 1126010965704917028) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 981891931620196380))) (node (node (node (lf 10403045515) (lf 8043591149838238384156) (lf 10403045515) (lf 10403045515)) (node (lf 1126004373065261210) (lf 9372081032898448162936) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885015) (lf 130851279847436) (lf 16711885015) (lf 16711885015)) (lf 140754468946108)) (node (node (lf 86321931657349) (lf 8855355976573503766558) (lf 86321931657349) (lf 86321931657349)) (node (lf 1728707) (lf 88520618557460) (lf 1728707) (lf 1728707)) (node (lf 106390194915959185433296928) (lf 134150351650836) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3227941)) (node (node (lf 86322065875085) (lf 9298077842039919706156) (lf 86322065875085) (lf 86322065875085)) (node (lf 8043708269824413548682) (lf 15570575464) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1639378441197944876) (lf 1099009158747635734) (lf 1639378441197944876) (lf 1639378441197944876)) (lf 3342691)) (node (node (lf 12819226767) (lf 8043735281518988918842) (lf 12819226767) (lf 12819226767)) (node (lf 1522266157846528083) (lf 1125977980355592200) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9298276040562678857908) (lf 137452107808836) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 8855193839290336739344))) (node (node (node (lf 95118293049477) (lf 9371783744745506291740) (lf 95118293049477) (lf 95118293049477)) (node (lf 12685058205) (lf 141300532297736) (lf 12685058205) (lf 12685058205)) (node (lf 67626072629275) (lf 9002704740385986658318) (lf 67626072629275) (lf 67626072629275)) (lf 9445881521099197104318)) (node (node (lf 30238650343447) (lf 8855211866882985787432) (lf 30238650343447) (lf 30238650343447)) (node (lf 125907840311429) (lf 1318934) (lf 125907840311429) (lf 125907840311429)) (node (lf 133056612303042) (lf 9076870022348193775636) (lf 133056612303042) (lf 133056612303042)) (lf 3408193)) (node (node (lf 86441664369572614550798358) (lf 9372062976718496792620) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 114912724033677) (lf 1157533969039278148) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411798191) (lf 909811792090644506) (lf 131407411798191) (lf 131407411798191)) (lf 3211639)) (node (node (lf 168228903354419) (lf 8855419050058031251528) (lf 168228903354419) (lf 168228903354419)) (node (lf 1744981) (lf 909811792090447880) (lf 1744981) (lf 1744981)) (node (lf 1144050661371822262) (lf 134154512400466) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 9371648634557661675544))) (node (node (node (lf 113811198713999) (lf 9298140883638609985564) (lf 113811198713999) (lf 113811198713999)) (node (lf 17114325179) (lf 882794047046451212) (lf 17114325179) (lf 17114325179)) (node (lf 1126020317460381850) (lf 7453376396575170412558) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3416479)) (node (node (lf 1269787) (lf 9150566937645734903848) (lf 1269787) (lf 1269787)) (node (lf 57729259987013) (lf 141297579229210) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474212521) (lf 115454224138262) (lf 128108474212521) (lf 128108474212521)) (lf 3162443)) (node (node (lf 1319065) (lf 9297996781644673400884) (lf 1319065) (lf 1319065)) (node (lf 114912858267791) (lf 1044946175029739594) (lf 114912858267791) (lf 114912858267791)) (node (lf 9445818464106941382832) (lf 8560235090792355086362) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3375485)) (node (node (lf 1098981675520925844) (lf 8855419052257054507084) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134704470204565) (lf 16375513096) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445854497302812360920) (lf 1107994367903711282) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 9298275989428408090648)))) (node (node (node (node (lf 581641) (lf 6862963500321660567580) (lf 581641) (lf 581641)) (node (lf 12416524441) (lf 9298239994716249522262) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568621101254) (lf 1071984262045827080) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9372081034554964132026) (lf 9002956974950468698186) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1220629) (lf 7527109338470707314718) (lf 1220629) (lf 1220629)) (node (lf 1548449) (lf 1157555955648282638) (lf 1548449) (lf 1548449)) (node (lf 14967070879) (lf 9002704743684521541652) (lf 14967070879) (lf 14967070879)) (lf 3244315)) (node (node (lf 8043618172539944263826) (lf 8043618180232095678508) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12175328519692063703115) (lf 141301337702436) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 137454927306954) (lf 891820483057057814) (lf 137454927306954) (lf 137454927306954)) (lf 3375457)) (node (node (lf 3020201997) (lf 9372062982216054931510) (lf 3020201997) (lf 3020201997)) (node (lf 5436416017) (lf 1157562559563251828) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028053) (lf 14093533234) (lf 139104933028053) (lf 139104933028053)) (lf 1144021519950659638))) (node (node (node (lf 24740957921293) (lf 7896026204447548293148) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094124077) (lf 141300800765985) (lf 4094124077) (lf 4094124077)) (node (lf 16711885001) (lf 5682263785514463297550) (lf 16711885001) (lf 16711885001)) (lf 69827243728991)) (node (node (lf 117110136316053) (lf 9298086841542593069086) (lf 117110136316053) (lf 117110136316053)) (node (lf 1459212463857270853) (lf 909815645347594260) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826977) (lf 891794094777843732) (lf 1826977) (lf 1826977)) (lf 3424553)) (node (node (lf 846764701413228684) (lf 9371873825534146887724) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1679437) (lf 16375881844) (lf 1679437) (lf 1679437)) (node (lf 62129856700463) (lf 909811792090529818) (lf 62129856700463) (lf 62129856700463)) (lf 3178861)) (node (node (lf 3288719377) (lf 9150566947541339553850) (lf 3288719377) (lf 3288719377)) (node (lf 120410953392339) (lf 945837291111350280) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440148023) (lf 130855172161606) (lf 66528440148023) (lf 66528440148023)) (lf 8043618164838932889616))) (node (node (node (lf 6346382602072256233604) (lf 7822338307344378200092) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16980091037) (lf 141303216979976) (lf 16980091037) (lf 16980091037)) (node (lf 104576584816600607743361050) (lf 1071934784022020110) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1056893)) (node (node (lf 5838725143) (lf 8043618178033072422952) (lf 5838725143) (lf 5838725143)) (node (lf 8412670170696942895236) (lf 141300532297750) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134155989721284) (lf 84665750994966) (lf 134155989721284) (lf 134155989721284)) (lf 3522881)) (node (node (lf 122606218076303) (lf 9371783754641110941742) (lf 122606218076303) (lf 122606218076303)) (node (lf 114362968211596) (lf 1157559257807093828) (lf 114362968211596) (lf 114362968211596)) (node (lf 1080995317913600174) (lf 7748515301152875118618) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3408249)) (node (node (lf 31339638579237) (lf 9298239987019668127816) (lf 31339638579237) (lf 31339638579237)) (node (lf 46734814781461) (lf 3355738120) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 134155988795496) (lf 2039929) (lf 2039929)) (lf 7527046284777389129752))) (node (node (node (lf 927837190414786698) (lf 9372080982320913285148) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12819226783) (lf 1157552656979132428) (lf 12819226783) (lf 12819226783)) (node (lf 6241869853) (lf 9224443971639603740686) (lf 6241869853) (lf 6241869853)) (lf 3547567)) (node (node (lf 50031738740763) (lf 9298275998224501112872) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729259970569) (lf 1157532866709061658) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835670185) (lf 13288128534) (lf 136904835670185) (lf 136904835670185)) (lf 3293515)) (node (node (lf 160531650773029) (lf 9298077846437966217268) (lf 160531650773029) (lf 160531650773029)) (node (lf 113813078204559) (lf 1157560357721391178) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 13153894436) (lf 16443662547) (lf 16443662547)) (lf 3473789)) (node (node (lf 16577405111) (lf 9372026965513663807564) (lf 16577405111) (lf 16577405111)) (node (lf 1098997070629994644) (lf 108856349179912) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2056315) (lf 1126010965704917042) (lf 2056315) (lf 2056315)) (lf 6420178592157042720796))))) (node (node (node (node (node (lf 1204357) (lf 7526983236581629083676) (lf 1204357) (lf 1204357)) (node (lf 3825639449) (lf 8855419053356566134862) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 909834881834975240) (lf 65426780905495) (lf 65426780905495)) (node (lf 13946306041455445885018) (lf 9224281871739832057924) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 82209907356971112272592904) (lf 8043555122140730982430) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 516145) (lf 1157506477624295438) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 81367216078868) (lf 6376087639) (lf 6376087639)) (lf 3457297)) (node (node (lf 120407194837147) (lf 9297942734051098345516) (lf 120407194837147) (lf 120407194837147)) (node (lf 119310502125765) (lf 1098966830100152346) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117024664621220008) (lf 16375513110) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3277139)) (node (node (lf 1491112) (lf 9372026952319524274228) (lf 1491112) (lf 1491112)) (node (lf 131405532684431) (lf 1157559258746617938) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 16509747236) (lf 2007157) (lf 2007157)) (lf 3408255))) (node (node (node (lf 22541666230281) (lf 9371720694350722990108) (lf 22541666230281) (lf 22541666230281)) (node (lf 67624193450011) (lf 9372026973210245202010) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901717) (lf 81373255860236) (lf 8120901717) (lf 8120901717)) (node (lf 68727732084797) (lf 9003083080138081812562) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1243039680132513813) (lf 8855274911780210950174) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1450145) (lf 1157562552718147598) (lf 1450145) (lf 1450145)) (node (lf 14966972575) (lf 9932521492) (lf 14966972575) (lf 14966972575)) (lf 3391773)) (node (node (lf 15944730714125) (lf 9371846803936382615596) (lf 15944730714125) (lf 15944730714125)) (node (lf 129206509478091) (lf 1318962) (lf 129206509478091) (lf 129206509478091)) (node (lf 8389533773) (lf 1098987168514752534) (lf 8389533773) (lf 8389533773)) (lf 3514795)) (node (node (lf 12617883788) (lf 9371846811632964010042) (lf 12617883788) (lf 12617883788)) (node (lf 14027448465) (lf 1107962482066030600) (lf 14027448465) (lf 14027448465)) (node (lf 139104664330421) (lf 16778215474) (lf 139104664330421) (lf 139104664330421)) (lf 5829873768000938803216))) (node (node (node (lf 95118293049483) (lf 7600896313666168111132) (lf 95118293049483) (lf 95118293049483)) (node (lf 4094009373) (lf 141296639508488) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905995) (lf 9002677718788222386190) (lf 52232909905995) (lf 52232909905995)) (lf 115457138711704186634747966)) (node (node (lf 6641530511650192507012) (lf 9150566932148176764958) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 125907840344261) (lf 1071945231933227028) (lf 125907840344261) (lf 125907840344261)) (node (lf 1712289) (lf 8560199058696801173524) (lf 1712289) (lf 1712289)) (lf 3277107)) (node (node (lf 52228882915351) (lf 8855419034664868462636) (lf 52228882915351) (lf 52228882915351)) (node (lf 5167996941) (lf 141300800766002) (lf 5167996941) (lf 5167996941)) (node (lf 13503584176538449985582) (lf 115459056353306) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3457393)) (node (node (lf 11879702673) (lf 9372026955618059157562) (lf 11879702673) (lf 11879702673)) (node (lf 120410953375891) (lf 111055640641544) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204444672215) (lf 127556905664586) (lf 140204444672215) (lf 140204444672215)) (lf 9372026932528314974224))) (node (node (node (lf 7527046286980976582788) (lf 8043708243428550230044) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 4228309023) (lf 1157503178955145228) (lf 4228309023) (lf 4228309023)) (node (lf 120410684874907) (lf 127552879132686) (lf 120410684874907) (lf 120410684874907)) (lf 2105593)) (node (node (lf 48929945346057) (lf 9371846801737359360040) (lf 48929945346057) (lf 48929945346057)) (node (lf 1468220762757857351) (lf 130852689133590) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 66527500509225) (lf 1071941381091704854) (lf 66527500509225) (lf 66527500509225)) (lf 3293509)) (node (node (lf 1318945) (lf 9298140893534214635566) (lf 1318945) (lf 1318945)) (node (lf 61029271330891) (lf 1157552660871446598) (lf 61029271330891) (lf 61029271330891)) (node (lf 7584211025) (lf 9002902905366661087258) (lf 7584211025) (lf 7584211025)) (lf 3539321)) (node (node (lf 93091568025198314593337364) (lf 8855365009061525962828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530437) (lf 409608) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955258445950812216) (lf 137454926381166) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 8043618169236979400728)))) (node (node (node (node (lf 1597587) (lf 8043492070646436053020) (lf 1597587) (lf 1597587)) (node (lf 8120639513) (lf 9298276019115222040654) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631495) (lf 1098987168514752520) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204713140459) (lf 9224281872839343685702) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 7674638256168252850316) (lf 8043564129339985739806) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1564861) (lf 141296773922830) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 1071938082556788756) (lf 8523604055) (lf 8523604055)) (lf 3326229)) (node (node (lf 120407060603019) (lf 7822230229749414133804) (lf 120407060603019) (lf 120407060603019)) (node (lf 128107132035269) (lf 1157562553523453978) (lf 128107132035269) (lf 128107132035269)) (node (lf 876619) (lf 108856349179926) (lf 876619) (lf 876619)) (lf 3424597)) (node (node (lf 57727112224777) (lf 7822338321638029361206) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092566125297806) (lf 1157560359734657128) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727329169461) (lf 1098987168514752548) (lf 68727329169461) (lf 68727329169461)) (lf 3539327))) (node (node (node (lf 9597722763) (lf 6862999529118679597084) (lf 9597722763) (lf 9597722763)) (node (lf 104466222637210) (lf 9298276037806919712880) (lf 104466222637210) (lf 104466222637210)) (node (lf 8120901657) (lf 9395650572) (lf 8120901657) (lf 8120901657)) (lf 8389566525)) (node (node (lf 99516339626131) (lf 8043681222930297585694) (lf 99516339626131) (lf 99516339626131)) (node (lf 1614019) (lf 88520618442772) (lf 1614019) (lf 1614019)) (node (lf 761945) (lf 115458653700116) (lf 761945) (lf 761945)) (lf 3359007)) (node (node (lf 85837127663781805736280084) (lf 8043699245025388494892) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 129206375243915) (lf 13557309514) (lf 129206375243915) (lf 129206375243915)) (node (lf 1639378441600843852) (lf 1071984262045827094) (lf 1639378441600843852) (lf 1639378441600843852)) (lf 3228003)) (node (node (lf 11142328850567662002190) (lf 9298077849736501100602) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 14027399313) (lf 891790796242665480) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040563618382004) (lf 130855037943876) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 6862900443329807499280))) (node (node (node (lf 112709673787525) (lf 8855274910680699322396) (lf 112709673787525) (lf 112709673787525)) (node (lf 12685107357) (lf 1318920) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694859) (lf 7748326143371455447054) (lf 67626072694859) (lf 67626072694859)) (lf 140204578889967)) (node (node (lf 7822230220957683957892) (lf 9298239963929923944478) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 125907571875973) (lf 1157560354097512468) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990885) (lf 9076743921558627172372) (lf 1990885) (lf 1990885)) (lf 3359031)) (node (node (lf 34636696838159) (lf 9298239971626505338924) (lf 34636696838159) (lf 34636696838159)) (node (lf 5167947789) (lf 141303619682354) (lf 5167947789) (lf 5167947789)) (node (lf 140203907735727) (lf 135250265948186) (lf 140203907735727) (lf 140203907735727)) (lf 3277173)) (node (node (lf 11879653521) (lf 8855365006862502707272) (lf 11879653521) (lf 11879653521)) (node (lf 8929188018558074372242) (lf 137447140933640) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 135805995245751) (lf 137452510462026) (lf 135805995245751) (lf 135805995245751)) (lf 6862891440528599253016))) (node (node (node (lf 43433863553039) (lf 8855401011470265925660) (lf 43433863553039) (lf 43433863553039)) (node (lf 8523341855) (lf 141296639705100) (lf 8523341855) (lf 8523341855)) (node (lf 999919527894007962) (lf 137448483930126) (lf 999919527894007962) (lf 999919527894007962)) (lf 3285391)) (node (node (lf 972878685320454292) (lf 9150512894450206359592) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 117661167575234) (lf 141303753916438) (lf 117661167575234) (lf 117661167575234)) (node (lf 132506789388457) (lf 3355738134) (lf 132506789388457) (lf 132506789388457)) (lf 3457353)) (node (node (lf 270353) (lf 9372080992216517935150) (lf 270353) (lf 270353)) (node (lf 114912858300615) (lf 1157562556476244038) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192074449) (lf 8560199061995336056858) (lf 132507192074449) (lf 132507192074449)) (lf 3277179)) (node (node (lf 1098981675520925844) (lf 9298113888429124780108) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134704738771141) (lf 14093533192) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775554777) (lf 1098986069003108402) (lf 136905775554777) (lf 136905775554777)) (lf 9150666008041444212760)))) (node (node (node (node (lf 13221666949) (lf 9371657643955939688476) (lf 13221666949) (lf 13221666949)) (node (lf 16711622839) (lf 9372026969911710318676) (lf 16711622839) (lf 16711622839)) (node (lf 999917878962176198) (lf 1098989367538040840) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9372081034555501134042) (lf 9224471024023693590598) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 14161191059) (lf 8043600158137004769310) (lf 14161191059) (lf 14161191059)) (node (lf 2105535) (lf 1157536164438687758) (lf 2105535) (lf 2105535)) (node (lf 8523603999) (lf 693635709831168020) (lf 8523603999) (lf 8523603999)) (lf 3473689)) (node (node (lf 120409073868947) (lf 9371765739143089799212) (lf 120409073868947) (lf 120409073868947)) (node (lf 1044953874766045380) (lf 107762944606244) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16846282987) (lf 134148203626518) (lf 16846282987) (lf 16846282987)) (lf 3359067)) (node (node (lf 127555698294953) (lf 9371900852629469298742) (lf 127555698294953) (lf 127555698294953)) (node (lf 5436465169) (lf 1157560360137310318) (lf 5436465169) (lf 5436465169)) (node (lf 139104664576213) (lf 13153894450) (lf 139104664576213) (lf 139104664576213)) (lf 878304192522305566))) (node (node (node (lf 13624270987) (lf 8855247889082935050268) (lf 13624270987) (lf 13624270987)) (node (lf 137451571470490) (lf 88520216551438) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564384921) (lf 134149814779916) (lf 14564384921) (lf 14564384921)) (lf 140754468896956)) (node (node (lf 99516339658901) (lf 9298077834343338311710) (lf 99516339658901) (lf 99516339658901)) (node (lf 1613893) (lf 141297176690708) (lf 1613893) (lf 1613893)) (node (lf 1827033) (lf 135249863294996) (lf 1827033) (lf 1827033)) (lf 3260709)) (node (node (lf 103914386186389) (lf 9371864818334892130348) (lf 103914386186389) (lf 103914386186389)) (node (lf 8634004080183119200394) (lf 17248878696) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 1126030756914511894) (lf 1957999) (lf 1957999)) (lf 3178857)) (node (node (lf 16040583343) (lf 8043744288718243676218) (lf 16040583343) (lf 16040583343)) (node (lf 185823237144659) (lf 81365337014280) (lf 185823237144659) (lf 185823237144659)) (node (lf 2023543) (lf 111063962566726) (lf 2023543) (lf 2023543)) (lf 9371720687753653223440))) (node (node (node (lf 112710479093893) (lf 7527172387765978988572) (lf 112710479093893) (lf 112710479093893)) (node (lf 16980091061) (lf 141300800765960) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357961290) (lf 9529753614) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 9445881518900173848766)) (node (node (lf 47830836387863) (lf 9297933724652820332584) (lf 47830836387863) (lf 47830836387863)) (node (lf 8412670172896167502018) (lf 2105366) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 9224443974938138624020) (lf 16443580645) (lf 16443580645)) (lf 3440961)) (node (node (lf 86441664369572614550798350) (lf 9372080991117006307372) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 114362968260804) (lf 1157536168062566468) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203773255855) (lf 1044919782925025306) (lf 140203773255855) (lf 140203773255855)) (lf 3252619)) (node (node (lf 168229171789875) (lf 9150566955237920948296) (lf 168229171789875) (lf 168229171789875)) (node (lf 48933972369477) (lf 945840589646282760) (lf 48933972369477) (lf 48933972369477)) (node (lf 1117028513516011702) (lf 135254024044626) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 6862900447727854010392))) (node (node (node (lf 113811198828687) (lf 9371927859933582409756) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819292335) (lf 1157532865769537548) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 9002902898769591320590) (lf 6241869909) (lf 6241869909)) (lf 3449251)) (node (node (lf 32437673631771) (lf 9150666016837537234984) (lf 32437673631771) (lf 32437673631771)) (node (lf 40136939708425) (lf 10805788698) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803273) (lf 137447141048342) (lf 136905372803273) (lf 136905372803273)) (lf 3195211)) (node (node (lf 1319057) (lf 9298059832039456702516) (lf 1319057) (lf 1319057)) (node (lf 131405666967695) (lf 1157552661139882058) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153054011328954544) (lf 9002956948562189631514) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3391869)) (node (node (lf 1499191) (lf 9298140910026889052236) (lf 1499191) (lf 1499191)) (node (lf 1098997070630109380) (lf 16509747208) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445854497302812229816) (lf 1126008766681628722) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 9372080980121890029592)))) (node (node (node (node (lf 188431) (lf 7527046286976412385308) (lf 188431) (lf 188431)) (node (lf 16711622825) (lf 9372026971011221946454) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568553951430) (lf 1108013059601661960) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298289549712696230074) (lf 8781695125257353756746) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 29139004497941) (lf 7600896314765679738910) (lf 29139004497941) (lf 29139004497941)) (node (lf 2105533) (lf 1098966829294845966) (lf 2105533) (lf 2105533)) (node (lf 14967038159) (lf 9076491719979493965844) (lf 14967038159) (lf 14967038159)) (lf 3277083)) (node (node (lf 8043618172539944263818) (lf 8855274919476792344620) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1486246156383649867) (lf 141302814277668) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 8389533803) (lf 909834881834975254) (lf 8389533803) (lf 8389533803)) (lf 3408225)) (node (node (lf 103365905588364) (lf 9372080996614564446262) (lf 103365905588364) (lf 103365905588364)) (node (lf 7583965201) (lf 1126035157578367094) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028021) (lf 15570108466) (lf 139104933028021) (lf 139104933028021)) (lf 981891933633462330))) (node (node (node (lf 42333143965709) (lf 8043600157037493141532) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094124061) (lf 141302814277665) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 81373390077966) (lf 16711884953) (lf 16711884953)) (lf 69827243663455)) (node (node (lf 99516339626117) (lf 9371873817837565493278) (lf 99516339626117) (lf 99516339626117)) (node (lf 178125984563269) (lf 1157536164841340948) (lf 178125984563269) (lf 178125984563269)) (node (lf 1777873) (lf 8560181044298291658772) (lf 1777873) (lf 1777873)) (lf 3359023)) (node (node (lf 846764701413179532) (lf 8855392013067104190508) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 5436448843) (lf 17248977012) (lf 5436448843) (lf 5436448843)) (node (lf 69826438094895) (lf 10335174682) (lf 69826438094895) (lf 69826438094895)) (lf 3244397)) (node (node (lf 3288702993) (lf 9298140900131284402234) (lf 3288702993) (lf 3288702993)) (node (lf 118211795902611) (lf 84664140349448) (lf 118211795902611) (lf 118211795902611)) (node (lf 69826975031351) (lf 134153707094086) (lf 69826975031351) (lf 69826975031351)) (lf 9298077826646756917264))) (node (node (node (lf 7526974222789667537028) (lf 7896125283639350624284) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228341815) (lf 141303619682312) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356819) (lf 9529868302) (lf 138003676356819) (lf 138003676356819)) (lf 1056889)) (node (node (lf 47832447049751) (lf 8855274917277769089064) (lf 47832447049751) (lf 47832447049751)) (node (lf 8412670172895966150788) (lf 141300800765974) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 882790193923571734) (lf 1908841) (lf 1908841)) (lf 3547567)) (node (node (lf 855771900802187406) (lf 8855355985369596788782) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1695823) (lf 1157560357318737988) (lf 1695823) (lf 1695823)) (node (lf 1144046262788145326) (lf 9224254827052323602458) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3424633)) (node (node (lf 29140480991253) (lf 9372026963314640552008) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158293) (lf 108856349065224) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393833) (lf 135255500439656) (lf 66528440393833) (lf 66528440393833)) (lf 9297933715856727310360))) (node (node (node (lf 927837191354318991) (lf 6862945487022662680606) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 17114325167) (lf 1157559254048997388) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 9224480000436622770190) (lf 8389369941) (lf 8389369941)) (lf 3383707)) (node (node (lf 1270064576834273307) (lf 9372062974519473537064) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 99135754527527676485877828) (lf 1157536165243994138) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1117024664621449416) (lf 13556596758) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3342667)) (node (node (lf 160532187643941) (lf 7822347327737772490804) (lf 160532187643941) (lf 160532187643941)) (node (lf 122609439694991) (lf 1157562556744679498) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846348531) (lf 13288128548) (lf 16846348531) (lf 16846348531)) (lf 3506557)) (node (node (lf 16577454263) (lf 9298276018015710412876) (lf 16577454263) (lf 16577454263)) (node (lf 1761367) (lf 115454224252936) (lf 1761367) (lf 1761367)) (node (lf 69827377979483) (lf 1044950569250865202) (lf 69827377979483) (lf 69827377979483)) (lf 6641539521041959993372))))) (node (node (node (node (node (lf 1597573) (lf 7600770212876601507868) (lf 1597573) (lf 1597573)) (node (lf 8120639541) (lf 9150666037728258162766) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215151126) (lf 909835981346619400) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13946306041455445753914) (lf 9224317900536851087428) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 82209907429036952849072140) (lf 9371720695450234617886) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1056831) (lf 141296773808142) (lf 1056831) (lf 1056831)) (node (lf 6376087631) (lf 891794094777614356) (lf 6376087631) (lf 6376087631)) (lf 3490065)) (node (node (lf 102814874558611) (lf 9371729710346070769708) (lf 102814874558611) (lf 102814874558611)) (node (lf 128106595147973) (lf 1157559254988521498) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 16509747222) (lf 1925227) (lf 1925227)) (lf 3293523)) (node (node (lf 1491118) (lf 9372080995515052818484) (lf 1491118) (lf 1491118)) (node (lf 131406606491791) (lf 1157560358258262098) (lf 131406606491791) (lf 131406606491791)) (node (lf 68727597867093) (lf 16778215460) (lf 68727597867093) (lf 68727597867093)) (lf 3441023))) (node (node (node (lf 40133852274697) (lf 6715398554930970476572) (lf 40133852274697) (lf 40133852274697)) (node (lf 67623924949019) (lf 9298276025712291807322) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385241) (lf 76968230043660) (lf 5973385241) (lf 5973385241)) (node (lf 8389615709) (lf 9076897093423981297774) (lf 8389615709) (lf 8389615709))) (node (node (lf 86321931657363) (lf 9150422816960100646942) (lf 86321931657363) (lf 86321931657363)) (node (lf 2105521) (lf 141297176461332) (lf 2105521) (lf 2105521)) (node (lf 17114587295) (lf 107762072190996) (lf 17114587295) (lf 17114587295)) (lf 3440925)) (node (node (lf 51129237069845) (lf 7600977387255553949740) (lf 51129237069845) (lf 51129237069845)) (node (lf 113813212455051) (lf 2105394) (lf 113813212455051) (lf 113813212455051)) (node (lf 8389533741) (lf 1126008766681628694) (lf 8389533741) (lf 8389533741)) (lf 3539297)) (node (node (lf 103365905588364) (lf 8043699252721969889338) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027432137) (lf 693632409685573640) (lf 14027432137) (lf 14027432137)) (node (lf 134705544077493) (lf 108864805060676) (lf 134705544077493) (lf 134705544077493)) (lf 6862891436130552741904))) (node (node (node (lf 112710479093899) (lf 7822257242551085383708) (lf 112710479093899) (lf 112710479093899)) (node (lf 8389107757) (lf 141296773742600) (lf 8389107757) (lf 8389107757)) (node (lf 52232909905947) (lf 9529638926) (lf 52232909905947) (lf 52232909905947)) (lf 115457138711704186634616894)) (node (node (lf 7822122132367603810436) (lf 9298140884738121613342) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 112713432342661) (lf 1157555956050935828) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153043564894748832) (lf 9002920916466635718676) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3309875)) (node (node (lf 34636696870927) (lf 9298140892434703007788) (lf 34636696870927) (lf 34636696870927)) (node (lf 5436448837) (lf 115459526115378) (lf 5436448837) (lf 5436448837)) (node (lf 140203907735787) (lf 127553684439066) (lf 140203907735787) (lf 140203907735787)) (lf 3482023)) (node (node (lf 16174686383) (lf 9372062984415078187066) (lf 16174686383) (lf 16174686383)) (node (lf 133605092909203) (lf 115454224023560) (lf 133605092909203) (lf 133605092909203)) (node (lf 140204444672183) (lf 130855440597066) (lf 140204444672183) (lf 140204444672183)) (lf 9298275985030361579536))) (node (node (node (lf 1171471) (lf 8043735265026314502172) (lf 1171471) (lf 1171471)) (node (lf 8523341879) (lf 1157506477490077708) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855771) (lf 130851414065166) (lf 138003407855771) (lf 138003407855771)) (lf 2105585)) (node (node (lf 84628054252200188107210772) (lf 8855355982071061905448) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 118211393167559) (lf 141303216979990) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621361844068098088) (lf 1098962979258581014) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3342661)) (node (node (lf 270367) (lf 9298239972726016966702) (lf 270367) (lf 270367)) (node (lf 61028197556239) (lf 1157555959406379078) (lf 61028197556239) (lf 61028197556239)) (node (lf 7584210993) (lf 9076689881661633511450) (lf 7584210993) (lf 7584210993)) (lf 3187075)) (node (node (lf 134702859460757) (lf 9298086866831360507980) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470319301) (lf 13153894408) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445145505848) (lf 135256305746036) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 8855355973274968883224)))) (node (node (node (node (lf 106662426919044) (lf 8855148809891132719132) (lf 106662426919044) (lf 106662426919044)) (node (lf 12416639157) (lf 9372081009808703979598) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 1107994367903711240) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067163835) (lf 9002956972751445442630) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 936845490254913678) (lf 6862999530218191224862) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1564857) (lf 17248141326) (lf 1564857) (lf 1564857)) (node (lf 6376054815) (lf 1098959680723664916) (lf 6376054815) (lf 6376054815)) (lf 3277079)) (node (node (lf 120409073885339) (lf 8855247897879028072492) (lf 120409073885339) (lf 120409073885339)) (node (lf 8560262142083443769540) (lf 1318948) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8255299691) (lf 111055640870934) (lf 8255299691) (lf 8255299691)) (lf 3359063)) (node (node (lf 10920940896786848227336) (lf 7896125297933001785398) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 8781650092566125265038) (lf 1126027460996972648) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1675407239156768820) (lf 1126008766681628708) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 878288799225069596))) (node (node (node (lf 10403029131) (lf 7527082315773431414812) (lf 10403029131) (lf 10403029131)) (node (lf 137451705696443) (lf 9372063014101892137072) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384981) (lf 108861046964236) (lf 14564384981) (lf 14564384981)) (lf 114852675792889672658288700)) (node (node (lf 117108525670547) (lf 7822338308443889827870) (lf 117108525670547) (lf 117108525670547)) (node (lf 1630403) (lf 141297176576020) (lf 1630403) (lf 1630403)) (node (lf 1056857) (lf 127553281785876) (lf 1056857) (lf 1056857)) (lf 3490079)) (node (node (lf 85837127663781805736280076) (lf 8855355984270085161004) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 129207314800843) (lf 17248632906) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639378441600843820) (lf 1108013059601661974) (lf 1639378441600843820) (lf 1639378441600843820)) (lf 3260771)) (node (node (lf 1360147564766552078) (lf 8043708259921224646714) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 1728595) (lf 1044913185854963720) (lf 1728595) (lf 1728595)) (node (lf 9150688575524852891828) (lf 134153572876356) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 8043492064049366286352))) (node (node (node (lf 112710479126669) (lf 9150422815860589019164) (lf 112710479126669) (lf 112710479126669)) (node (lf 16980091067) (lf 2105352) (lf 16980091067) (lf 16980091067)) (node (lf 50033349713947) (lf 8559982882616152113166) (lf 50033349713947) (lf 50033349713947)) (lf 9445881521099734106334)) (node (node (lf 7822230220957885309060) (lf 9372026940224896368670) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 125908377247941) (lf 1157562553120800788) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 9076843000750429503508) (lf 1876163) (lf 1876163)) (lf 3350935)) (node (node (lf 52228882882575) (lf 9372026947921477763116) (lf 52228882882575) (lf 52228882882575)) (node (lf 114912724082885) (lf 141303753916466) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507191861423) (lf 137449289236506) (lf 132507191861423) (lf 132507191861423)) (lf 3309941)) (node (node (lf 16174686377) (lf 9150512912042392404040) (lf 16174686377) (lf 16174686377)) (node (lf 8929206032956583854226) (lf 84664811470856) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140204310192311) (lf 127557442535506) (lf 140204310192311) (lf 140204310192311)) (lf 8043483061248158040088))) (node (node (node (lf 96217938927759) (lf 8855419025868775440412) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819325111) (lf 17248124940) (lf 12819325111) (lf 12819325111)) (node (lf 1126021967331868826) (lf 909805195020877838) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3318163)) (node (node (lf 118759605141657) (lf 8855392010868080934952) (lf 118759605141657) (lf 118759605141657)) (node (lf 117661570228418) (lf 137449758998550) (lf 117661570228418) (lf 117661570228418)) (node (lf 136904835899593) (lf 108856349065238) (lf 136904835899593) (lf 136904835899593)) (lf 3490121)) (node (node (lf 1319071) (lf 9371765743541136310324) (lf 1319071) (lf 1319071)) (node (lf 114912858300559) (lf 945866983227408458) (lf 114912858300559) (lf 114912858300559)) (node (lf 132506789224625) (lf 8781559990880253329434) (lf 132506789224625) (lf 132506789224625)) (lf 3309947)) (node (node (lf 134152768102548) (lf 8855401037858544992332) (lf 134152768102548) (lf 134152768102548)) (node (lf 119311307415701) (lf 15570108424) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905641238745) (lf 1071965570347876402) (lf 136905641238745) (lf 136905641238745)) (lf 9298239960631389061144)))) (node (node (node (node (lf 122889) (lf 6862945485923151052828) (lf 122889) (lf 122889)) (node (lf 12416622761) (lf 9372081013107238862932) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568621101266) (lf 1107996566926999560) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9372081034555501134010) (lf 8560235117180634153034) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 14161240211) (lf 9371765731446508404766) (lf 14161240211) (lf 14161240211)) (node (lf 1548473) (lf 945844441963970574) (lf 1548473) (lf 1548473)) (node (lf 14967070935) (lf 7453178241490100633620) (lf 14967070935) (lf 14967070935)) (lf 3490073)) (node (node (lf 6862900449933387776138) (lf 7527109346167288709164) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1663051) (lf 141300398063652) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 135247849472022) (lf 16040943819) (lf 16040943819)) (lf 3490139)) (node (node (lf 1417261) (lf 9150666024534118629430) (lf 1417261) (lf 1417261)) (node (lf 5436448841) (lf 1126030759531855982) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576181) (lf 13288128562) (lf 139104664576181) (lf 139104664576181)) (lf 981891931754414110))) (node (node (node (lf 13624369291) (lf 9297969746852769595420) (lf 13624369291) (lf 13624369291)) (node (lf 137451705688218) (lf 88520619204628) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564368585) (lf 135249326424076) (lf 14564368585) (lf 14564368585)) (lf 2089087)) (node (node (lf 117108525703317) (lf 8043708244528061857822) (lf 117108525703317) (lf 117108525703317)) (node (lf 46734412161093) (lf 1157532866306408468) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827025) (lf 137448886583316) (lf 1827025) (lf 1827025)) (lf 3309861)) (node (node (lf 720662262378037388) (lf 8855364991469339918380) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8634058123378647646346) (lf 15973228654) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826572574799) (lf 10335059994) (lf 69826572574799) (lf 69826572574799)) (lf 3211625)) (node (node (lf 16040452239) (lf 9298122885732774887482) (lf 16040452239) (lf 16040452239)) (node (lf 185823505580115) (lf 81366276538376) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827109511255) (lf 115462009143366) (lf 69827109511255) (lf 69827109511255)) (lf 7527082309176361648144))) (node (node (node (lf 112711552835717) (lf 8043681221830785957916) (lf 112711552835717) (lf 112711552835717)) (node (lf 12684992669) (lf 141301337702408) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357961242) (lf 891790796242845710) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105473)) (node (node (lf 47832447000599) (lf 9371765736944066543656) (lf 47832447000599) (lf 47832447000599)) (node (lf 7822338331541218279556) (lf 17247387670) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 84664811470870) (lf 15638241477) (lf 15638241477)) (lf 3473729)) (node (node (lf 86441664369572614550765582) (lf 8043618181331607306286) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 936861435992506508) (lf 1157540566109143108) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1144046262788374734) (lf 1098962979258777626) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3277175)) (node (node (lf 168229171806259) (lf 9298140907827865796680) (lf 168229171806259) (lf 168229171806259)) (node (lf 51132995625029) (lf 1098962979258581000) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144050661371592886) (lf 137453047332946) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 8043492068447412797464))) (node (node (node (lf 783713206245908618) (lf 9298239962830412316700) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12819292319) (lf 945844441829752844) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 7748542316153569624078) (lf 6241869901) (lf 6241869901)) (lf 3482023)) (node (node (lf 50029859676187) (lf 9298239969427482083368) (lf 50029859676187) (lf 50029859676187)) (node (lf 57729259986953) (lf 17248239642) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803241) (lf 409622) (lf 136905372803241) (lf 136905372803241)) (lf 3244363)) (node (node (lf 29140078370853) (lf 7822338320538517733428) (lf 29140078370853) (lf 29140078370853)) (node (lf 122609439695047) (lf 1157555959674814538) (lf 122609439695047) (lf 122609439695047)) (node (lf 16577896691) (lf 9076743924857162055706) (lf 16577896691) (lf 16577896691)) (lf 3416479)) (node (node (lf 65424633258007) (lf 9150666036628746534988) (lf 65424633258007) (lf 65424633258007)) (node (lf 972894631594852500) (lf 16778215432) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9445854497302006923448) (lf 945866977925742642) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 6198817663272125448220)))) (node (node (node (node (lf 581647) (lf 8043555121041219354652) (lf 581647) (lf 581647)) (node (lf 16711622809) (lf 9372081014206750490710) (lf 16711622809) (lf 16711622809)) (node (lf 5973401685) (lf 1126027458379579400) (lf 5973401685) (lf 5973401685)) (node (lf 9372076526007534436538) (lf 9003083075740035301450) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 46731190542357) (lf 7822257243650597011486) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515697) (lf 1157559254183215118) (lf 1515697) (lf 1515697)) (node (lf 17114587351) (lf 9932406804) (lf 17114587351) (lf 17114587351)) (lf 3293467)) (node (node (lf 8043618171440365453450) (lf 9150422824656682041388) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1486246157188956235) (lf 141303619682340) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 8389484621) (lf 1107993268392067094) (lf 8389484621) (lf 8389484621)) (lf 3440993)) (node (node (lf 12617908397) (lf 7600959380553625829434) (lf 12617908397) (lf 12617908397)) (node (lf 14027448525) (lf 1157562559697469558) (lf 14027448525) (lf 14027448525)) (node (lf 136905641074869) (lf 15972810802) (lf 136905641074869) (lf 136905641074869)) (lf 1144046259834699888))) (node (node (node (lf 42334217707533) (lf 9371765730346996776988) (lf 42334217707533) (lf 42334217707533)) (node (lf 8389107771) (lf 141303619682337) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 7453151216593801478158) (lf 1794139) (lf 1794139)) (lf 69826975227999)) (node (node (lf 117108525670533) (lf 8043735266125826129950) (lf 117108525670533) (lf 117108525670533)) (node (lf 178126521434181) (lf 1157540562887917588) (lf 178126521434181) (lf 178126521434181)) (node (lf 2105561) (lf 9002902902068126203924) (lf 2105561) (lf 2105561)) (lf 3506479)) (node (node (lf 1302559) (lf 9298113870836938735660) (lf 1302559) (lf 1302559)) (node (lf 5167996997) (lf 17248993398) (lf 5167996997) (lf 5167996997)) (node (lf 13503584177088541573198) (lf 107762474844186) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3211631)) (node (node (lf 3288670225) (lf 9371927876426256826426) (lf 3288670225) (lf 3288670225)) (node (lf 133605361361107) (lf 2416099336) (lf 133605361361107) (lf 133605361361107)) (node (lf 1684415537923154006) (lf 135253218738246) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 8855364976076177129488))) (node (node (node (lf 7527046280383705464964) (lf 8043699236229295472668) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228341807) (lf 141303753916424) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066907) (lf 108861181181966) (lf 122610245066907) (lf 122610245066907)) (lf 1056881)) (node (node (lf 5838921751) (lf 9150422822457658785832) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 141301337702422) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 891797393312530454) (lf 66528037642313) (lf 66528037642313)) (lf 3178821)) (node (node (lf 999903581619609754) (lf 9298077843139431333934) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 61028331806795) (lf 1157562556342026308) (lf 61028331806795) (lf 61028331806795)) (node (lf 1144045712696787118) (lf 7453376403172240179226) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3449251)) (node (node (lf 64324987412517) (lf 9298276015816687157320) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 111055640756232) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440393817) (lf 137454523727976) (lf 66528440393817) (lf 66528440393817)) (lf 9371720692151699734552))) (node (node (node (lf 927837191354310794) (lf 8043537107742221467678) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 17114325151) (lf 1157560353560641548) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 693635708220522516) (lf 6241820701) (lf 6241820701)) (lf 3375377)) (node (node (lf 1270064576834289691) (lf 9372080988917983051816) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 99135754527527676485877768) (lf 1044923634571608090) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1117024664621449384) (lf 14093533206) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3359055)) (node (node (lf 160532187676709) (lf 8855392017465150701620) (lf 160532187676709) (lf 160532187676709)) (node (lf 131405532717199) (lf 1157552661676752978) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880275) (lf 13556596772) (lf 16577880275) (lf 16577880275)) (lf 3539325)) (node (node (lf 135252682408119) (lf 9372081008709192351820) (lf 135252682408119) (lf 135252682408119)) (node (lf 65426781003847) (lf 130849266089992) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827377979451) (lf 1098993765584617522) (lf 69827377979451) (lf 69827377979451)) (lf 6715326497336932417564))))) (node (node (node (node (node (lf 1204363) (lf 7822131141761518780444) (lf 1204363) (lf 1204363)) (node (lf 3825541145) (lf 9298239990318203011150) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748167) (lf 945864778902454280) (lf 119311441748167) (lf 119311441748167)) (node (lf 13946297033705294348346) (lf 7748542346939895201862) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 82209907429036952849072136) (lf 6862972508620426952734) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 466993) (lf 725164211931660302) (lf 466993) (lf 466993)) (node (lf 8523604059) (lf 909808493555531796) (lf 8523604059) (lf 8523604059)) (lf 3522833)) (node (node (lf 120407060603027) (lf 6862999537914772619308) (lf 120407060603027) (lf 120407060603027)) (node (lf 128107132035271) (lf 1107974029354909722) (lf 128107132035271) (lf 128107132035271)) (node (lf 909419) (lf 16778215446) (lf 909419) (lf 909419)) (lf 3342675)) (node (node (lf 1384489) (lf 8043618185729653817398) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125297862) (lf 1157562557281550418) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727597867061) (lf 108856349179940) (lf 68727597867061) (lf 68727597867061)) (lf 3473791))) (node (node (node (lf 40134926016521) (lf 6862972507520915324956) (lf 40134926016521) (lf 40134926016521)) (node (lf 138001394393243) (lf 9372063002007264231514) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901705) (lf 9395421196) (lf 8120901705) (lf 8120901705)) (lf 8389615677)) (node (node (lf 99516071190675) (lf 9297996769550045495326) (lf 99516071190675) (lf 99516071190675)) (node (lf 2105505) (lf 725164212334313492) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 108861583835156) (lf 778329) (lf 778329)) (lf 3473693)) (node (node (lf 51129237069837) (lf 7822338316140471222316) (lf 51129237069837) (lf 51129237069837)) (node (lf 129207314784459) (lf 17248583748) (lf 129207314784459) (lf 129207314784459)) (node (lf 7583932461) (lf 1071967769371164694) (lf 7583932461) (lf 7583932461)) (lf 3162467)) (node (node (lf 1433647) (lf 8855355991966666555450) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 78067741605896) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618513108) (lf 111063828348996) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 8043483056850111528976))) (node (node (node (lf 112711552835723) (lf 7896044218846057807900) (lf 112711552835723) (lf 112711552835723)) (node (lf 8389107741) (lf 141297176444936) (lf 8389107741) (lf 8389107741)) (node (lf 52232909840411) (lf 84671925010446) (lf 52232909840411) (lf 52232909840411)) (lf 115457138711704186097745982)) (node (node (lf 7822230220957885309074) (lf 9371927861033094037534) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 125908377215173) (lf 1098966829697499156) (lf 125908377215173) (lf 125908377215173)) (node (lf 2900074) (lf 8560235087493820203028) (lf 2900074) (lf 2900074)) (lf 3326259)) (node (node (lf 52228882915343) (lf 9371927868729675431980) (lf 52228882915343) (lf 52228882915343)) (node (lf 44535388872717) (lf 141301337702450) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090799) (lf 130852219371546) (lf 132507192090799) (lf 132507192090799)) (lf 3506545)) (node (node (lf 11879686289) (lf 9372080998813587701818) (lf 11879686289) (lf 11879686289)) (node (lf 8929206034056162730178) (lf 134148203397128) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905775308983) (lf 134153975529546) (lf 136905775308983) (lf 136905775308983)) (lf 9372080975723843518480))) (node (node (node (lf 25840603766799) (lf 9371900838335818137628) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228243487) (lf 141296639590412) (lf 4228243487) (lf 4228243487)) (node (lf 138003407790235) (lf 134149948997646) (lf 138003407790235) (lf 138003407790235)) (lf 3187075)) (node (node (lf 84628054252200188107210760) (lf 9298077839840896450600) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 963883583378350274) (lf 134151224066070) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1621357445551554600) (lf 1107970178647539734) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3293511)) (node (node (lf 270365) (lf 9372026949020989390894) (lf 270365) (lf 270365)) (node (lf 61028197523471) (lf 1157559257941311558) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584161841) (lf 9224263834251578359834) (lf 7584161841) (lf 7584161841)) (lf 3219847)) (node (node (lf 103366442524820) (lf 7896161338824648720460) (lf 103366442524820) (lf 103366442524820)) (node (lf 117112149942421) (lf 13288128520) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643749955257345633878072) (lf 137455329034356) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 9298077831044803428376)))) (node (node (node (node (lf 10000375941) (lf 9150296715071022415900) (lf 10000375941) (lf 10000375941)) (node (lf 12416639145) (lf 9371927890719907987540) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068487) (lf 1126008766681628680) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204578791643) (lf 9224317901636362715206) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 936845490254913676) (lf 8043591150937750011934) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1564849) (lf 1157532865903755278) (lf 1564849) (lf 1564849)) (node (lf 8523604047) (lf 1107966880112623636) (lf 8523604047) (lf 8523604047)) (lf 3408153)) (node (node (lf 102815008776339) (lf 9297969755648862617644) (lf 102815008776339) (lf 102815008776339)) (node (lf 972891882211819716) (lf 2105380) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7449960523) (lf 115454224252950) (lf 7449960523) (lf 7449960523)) (lf 3424599)) (node (node (lf 15637815465) (lf 9298077847537477845046) (lf 15637815465) (lf 15637815465)) (node (lf 5436465229) (lf 1157562558757945448) (lf 5436465229) (lf 5436465229)) (node (lf 1675405039931916340) (lf 1071967769371164708) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 878304192388087836))) (node (node (node (lf 13624254603) (lf 7822230220953321111580) (lf 13624254603) (lf 13624254603)) (node (lf 1126004373065261210) (lf 9372081028500401651824) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384969) (lf 111060070252556) (lf 14564384969) (lf 14564384969)) (lf 140754468946164)) (node (node (lf 117110136283283) (lf 8043699237328807100446) (lf 117110136283283) (lf 117110136283283)) (node (lf 1663171) (lf 17248190484) (lf 1663171) (lf 1663171)) (node (lf 729121) (lf 130851816718356) (lf 729121) (lf 729121)) (lf 3178789)) (node (node (lf 85837127663781805736230924) (lf 9150503889449974857772) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8634058124478226456770) (lf 17248698450) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1639371844128178220) (lf 1126027458379579414) (lf 1639371844128178220) (lf 1639371844128178220)) (lf 3309923)) (node (node (lf 11879702671) (lf 9298086856935755857978) (lf 11879702671) (lf 11879702671)) (node (lf 50033618231379) (lf 1098956382188716040) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298262528114529304756) (lf 135253084520516) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 9371657637358869921808))) (node (node (node (lf 112711552868493) (lf 9297996768450533867548) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685058221) (lf 141300398063624) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694811) (lf 8781343811501069385742) (lf 67626072694811) (lf 67626072694811)) (lf 9445881521099733975230)) (node (node (lf 2080579607) (lf 9372080983420424912926) (lf 2080579607) (lf 2080579607)) (node (lf 117111747289221) (lf 17247272982) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 9003083046053221351444) (lf 1990891) (lf 1990891)) (lf 3375425)) (node (node (lf 52231030431767) (lf 9298276000423524368428) (lf 52231030431767) (lf 52231030431767)) (node (lf 112713566560397) (lf 141304022384690) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485231) (lf 891797393312727066) (lf 140203773485231) (lf 140203773485231)) (lf 3342709)) (node (node (lf 32439284441139) (lf 9298113886230101524552) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 10334978056) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1144050661371822294) (lf 130855977467986) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 9297861658262689251352))) (node (node (node (lf 113810124972175) (lf 9150566931048665137180) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819325103) (lf 141296639819788) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967331803290) (lf 945833992576712718) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3350935)) (node (node (lf 972878685320454292) (lf 8855419032465845207080) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1646665) (lf 141304022384662) (lf 1646665) (lf 1646665)) (node (lf 136904835899561) (lf 111055640756246) (lf 136904835899561) (lf 136904835899561)) (lf 3539273)) (node (node (lf 1319069) (lf 8043618184630142189620) (lf 1319069) (lf 1319069)) (node (lf 131405666967751) (lf 1157540566511796298) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731607728) (lf 9002920919765170602010) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3342715)) (node (node (lf 134153036538004) (lf 9298122895628379537484) (lf 134153036538004) (lf 134153036538004)) (node (lf 134704738771093) (lf 15972810760) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905641238713) (lf 1098987168514752562) (lf 136905641238713) (lf 136905641238713)) (lf 9372026936926361485336)))) (node (node (node (node (lf 188425) (lf 8043537106642709839900) (lf 188425) (lf 188425)) (node (lf 16711622837) (lf 8855419057754612645974) (lf 16711622837) (lf 16711622837)) (node (lf 1108004270019068102) (lf 1126010965704917000) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9372081034555501002938) (lf 8781596046065551425610) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 115459056894099) (lf 7379535385880762466334) (lf 115459056894099) (lf 115459056894099)) (node (lf 1548465) (lf 1157552657113350158) (lf 1548465) (lf 1548465)) (node (lf 14967070927) (lf 8781343814799604269076) (lf 14967070927) (lf 14967070927)) (lf 3522841)) (node (node (lf 8043492070650799079562) (lf 7600896322462261133356) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 50033081294923) (lf 141300800765988) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 137447141163030) (lf 16846250187) (lf 16846250187)) (lf 3318163)) (node (node (lf 4094009381) (lf 9372026953419035902006) (lf 4094009381) (lf 4094009381)) (node (lf 7583965257) (lf 1157560360539963508) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028069) (lf 13556596786) (lf 139104933028069) (lf 139104933028069)) (lf 878300894926897196))) (node (node (node (lf 1155085) (lf 6863008536317934354460) (lf 1155085) (lf 1155085)) (node (lf 4094124085) (lf 141300398063649) (lf 4094124085) (lf 4094124085)) (node (lf 14564368537) (lf 1107962482066341900) (lf 14564368537) (lf 14564368537)) (lf 69827243729007)) (node (node (lf 117108257235077) (lf 8855364983772758523934) (lf 117108257235077) (lf 117108257235077)) (node (lf 1459212463857270853) (lf 1157533965818052628) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105567) (lf 882786895388885012) (lf 2105567) (lf 2105567)) (lf 3326245)) (node (node (lf 846764701413228692) (lf 9298086849239174463532) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8634058124478159274122) (lf 17248927854) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574767) (lf 891797393312612378) (lf 69826572574767) (lf 69826572574767)) (lf 3342697)) (node (node (lf 1071961176731410574) (lf 8855419042361449857082) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 185823505596499) (lf 9932275720) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827109511223) (lf 127556637229126) (lf 69827109511223) (lf 69827109511223)) (lf 9371765723749927010320))) (node (node (node (lf 112711552966797) (lf 9371846795140289593372) (lf 112711552966797) (lf 112711552966797)) (node (lf 16980091053) (lf 141302814277640) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357895706) (lf 909805195020763150) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1056895)) (node (node (lf 3691241495) (lf 7379535391378320605224) (lf 3691241495) (lf 3691241495)) (node (lf 8412634141899923931268) (lf 141300398063638) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 10334978070) (lf 16443547845) (lf 16443547845)) (lf 3506497)) (node (node (lf 105014032031887) (lf 9297996778346138517550) (lf 105014032031887) (lf 105014032031887)) (node (lf 114362968260748) (lf 1157552660737228868) (lf 114362968260748) (lf 114362968260748)) (node (lf 1144046262788374702) (lf 7453367395972985421850) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3375481)) (node (node (lf 1482805) (lf 9371927884122838220872) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 294920) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050111280234678) (lf 130857453863016) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 9371657641756916432920))) (node (node (node (lf 927828394321764490) (lf 9372026939125384740892) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 17114325175) (lf 1157540562351046668) (lf 17114325175) (lf 17114325175)) (node (lf 8389369947) (lf 8781596013080202592270) (lf 8389369947) (lf 8389369947)) (lf 3514795)) (node (node (lf 50031738724379) (lf 9372026945722454507560) (lf 50031738724379) (lf 50031738724379)) (node (lf 57729796874309) (lf 141297579343898) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789159081) (lf 13153894422) (lf 132506789159081) (lf 132506789159081)) (lf 3260747)) (node (node (lf 1315079681447624741) (lf 8855355988668131672116) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 131405532717255) (lf 1157559258209747018) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 9224443978236673507354) (lf 16846332147) (lf 16846332147)) (lf 3441021)) (node (node (lf 93696104730989123407855638) (lf 9298239989218691383372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098997070630109332) (lf 107756703334408) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445854496202495295672) (lf 1071967769371164722) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 6346391615862070296604)))) (node (node (node (node (lf 581655) (lf 8855211860285916020764) (lf 581655) (lf 581655)) (node (lf 1531963) (lf 9150666044325327929434) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 1126030756914511880) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 9224444004624952574026) (lf 2072701) (lf 2072701))) (node (node (lf 46732801155093) (lf 7896044219945569435678) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515681) (lf 1107974028549603342) (lf 1515681) (lf 1515681)) (node (lf 14967038111) (lf 891794094777729044) (lf 14967038111) (lf 14967038111)) (lf 3326235)) (node (node (lf 8043618172539877081226) (lf 9297996777246626889772) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1486246157188972619) (lf 141303753916452) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8389484589) (lf 945864778902454294) (lf 8389484589) (lf 8389484589)) (lf 3473761)) (node (node (lf 11812577420) (lf 8043681238323460374586) (lf 11812577420) (lf 11812577420)) (node (lf 14027448521) (lf 76968229961736) (lf 14027448521) (lf 14027448521)) (node (lf 139104664461525) (lf 16375513138) (lf 139104664461525) (lf 139104664461525)) (lf 1144052856904466556))) (node (node (node (lf 95117487743115) (lf 7379535384781250838556) (lf 95117487743115) (lf 95117487743115)) (node (lf 4094074909) (lf 141304022384673) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978123) (lf 7748299121773691174926) (lf 67626206978123) (lf 67626206978123)) (lf 69826975227967)) (node (node (lf 117110136348821) (lf 8043744273325080887326) (lf 117110136348821) (lf 117110136348821)) (node (lf 178126521466949) (lf 1044923634168954900) (lf 178126521466949) (lf 178126521466949)) (node (lf 1777825) (lf 9076689878363098628116) (lf 1777825) (lf 1777825)) (lf 3162419)) (node (node (lf 17044242358287) (lf 9371900847131911159852) (lf 17044242358287) (lf 17044242358287)) (node (lf 42336231399437) (lf 17249026170) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584177088541573166) (lf 108861986488346) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3244399)) (node (node (lf 7583703057) (lf 9150666026733141884986) (lf 7583703057) (lf 7583703057)) (node (lf 120410819158163) (lf 180232) (lf 120410819158163) (lf 120410819158163)) (node (lf 1684412239320891446) (lf 137452242026566) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 9371900831738748370960))) (node (node (node (lf 7527046286980976582794) (lf 8855355975473992138780) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228341791) (lf 137449758998536) (lf 4228341791) (lf 4228341791)) (node (lf 122610245001371) (lf 111060204470286) (lf 122610245001371) (lf 122610245001371)) (lf 2105599)) (node (node (lf 10256777044239291973655) (lf 7600959370658021179432) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 5839069255) (lf 127554154201110) (lf 5839069255) (lf 5839069255)) (node (lf 66528037642281) (lf 909811792090447894) (lf 66528037642281) (lf 66528037642281)) (lf 3227973)) (node (node (lf 8191210140627843104910) (lf 8855364992568851546158) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 61028197556295) (lf 1157536168196784198) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 7748524308352129875994) (lf 1974385) (lf 1974385)) (lf 3473785)) (node (node (lf 64324987412501) (lf 9372062992111659581512) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 115454224138248) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440393785) (lf 134156391448686) (lf 66528440393785) (lf 66528440393785)) (lf 7896026202248525037592))) (node (node (node (lf 9346855575561) (lf 6862963501421172195358) (lf 9346855575561) (lf 9346855575561)) (node (lf 516157) (lf 1157562552583929868) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 81366276554772) (lf 8389369933) (lf 8389369933)) (lf 3408145)) (node (node (lf 87421711769747) (lf 7600842279266732589100) (lf 87421711769747) (lf 87421711769747)) (node (lf 99135754527527676485861384) (lf 1157552657918656538) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992018976014504) (lf 15570108438) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3162451)) (node (node (lf 12282355881) (lf 8855419039062914973748) (lf 12282355881) (lf 12282355881)) (node (lf 131406606491847) (lf 1157555960211685458) (lf 131406606491847) (lf 131406606491847)) (node (lf 16846315731) (lf 15972810788) (lf 16846315731) (lf 16846315731)) (lf 3359103)) (node (node (lf 3825655833) (lf 8855392031758801862734) (lf 3825655833) (lf 3825655833)) (node (lf 47834326425623) (lf 137447141163016) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727731871803) (lf 1126015363751493682) (lf 68727731871803) (lf 68727731871803)) (lf 6862900449926877265948))))))
set_option maxRecDepth 524288 in
private def p27164 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x266426e8799097a0a9c15085251226013c02a80570f6e20f479b820b040a1f844b6800d014e03aa797c6650cc6134c27d48d58cbe19944cb8661133623547984e898cc61984150829b09ae16c416d801303cd235632f8665132e3a2446a8f2f0cc2266c25e82a10a4a244c79187b700463ce2794c02f00193a2632f8663133219944cb866113361e6426084bd0a4a3cec4898f230f6e3ca41a98359062600bc01b805500ae136c41e8f3713263cf444a85830b0e0fe4744896c9e7b197c33189990f3212f415382a108561f8407780a900192256330865f1336091c2408665132e0e6c0df816b0cc6266432a82a711293cde330865f1336091c2408665132e0e6c0df816b0cc6266432a82a70b0a108c44ac5e70eb21d6c33886730d461a0438e812d010a12c4078814700ca3bec44a4f298cbe19944cb8661133614944898f3b0cc6266432a84bd054e0a8414d82b30582264c2c2842308f63cd426d85e70eb219c438483e1013203bc3f0809d1e513cd615282a103253cbe32f8663133219944cb82a505423cbc26d84df03262352799c139006a003274ec6610cbe266c32a84b7054e0a4c2408247096204b4144814f01e23a72797c65f0cc6266433289970cc2266c26085250a46244c4c88f3b1e6e3ccc1ac8037009e015c3db883d02d606fc24082471e5a19fc33886a3025a04bc797842b1e6a1f8279dc65f0cc6266425e82a104163ce675e87e0808f011c0064f378cbe198c4cc8993084619844cd85850cca265c29189910a4a244c32a82a50536179c3ad86730d023c8c3db81bf034a3cb601b804f0f6e05ac7964f358cbe19944cb866113361e6426084bd054e0a8407780b701521494291800d1226264402383589e67197c33289970cc2266c1608f318a462642797c0f10cbe198c4cc8665132e19844cd8655098212f4153829b01320fe409b8583107a179c091875b0a4a148c339891313221a041ac804f0f6e06fc796c39b01113cae2d4857508293ca641e805702753c9e3ac8f258eea1dca791c4c1054e0a94027808e9e430f7c76b87589d2f131c74b87269e3f0adc372866f02f93c7635a8f1b8e2e1b8a34bc6790d2d3c662ff8b0a9e2f3adc3ac4f1585763c4e26386dd1e231d943934f0f854e0a6c09d809102713c3604a800c9e170cfc7244f09898212f400883129e0f0254782c03100193c0e0f0817c9e03197c25084c49dff042c09c4819903208f411c882090332064122884e9dfb0ab41764ee5874a3b92770c4b70cbe3b8277dc293096e057a77cc109020a003277bc4b10c8a1dfc38c4ef58562104a774c2050cb608dc3008ee89de705bc125826d05513bc62bb84d09dcb0b04187411b886a0fda08cc11b000e0462539c2ab073e125c77284c5064210d416d4a7194e229cc1544aad8af607f22b9c6650ae52aae5568aab05513bbe04880c28da31b441444eed8ac21502772c39f1dca1312775c2ab05b13ba63228ed59daa0a22773c5750ba13b9618183889dc70ab40064ee187120e3428a85569dbf15ec2e74edd8cf21c9276dc6730eb53b660b7805702713b5e3ba87088e4319dc39084b09dab1b3c3bfc7810efd3b4e190846a9da303f438086998ea61a62589cb1516260aa2767c2251b253b3626a82d89d97108c1f04ec987e207a2763c4f90bed3b160b88ebd097a0aa2761c57b09a1093e12781e882b705b40ad4b23964a2c8c1544ec184f6192c0db4ebf84da08aa759c2ab1d6510de21b8ebd82e203b275dc6f50e010b9e15682e68c93195c3244eb98cb21204144812f0da23ade3ba86a29d6b19742b482890e861d1436a4eb387ce0f32758c7011d5f1d4c3b4470d8f021c3237ec7810df93ab638285910cda1d3239cc7650e711ca639484c68d1b1d043464eab8cca198432f8a0d0a6e281a754c6611206257246ec4b7054e0a4c088815c91b70a9414d80110349235e332866311ba235c26e88da8dcf1c5c3734ea786b6392a752c5a907ed3a8e17a8a5c9d43144c74fc6650cbe155237ac7530de93a760ae88948e07149448946b787ae39fa337c66f0d6d19ae33587029d370ce415f4e99855e00441a782da9d2f199c357817c9d2b0a9414d802f00220d3c0ce80609d270ed4748c2bf1d1f38e437f4e8d80260032745c0c11d1302bc0064e8787f60eda742c1d31ce60ed2741c7170e093a062c48e7e8e5b1cb42634e7f898e0ed4396c72d1cfb1d043814e7b860a13ea73cc22b0c2919ae3358e778e5a390a73ac3b703aa39ce38287170d8939c65cb83d716b5393e2638e4f03a939be008800c9cdb0d0c7204e6b813e2b22051c123014539a6049800c9ccf1cb42634e6583ba398e72c8e6182fa1afc72fc7650d5d397672c8e5b9c9e131a729c6630cc20a8414d85a91ca6079a72cc1dd03a5395e2858e409cab38ac37a4e538cc619841f485a69ca3131c0e98e4f8e5a1b0e3a086c29c9b0ce47204e4b9c7a0c7a719c4c706be1cbc37c831e920719943308e331205392618e8e3b9c760aea37cc7170df1391e3958e429c8b0cf418e4e438a0e131a720ce3d063938fe0088e309c7b19a437a4e3b8de238e63b286dc9c6f198c32f840d0b9d38d616083529c67199433085270a522592481c9030a462402718c02b001919a63348e2f8e56131a716c5270a522882715c7530e5538a61db8b2e9c4f130425e82e50619) (q (ReplayFast.packedGroup 6 0x197c3318665145a12f425b8aeb082a3cf27b7c6630cc20f947b6c5790b4d1a463ae86909eb7130415382a500e2023278bc65f0cca3d0c3f782a505420a6c00780111eb63c5c0c984d303ce26227adc6610cbe19945178663145a12f4150829b1eb53c5e7a186650cc63c744cc8f0895970a841498acb1e2e07f27a4cb1d1592076c5a54f178cda197c3328f430fde1984517879d0cc628b426084bd096e0a9c150829b052605840ae8f671e2e38fc0f389830b0e3dac2be8e37061e276c3818e6b09a63d245b34f6b8cc6198425e89f907ea16aa78bc65f0cca1e743368293096e0a9c0ae8f6701e216cc3318a2d1e861fbc105842b02d200dc3308a2f0caa2d3404a887713f212041238583025a3c5c2f14f67801e3d8e048800c959719b432f86651e861fbc3ce8663159617442ba857d13f2003c00680911ecd27e6330865f0cca28bc3318a2d097a0a8414d81eb07ee27e2565c0a70cda197c3318665145a3d0c3f78661145e1e74150829b1ec6003400780111596079c2dc89831436161c7b5477590ee120404d8b510eea0392369c6d305113dae25e84b7054e0a94150829302c210640c18185032601cc17484f113123da65748a5b01c22b227b1c65f0cc6199451684bd096e0a9c1498f630b72286c20a809502b919b6153802b0cd93d8e32f86651e861fbc25e84b71ece025457584151ec53d9e25b82a7052605725a6c2a7053603fc09b4acb969a199432f82a10536003c0f38b1f1596076c4c14f65845e270a7b1c0d514353d86150829b03cd3d7e1508f5d853607a27adc3f903e227e650989f913053d6626a84fa9dc3199432f84c11dc2156a23fc47f09613d5e0b480e901123d56348875d0d013d4e50980bf130502e6330865f0cca28bc3318a2d0b0a161c50980b913051b2e3c086ca9ea312f415382a1001e03ba764c46d0bf218b2544c04500863b2449943558cca197c26082a7054a0a6c1aa8329006600d41928a23011604e477d8a090f8621dc466806901ea2a227a7c4c10d462d4401b83589e9b1d847a5c7230d293d2652d82f316b13d1e019800c9e7f138479f4f458cca197c0da85569e0b02447824b51848e04ba56dc093079523de10285e68e072b6c3818b5105ea2d5a05ac6650cbe02d426e88f6816b199432f80b513b5264626f89909e673cb438c4f2f854e0a6c79980c48ceb19d43414f2d8f021aaa791c4bd096e024c2094ecd80260b6a360c6c10ea31d9c3a84e558cc6198432f85750b9e17442d483fb03e6075c588c3b314df39cc0e8466d805a3bea014c66d00510b7e16f82bc8cdb0aac72a4029926600a43718a6f15b612f4260830f0cd92b6e38182f91e4529be01486e3097a13041878933149e2d445ab82f50cd91b8e25e84c1061e3cba336c6650cc2197c4f0852313b500a601484d30cca198c27e84fb05de0ab40c3866d0dc6293c00b8ad692db1994330865f1d9a3cb451746e389a624cc33186610dc616a42d38f3901821e644b68a6e8dc724cc26785750aee15e419e8a6f001e1b8c0178b2c94df0a9414d81a51d9a3cc2371c4b705420a4c006809108da07f419a80a716f207d456d466d96822c4449986650cc2197c53783d1057a1b8c33686b502f2149c2948a2e94df198c33084b70b4e133c2bb857906960cf45378b43001e00bc19a800d012211b27a1c2a505260a6c1508ec49e83023c3e1402992660a94150829b05263b1401448f789c623da014c2a50542064c26084bd0626198c330865f1e3a148c51889e10fe623f426e802891c72d6c19e8b78816b137c47140b38cc6198405a80b30b553cfe0138a569e7b16e450d4f3b8cc6198432f8a310b72287279cc6630cc216a405f85a69e6f12c42f38edb0e393cc6330865f0cca28bc152829b034a3cb629389529d9b199432f8ecc9e470bcc5b14f1d8cca198c281865f145a1fbc47b89db09c600a60148a569d9b148c764c52912993a763318661015a02ac2d54e6b8cca198c26084bd061e13ea72ac3f11d1127e62c38e6a9333134c27e499785420a6c76481e693270afc78e817a8cf319e434349338f3224ca4c8c02314ad26263318661097a16a42d5857907e925b626082a7054a018c030802b011924ce32f866513f219844fe85251265235614d82a50cbe19944fc866113fa14940d08932907b3c4c15f47278e4e131a3f0c4c71caa0c6a3bac6a30eea1a3a3dbc6750e851e66152829b03391c0e5288a4f05e2295a2d8c7450dd516ae2d884cb0b55029e33286610cbe266c4cb87030cbe19944cb86611336029c798467f81320fe2053c65f0cc6266405387e1041605a446a8989084e19944cb83970f32225401b8057009e20f43db81bf1e5a19fc34086830ce219cc33a86a30d221b5438f8e9d01cd2256152829b03491e6632f80a70fc223544c480251e461eda053c0a70cbe198c4cc82a5053626444c98799017202d44b6883d040a22540d24993814e197c33189990cc2266c2c3896d01721e624c8c65f0cca265c33087031335225601b865f0cca265c331899911aa262426e84270cc2266c44a85230f6e013c4c84799897a0a9c15080ea814f197c33289970cc6266446a898909ba19844cd879913261614053891311b61c0a489c2d91d9a135c5c440a78cbe264c260865f0cc2266c332899711aa2624291899106b200dc1a9802f0cc6) (ReplayFast.packedGroup 6 0x54404787c30cc228bc123848102ce195425e8585013a0e3c09586710d4a1a3c3ac867301d2179c385802509b60f844ed82b3062502e632f8665015200d43ce800d07a2197c33282a505260a6c1508ec50fde13041538151011e1f0c05480b71446118c05c89db004a290c52a803b076a235437f87090cce293c36e82be88af12f425b82e9082502e63318661098212f4164831307ea0fcc06084d30b5102de332865f016e120c50d84bd096e12145048293054e1224466816106f2104c1d68661145e120405480f1062a12a4032806f0f8601cc4b381b9017219ec38984590bf210f404a80350242047414d822c8173078c330865f0cca28bc123848102ce0a94150829b052619f435080870256038476287ee816f198432f8665145e02dc4e185ff017102de05b834785360a4c11640b9815203c418a86610cbe199451782470902059c3318a2d0caa0a8414d84570e2619ec3508771025618b404c85830b0e07ac4c140b7887a02a4078831503c6198432f8665145e091c2408167097a12dc15382a1052617e428b84570c261c4c2bd857f0cf607f420a86a1014e286c09580d501321a52054c31503c61994330865f096e0a9c150829302ba23340548a2301ea02e43f780d1014e02dc5858517155a184a05bc6610cbe1994517829b052602da05cc65f0cca0a4c25b82a702ba233424480f50cc228bc123848102ce12f4150829b01d6026409586a10cf61c4c22b80b78bf217fc7b240a98cc2197c3328a2f048e12040b38151098212f415382a1015202dc3f780eb013202e40958b050d5200a433b877b129a0d6205bc0a90cbe199414984b703c60a9c0ae88cd0cc228bc3318a2d097a034c0688a1b014e02dc1a38a13077211b420a85170b9618521a3c20b0856091c24081670caa0a841498585013a04ac351875b03f902de0f1865f0cca0a4c25b82a702ba233406880d30cc628b421580a9087a198451782470902059c10f87771426161404e812b0d4a2bdc3398e750e160f7a054c65f0cca0a4c25b81e3054e0574466829b028603cc4e180a914263d0c3f7809d068e17e411840a98cbe199415384bd05421ddc3f780eb0cbe199414984b703c60a9c0ae88cd0eee1fbc09f80b9016e02a4019832900522a72054c0a90cbe1994567c79d00191dde32f8665052612dc0f182a702ba23343308a2f0cc628b432a84bd0856082c0698a1b0772105423685b30bf21dcc2c1858707e6265c4c14773848e12043168f270bc502a632f8665052612dc0f182a702ba233407989c30286198451782470902198c5168655097a0a6c11785f908c2025c04c8347142602bc05489830fde161c102842b01a618b450d8773082a1d6e33885b30eb2178a1a3c6610cbe199451782470902059c0a88663145a195426082a7054a1614211862d0ee61ddc3bd86710ce619dc38d870b0d5212c41f08b51068e23541908a0907263d02384c6650cbe004c16282cf13b6284c3ad870895970a6c1528a8983361dd24a6c2470902195425b858309ae3dbc76441e383c6197c332815105360a940d2894d03322b3a533c4c1054a0a6c01a8999834225b61ab877592da24ca384c65f0cca130415282a702a2023c3e184bd054203bc52380250fdd0e3e32f866509820a941538151011e1f0c38486a30cc228bc24081670cc628b42c284230eb62d441f0803b05660e3a3adc6650cbe12f415382a10132027434ac0ef0fdd0e3e1ac88d486ab0fc41aa800c83c7299c0a8c6610cbe19945178663145a00dc7a187ef02d210ac105838f1306078c3ba81e31e2e197c3328acb119a3d0c3f781690f3a0a9c14d8695026e03c40168ef90eb600344e18771020e097c33d8a230d5612240a8469583c6198432f8665145e198c516838f1306161c78b879d0d2a003474e8ae88eb7198432f8665145e198c516838f1306161c1208f170f3a19540168ef9001a270c0838a2308ee17fc31641e38cc2197c3328a2f0cc628b41c789830b0e3c5c56588cd1e861fbc105842b006e1e7432a82a10526034c0688a1b014e07f42d985cb0bc61d6433886a30d9221dc0f1802d0262003404a89f91ed6135c2d446c982d2120404d8b5083c7197c3318665145a3d0c3f7820b085619543308a2f071e260c2c38acb119a034405382a1052607f42d985e30eb219c43b986c904823c5c3ce82a7053604dc04c81e30d2a003474e80ad160a284c23d862d0bf208947b246958cc2197c3328a89145d11fe07a8f18871f199433182a105361a541c7899903d10e3e150829b03d2199432f869509822b5425e831103063ce456588cd0cc628b47a187ef041610ac0b48661145e195415082930b06135c0fe85b30aea173c2f185a705ca1d6c1608a090ce624cc248838f0e3a11fa79cc69515aa2b5e26084bd06252b567a18f1c8d2b0a847ae8f610132061c0eb865f0cca2b2c4668663145a3d0c3f7820b085605a43308a2f0caa0a9415082930b0600a419c8f710d2a034405381fd0b6615d42f187590ce2064c2698f3910ee12047a746958cbe198c3328a2d041610ac0b48661145e19540728ad5159e2b5c3478695132619c433b817b08f61c243b086af07be178c33383ad0b661afc79e81d09ee3197c3328acb119a3d0c3f786630cc20a8414984d7132e3dbc2d3857503fa029c0688f3c9dcf198c32f8ee69e7b))) (q (ReplayFast.packedGroup 6 0x291c5418ab70fe6008c1b388fd158a05845528ee1119e03440bf899a823700a4330865f0f3e0a9c25e82a10536026407781370fe600b40068095023607ac50a809f13091d6e04c80290cc2197c150829b10f2026c385c1f113090d9e330865f098212dc2998367071a2832371c0290cc2197c3318a31097a0a8414d81f107f226142c48a1486c3198432f84b705260a9c0b088cf0f3e130454b8b6315c204fc57f8091001a00d45b9838906c22832355c6610cbe2834054896b0a72198432f8a0d0cca25ac2ad806b15311a1639186848d5306fc1cd80848cef198c3544355858a0b2474440298d5619dc371830506aa00a47b089888dc71aac330865f054e0a8401484bd01de1fcc260830f0d1e1b8a384c6630cbe173a371c4bd096e104c331865f04fe1b762ba85ce84ff198432f82a1052609fa355c6630cee0d54354c66509f51a8e5b18ae107fe2df2341c7c7132223f2339c67312a519de32f86610052198c51880a9054e12f415080ef0fe63cd447e84df1582295c0708ae086ab198432f83550f32254a13fc1fd04fd0d5632f866106aa16944c284d309ae19da33ec02d1e1919de330865f0cc628c426084bd054a0a840c9831311fa02d40ba8b1a8ce7198432f80a90b73149c4fe4355853600a415086610cc6079c2d542d995822d5c1ec8b7c8053198432f866314621e7c05484c1097a00a43cc808b05b2132426584d709a60d541a9830d001e00bc4f0800d09ba024c7918b6316fa2b841ff8a1c865315e472942d98f32022c330865f0f3e130425e83290622278438183f100260b62194c7990116197c33080290f3e198c25e84b70dc61a3c1f88013142a169c2bb8575082228741948a29075e2cba194c46908da0ca47b1427f8d2a266a0f1c57502a7134c268412982d601a424880850cfa1a0c3c087450d561a9c0a9827f0251054605486610cbe130425e82a50542064c18888fd1e7e2782045c029011600dc0f1802f008a05442dc845788ae2cca2dcc0290cca198c26084d309f60c141a944578cc2197c3318a3101520a9415084df032623f20a8c0a90cbe054401480990b0602a4331865f0982059c2408247025e1a94292867306a6254438582b307e23b2c49f41e3855a160c045819b001e026401b86610cbe195425b82a705360a4c0068e9d0126057422b89531046091c0b38481025e1aa433b877b0c5a17e4117846d03c5115e14984b7054e057405486610cbe149443c88cf08fe15d422b447f8cc2197c3318a31097a12dc1508293082a07f450e80a70b72036c57544578cc2197c14984b7054e05740548525119e198c2e885cf03e60fec5928b2f15ea03d40798e74833700b47b3408b855a022c0cd84570052024474686a288af130444a86dd0eea0ab423f80a705420a4c35181fd0aea0d54331865f0b9e135c33085a70582115c19183568dbb225436e447f912a11fc36ec68f0eea1a8e26083588d1f135c7b7447f83e63b9c15382a1097a03ac44a80a9096e105434786950a4a198c32f8951128216e423f46958cc2197c79d847f14391a3e05486610cbe1f7429287f28cf715d472a83d10b4d19c60b4820b085603947a685e68ccf1c8c35445818aea134223fc0d515d50b3e1678358833711640cd435589820d54268445985360a4c11543e189ae134205cc0b910e6214407c8812817302e445480f513790d5626b835886570ab4268419b865602fc0cd432b8536198432f84c1054a15dc30a85171331066e14d82a5033602a4330865f138e149449042b985820d6205fcaf5167e0894592408b854a0a6c0d080bf0115078e330865f12a622144a3847f124102fe01980be8117299c1528293112a02fc3ba8329064a0cac74f81b705360a9c09c80a90cc2197c045887902a31494411408b854e3bec26082a5011602a4330865f02a214943e3896b141a00e40358a6282a302a432f8939120a22144a3853901ea2c0205fc4c112d902e607b80f3118d02ce2b080a983c6054405482b914f502a605c81510cbe199405488771e1e0a6c153813b0cc21e74331838f01660d542d540b38cbe1994054887705360544153813b071e02cc05c8f0f0f3a130405f8f2f06ad0e3e3318661017602f42d542b98172197c33284c1054a0a9c0a8808f0f86078c14d80a910ee04ec52d807f153a0ae400983588573197c33282a702a20a6c0548877027200c47878ace83c70a6c0a882a70cbe19940548877027619845178663145a16142c38f5281731dd40a888948153054456580a902a213041ab40b795f60d0c53440a98152199432f80b71446118c07881e302a21e7425e82a505420a6c1498ec50fde0e3c50980b9012223744fc83f5119a135c06880d3014e286c0fe85cb09a20c9c54440b98cca197c05480f1071e284c152829305360a8476286630172132c15c8f1d09f6064a15cc6650cbe02a4078838f1426130415282a702a2023c3e180b71446118c01a879d05de0f845218a5500760ed400686ff0592199c52786dd05710f86332865f015203c41c78a130172198c51682a505260a6c15081e31d8a1fbc105842b016e288c2318467006a198451782470902059c3ce865501c204ac35186710eb20f8426d85e70bca160c2d9858087c3130425e8313059200321c7c65f0cc6199451682a505260a6c1508ec50fde082c21584c1054e) (q (ReplayFast.packedGroup 6 0x14343108e430c0e3abc39548518ea61cfa3f9c50d0c6e1ef2167c4c1059d1fbe29189328f8f0bbc0c385028f871444228831e8f7b1824334c6690ed102c67a882a7053602c23cfc44f0e851e7628386ea8eef199433189d1143e138c477440388061e745b4440388061dda3adc75b0ba91e765b0840115b1100e1fe840315b91b8e33286630cc21b8a3bbcb8507fe2baa385cb63003e2b8205ac6630cbe02a405a870b09c2277a3bac6091d620eda09dc77516d502c6058813a8eeb007c577475b83e6393a3a2c3fd0e871cb41db473d8e0a0eda398c8e911d6137446f470b8cc6197c05a88fa8a8718dc2a147098ece1cf2377c35b063d1bb65cb8b850d1e2d6a375c731098d16ee2dd86088dc728ac47a84e313b11aae30085ff00511a5619e8af88d0f240429a88fe8d0717ec48f4677934e19ce29289aa8ce324642fe89448a770d0c53f45398a7614e4054466d80d201ac44545b98cca197c45d88b70a6e22222c9c4510ad31444720447f93e627c4292892a88af24cc332866113c60f0629a89250a4a279201fc66d0cca19844af88b7140e019c3de8041007e278c2948934872f176c59d436782ce027410380e886c3164c2cf84d084ff0ac408f83cf093e0582117c2590c6108061d284c4825319742b4411b8cc2085c2cd85f2819b05bc09d40c7819a000c06340ef89623ccc0aa40ed83ba078465c407f805e0cc2014c1290052080403f802b0cc2197c3cf82a7096e0a6c1498f67001a024c115815d138e233c05f847f0af6185430b851708d500a601482a10536197c33084bd01da0fe450a86631462046c32f8661054e0a8425e80ef0fe600a47b4420181da003c1b041518af61852094c2a505362a24260835901db01fc09480ed005600cc26082a505362662094c0290cc2197c3318a31054e130425e82a505420a6c00880130276023c0f880ef10f21f1c4c287f301362b245238589004a285416489e081db198432f879f001a115c05286610cbe0a9c25b829b052603b404980911e460574467847f0e1215ec11780bf138d03b607680290cc2197c3318a31054e12f4150829b159203bc3f98129142a046e2c4870a81db198432f82a7097a0a8414d809901da03bc3f98129142a027443c811b027504a601484bd07ee0f041dd870904fd03b622b84d50ced02963328663060a3d6203fca8d054e12f415080ed014a04a41008305005212f4150829b02a20fcc0f4807e82a3198432f87f30cbe198426082a5054e0294094808d0f8e12dc1498161119e019c034896b141a0b9450e815101a61a54524899b004605fc47e407f8cbe19844c287f3014a04a4100830506c2026426082a5054e02343e384db0052198c5188655096e0a4c50a858914b619c403f8a7b02c2003c46780c9027e024458243618052198432f82a7097a0a8414d81f101de1b8c1fc89850fe62b2404f8a148403198432f82a7097a0a8410086610cbe198c51880a9054e130415282a1011a064c341412986c202a4330865f0cc628c44f084dd14ae02a4330865f13c20e5c3318a31084e029416e84dd05fa1bb439187610052199432a82a1053613ec26a812903e21b8c47b89848253198c33280a509f61354330865f0f3e0bac05489e1072e28c421382dd09ba0bf437587450d2600a415384bd096e0a84149809902c2233c0b28129081a296c0768a5d0fe6177c07443618cc2197c4f082a7098212f415282a1011a1f1c012820181da1fca0a8c57d0e1104a6527802914b6198432f84bd14aa0fcc1eb8a14815b15f471b40a5815a197c33084c1054a0a9c04687c70cca198c0a884d50252029427d4129854a0a4c32f866109820a9c04687c7096e0e340db86aa814b199432f866109820a94153808d0f8e054405684d50cc613f426d80a501520e6c0df8a310caa12f425b85331dc215a40bf874313361d141008acb0ebe3b9450a84230bca16cc20c8f3a815b029426086610cbe0d6479889fc814b198432f82a7096e0a4c0528161119d029605284c1054a0a9c04680290cc2197c3cf84bd054202b40078129005e0d84006809301da0fcc7af80cc825302b404c86610cbe029443c80370152130415282a7011a1f1c1cd81bf0cca12dc1c48a0d00d204a454980f101ea03cc51489c708de2a441af86110aaa2a621b0c34f005e016a056c6610cbe029443c84c1054a0a9c04687c7097a12dc15080ef0fe602b43ad8a8300d2283474a838882bf10ac1cd81bf02d61374012808905fe1a1c36d86ee815b197c33082a7054212f407787f30052130418783f913c22854012809d148d0296330865f0f3e02942dc800d00a6014433940a58cc2197c05289e109820a94153808d0f8e12dc1498361026202b40af88ce86c300a4330865f054e12f425b82a1053603bc09b87f3012a041c01283f7082628a452a8a15075e2872056c0030152198432f86631462278426e86651e46024c1b0847f0e12132c27d40a58cc2197c3cf84c1097a0c3c00883670b72003405280ad0fe516e632f86610152010c02285b912a502b632f866109820a94153808d0f8e00dc05481bf0736198c518842b097a0c3c008811b04163d5c01188fd052612dc1b3813102be233c18884d5015a3c8c0498e9908fe17540bf83890d550d9e25e84c1061e004408d865f0cc20a94153808d0f8e12dc150829301de) (ReplayFast.packedGroup 6 0xa1e0b5871d0e3619d43488087050e03a209ac135027209440644f4d8322060a7a0c1c50add3cf645980f310c13cee2b08e530a5d3ce62bf8465012a0f32799c07d00ee070e0e1808e9e631bd418d4f2f89420e1a570c2ef05d52b7e5708adf05513c9e0ab81b100f93c8e3168f250da13c760f9818297fb2ff400b8d109e33119404a8e3a8cfb07d40ea42b1856219f2783c2b11e0d29de174842f082929d653b8a7505513c5e19e89da9e23176c2744f0f87ae1642786c5db0b1907260e4856e9dff18ac23b86d89c8b11347224efb87420ba276aced50c8d1d4e17c87529dd3113471784c70dea3a0c5144ee794461d2a772c3fb1df93b86217849f08293b763788ed99c72244a766c3d1087a0ed2765c3b31d930bbc1fd82ea9d8f0ce416d4ebb93be0c7a715c33d1c55018e031800100bd3ae62bf83cd0796101c22d436f86de2b3a758c61d0c2609343194eab84a618ca74ac2130be53a4618382e89d1707d47274e37867a38da22dc45b09893a2600882d69cdf186c319828b0ca539862968e538e721c9a721c5b3082938fe1f283cb00060b6a71dc57f079d38de2638e339e3638ae5528a0986b62822695ce39057533b6289815298330d7c3f04bdb99da2ef600b8bda96c70e842b74b61863e2d4675d83b49623007c00c8bbc9603144c1f04aff8c3e14b2273c56109cd2be60c7818095bb0f6c1d941538aee054a50dc44d14352b6e0fa8a8e95ab0b6c1e883b493973bf4175835b05de272a567c30105d1186618282e88c2f1864267861695970d7c1714ac58d5a0a2255bc30505d52ab619c83d105b52a9619e87e094cf135453384c695473c4c3a94a93886217ca533c6f91d060c6c19c8a6705a52a4615584d509a12a3e0ee81d09513187c2954a83867a0c6c1ad82e905de1d4a53fc1f3030e060a2c7c5db0b1d237e46f84c694d334ac00b8c1894cf0f441d94a63830a06040ab8a57841e07f2114c33d089a3902113c227045129561ad87e09493077c0e8422984520aa2523c25901991d663ac8f250c5928c60eb85ac945f0e840e68572945b0cf41ec82be82ef061c0bb4a298e960c7c511c3fb1335287622682e905d60d6c1fd8a1b863e3aec3a54a159d061ad2509c02d1cdd28360da818094130ba44fec2ef057527e61c182e893e70f6c0ef8b1093c30bbc4efc35b05d1276e1ec8766939b077473081d0939738ec18d49c7805a0044155800c87c30aac2bb83e08ea31ca43a885be93871c843c449ab85de0ba24cdc35b1df9244e19e82be91bf3a0c1d947818e5a1d2a3b9cebb06391d9e74883b28ecb00b4048813102391d7636386fa8ea70cf415d474b889a0eda13fc09504fd1d061308ee88e7719643b9416782ce3ae239ac2ab12251c8e01a88de86cf10941b3471782ce2d42366c6631d8d179e32d85e68bcb196c2f2412d82ce04b2095c167025504be0b3812e8c8b195c32246478cae191a320c6570c81190e32b8642810705ac04145e38cb6178a044c16b011102160b5808481d305a407440e582d20392073c16901cd18b632c862c8d5b1c8c35646c78d9a1b1a34fc6cd0d3d1a2e366868a8d3b1c5c34e46898e2e1a22387c75d0e1d1ba63ae86e88e271e0438947338e821d2a34dc7410d351cbe3a9873a8e4b1d9c39a471f8eca1cca263c72f098d12c639284b08e3b1c7c258471b8e3a12c238cc71b09611b5e38c84b085131b5c14446d58daa0a22229c659090e17ec23b845293330aac71f408782d6021a0aac16502a923ae28b88ea845f1984117407f855e01fa1aac2ab06a91aa60b586a893230aac766498585563a224c1c2b115b525b621a8ee48ed305bc77f424f842a093a395c5391d55023e0b9808e811b05cc046413782de04da16bc2ab05ad04d60b78134827305bc09c4333855e0cca0b0c16d02c105760b6815c8ae319942b8456f8cca15ba16ac2ab05a90b6e15582da87970ac41e543c985620f221e3c2b1078d0b4e15582d285d70ab417542e9855a0ba21e6c2b107990f3e15883ce865f0abc1974337855e0cda075c17101d50cc61578330866b0abc19a46338cc218ca2fbc6630bed194e32f86528beb198c2fa45f38cc617ca2f8c6630be1194632f86508c9f197c327464d8cbe1932318c6610c6118be330862e8e0b095476c46b98eba1ae236cc28909623b7436c46cf8d9e0a2236dc2890db61b62176c2ad07060bb22ddc4c71c9e1cbc39587170ea61c143b485bb076d25ae1fe89678896257e18f89539d760eda39fc4c71c561cfa4a8c01b1545253619e8e56924b13041a98a93151e0cf422b45438a1a150a35dc7810d7524060bf84fc91ff0fec3a146af8d5e05e247ec01f003a2a1247dc2250a12393a39ec6630cbe17440f9873c91ef143c72548f18c2610f472540b38c6e02ca39ec4c70e5e393c38b86ab0e790546330865f02a123be3108b8891d7198432f84670af6184a474c4130ba9238674581f08e63199439888e109c6137c4e548e18cca198c50284e11399237e231833691bb198432f84610c251d563a087548ed71d043b547318cca198c39848d588ce184a466c6631199233e2fd8b98919b1ddc463c8f109ba238245dc621005122de2878e328d5f131c78886ae912b12dc237809508d122263328661015228842fe89b690f310f41db47158b0a23b2229c4530c8a1c54391878890ef)))) (q (q (ReplayFast.packedGroup 6 0x268a483c29b054a067414982310cca198c330865f054202fc0f489171242246c48e891f120e14d47a849c5805e0d3c19946738a4e19ca4dfc19d00b126a626082a5053606841ab8a6d0686115c59b495b86ca2cda3d8cb93015a2dfa208c62b0db10e26320857b16790bd61a18a6c821b0ff446f401d8cca197c26084b7021a104400e85130aaa3d141c4401d821a007426084b7070e0bd43d8895b12ff0d7c594495b8cca198c2b08a0485eb04345b282f514b11ec65af82f514a51046208810d85de04343d8895b16f6142c52a495b96f60ce43768e890a751ec63d885131d3e0e0c51347b1966e0074177856113be1ec4285850716e91ec6717872910a21c9477684e50ea3069c7c64641855a144c26843b183ea1d420b5c2a105263e1c36e401d803a137405483b1090e109c271810d05de136c3328655098212dc15282a105360ba40c9819d1f5206044688477048a3d6c46b87b1006e05ac1cc81bb0e3212c43908f250cf21e2431680850bb6019432085330715235e587819914d923360ee8e5a872f0e5c59e43bd853600ac0188138803b104432f83bd0af6198c2e784bd096e104c331865f077a10442bd85d10cc20ec421e86170536007479c8ebe868f2d9c00f8ae8803b0ef432f8663082215ec2e783bb003a2b6400b8a50803b130425b84110cbe19841d8843d077a15ec3098513070e141427184dd09b60bd452986650cc20a9414d801d068e0c5c5038529033a24d200ec4c106720d5c1a9801d1832266454c4411821a2dac17a8a60877b1374054810d05de136c208895b173a0ef434a85db0b6a0f447338b991cfa1a3c1d98b8688230ec421e84dd0152198432f8617043e10442bb83bd119a176c2db8e4f1695104633083b1087a197c3098b2909ba02a428988cd0b6a176c26084b7070e136c33284bd0e062cb459b8b3b06be1a3c2088a00919b3a8c5b4486b83360fd236ec6610cbe12dc14d846b1d7e185a1d8c4dd13ae0ef427184dd05de136c1d883390a52233436e46ed96f60cf45ae46dd965a18e619e8b26877b142c59643b19c8204345bd84dd05de13041de83530d2a0f441d88b770d1e399c7d28b6e87630f44331865f0b06176c2c38b790af6173c1fd863916de1cb41d846398cca0a8414d83b907ce07ac4bf43bd89c6137426d83478cca3cd4472410d85de19943318661098212dc2fc89a9015214247d685fb0c4204341a3863906a627c423483bd1c823db45bb43bd8cca13041a987271c7212dc4f884690152198c32f83d1077a39542e789ed0b6a0afc5ad46398d2a21ac31c8e671cfa0f44159868f0dba0fec1d88e4116dd1b7605486650cc6197c50b85b50dba0ed4376486b8bf212dc234868f0c711a562608eeb05a600441ab46399c822dda1a3c6650cc6130425b8a1f13ea22542378357138e0d4a086cfad135202a42fe85f90cca198c0868347137d04367d689a9015217ec2fc84b705360a4c08680f108de08c4444410d89b60bbc4d483391f5a14a427188cd0c42142405486630cc20434247863911c621ac19e8695138a2dda435c0a91eba2d4a34acfad0a52142419e8e97162d043626d82ef13520ce47d6852909c6233434a88d7084e0e5431286550e32043475b886a91af28dc19e8a388d2b1a5457d48cd8cca0b5c46d8f3511a121ae2fc84b705de26a40548fad0bf6189431384e3119a11a431084db0cc61984435833d1eb22ddc2bc85a71caa0baa435c4b708d202a433286630cc2197c5a98b59068615e42d3812d1caa173c43585b511c5233626d88cc821b138c7d689a9015217ec17784db11ae0434466cf351199235e2718fad135202a42fe82ef09b63cd446b4fb1845a27027d6c9a913af0bbc7d686e2938b075c2ba85a893533ec426e86210a4627142fe85fb167617e414d8293045a17e433184c1096e26a44eb83530d1e11a24e2c5f9098212dc14d829312660d4c59d868f045a11a44e24a5594aa0ba22dec6370b793ec67d68fa89f5f112c5974fad89b63cd2729ce530a613eae2bd84149f530bbc33186610dc6138426e88f89f4f07840bd4fa59cfa0ed27b9cf7316aa0f6c55a4fa39ef62bba7d0cf631651395625b83b908d12c9633186610aea169c1e88b2f1caa2c927cfc40115a50ade78982b69ed73d14513ca8d144b006c56948d38cca198446984df1295275e3318661144a17f44dc45438e7e150a4e2c6630cbe289c35589c493ab3dac59b48eb8cc2197c4cf89d70bfa27520a8c29b05260544475822a91bb15fc46e4f9786f23e5a537c1dd14dd3e76332865f06ee15527cdc2ef1e293e660fe81829f2f2a6400d8ae49f2b0ce415d4f9387f63e461eb88de9f1f12f41dc83f29f1b061c0c04f8b9d920af27c4c50d0dd53e1e05681fc9f0b0cfc3f049638cc2222429b896312a93e0e79287189f030f447bfcf1305793df67ba85c092c714dc4b14f7b802e29827bcc44b076d3dde225874292cb14d44b24f758eaa399a72dce5b03a1258e2fe89629ee70f5c1ee8abc9ee3172c7b34f6f970a18dc5c34f6b967e18dc59e4f69971e18dc5c54f6785420a4c0fe4f65806205727b1c01914991a1e332865f0d0d3d762fd8e4a9eb32dcc5af82f116a5256e5b58b5d05e22e3a482c53512b51a1e7ac868712093d6629c86650cbe24d429b89389ea70bc478a4f518b0e2e427a7c5530ca5) (q (ReplayFast.packedGroup 6 0x134c5b988cb0a52138e47289f509c63c52465c05316a62c5c3988b370a0e198c33087271d2e38e40eb85ab07a226ac15e473180a62cdc39888bb92fe2cb2398c29b054a067402984c1096e0e1c59b86650cc21cc449b8a070ac2149c45d89e48e630a6c152819d00a6130425b8387166e232c294845706a60b0c26a87311665232e14d82a5033a014c26084b7070e2cdc33289350ac2148c22b88bb86a6135459948a985de0af22decf750b7921ae36181d08f8f014c596473d8cbe198426584c90c2610f428385350e1738f418c46738cca198c4fa858513d1150633286630cc227dc47384df13f50d1e33286630cc20a9414d89fb068e27d2270c33d05763c6c28584c6868f14940ce892e80a71324332865f00a63e742aa827f86fa23f4594405380a62cda118c4e102f1014e0298b2f0992141c1188541068e1584717872f0a560ce413f88d7005e0cd421e868284ff09fc2fc85331175150613f83470bf214cc45d8561015217ec2838682868f09fc59984d3138e09fc01486371666134c25e805309aa0fcc11885070cca19841a38b9716b60f5c50887270a4e241a1a3c27f0a0e132c331865f054a0a8414d82930b9e0fec39e8b22864b00a4332866112ca2582118c27f04620e34192827f00a608c40548561005218842a084cb0cbe198c1a385cf07f6141c269873d169515065be84d3170508c6029827f0ce61c2c2fc8507099212dc3e38b7d0ac214bc19c823108da00d458c833306b638bc39388511cbe15043a881788f8f014c13f86730e1617e428384c9097a12dc15282a105360a4c26a84d307e62d545c18b190c4214c439383390696397c1188a751e0605f42368abd0eeb075c391c00f02620244065470b8e5e391a339c3470ce609fc28386830bf6394a341c4cb0cbe198c47f85ce8ce709fc265865f0cc60d1c2e783fb0a0e132419c823108a710f43a142318bf21984152829b05260cd401a802f0462068433886ab0d050d1e13f85f900a6132433082a505360a4c1a38339071a18dc7b78453066a00d4017823116120684227867088a717e41a3838d1ede18dc2838661097a12dc152829b08da114c5cb86210ce613545ad83f307ae067449e46738a0e2e2c2b08e6088a713343318661097a135c5ad8b1f06963a5c53e81d710d616aa1c6c0a90a4600a21a3c5070cca198c18786370052188419284d509a62d6458e87271cbe38e40bc87c705750c9605485610a0e198c330832509ae2d5c58d87271cbe38e40be82bf03ae0f442d54325815200a42b088ee861f141c3938f3b0e722e2c29884d30c422e5a13fc65f0cc2132c264827f0c262cfa13fc05309961324330865f096e0a6c149827f1cf211b213fc30f087a141c029827f170e2e747338e7d076e1004577430f887a141c02984cb0cc6197c2e783fb061e1d0c5c3430f89920542167c03300f909fe26584c90cc2197c46a413b8c6e1dd202ac4010e85014e26484cb0982015409e813b006a118c04a82a7022e09fc1e682cd06b2014c783413b864a0b3c02a85330e46132446e84c1096e0a6c1498231061e114c1c6803302762bd42b08673068e134c385467385360a940ce84cd0cc2188448f887711ae19cc07a884f026e014c7344453899223741928533015a22ea187c4c911ba02fa167c055027a1c8c26488dd05360a4c48e8231059e0c8405f86650cc20a9414d89c1134e14a40ce891a859f132446e8293053604f448e8231015209ac3328661061e0b3c04980bf026e27044db884b0bf603d4585430f8992237448b80a8859f132c1e784c911ba0a4c14d8231075a0c5425e84b7083216cc05f80a90cca19844e08453136d015639184cb099212f425b82a505420a4c4548055061e232c0b0815d00e6118c04a82a71e0e0f3416882cf001e0fe426981930301232e39184c911ba199433088cb13ae118c13f88c106f217ec09d49d78cca1984465829b052608c458585fd11450c3e4548af5064a1584187891d8992237414d8293006a118c04a822d023d0c3e26684cb099212f425b829302c205742318095054e3c1c1e682d1059e066c1fc84d31665015639184cd0996197c26084bd096e0a4c05480290a4614944998321123a05840ae8379012a3c1c1e682d1059e066c02a83f9061e134c3818922923b02a401485250cbe0a9414d819d110922a626488dd0cbe12dc14d829301e20574118891d017e22a248ec4c911ba0a4c14d80f1046212dc0ae83250cca198448e89d71196228c2fe813a93af0a4c07884b702ba158409d8293053608c433080bf1666229c26989c78c422cea48ec4c911ba245e1928533015a275213fc4c904fe0a9a192ca25122d0a9e01a8463066909fe26084cb0e460c8404a83cd059a0d6419284cd054e12dc149816104fe045c0298ef8922f1c8c4e38917123a1c8c1be8a8c938f2b941be8a849347227c44880d50fa5245e39184c91f3a3e5a483ce39057d1c8e26488dd099a0a6c14987230462132426687231d3e237448b84d7138a235c48349178992133439188dd017e245a45dcb3713aa22ec05489a189a61584599499d8096023a48bc99d0cca197c26084bd13462ca4593830f149a0bcc48b89a091772cfc4ea88bb1675268e264899d015a237459e8b3f0cbe18dc05480290a4a1e64490499d89923a7c59b491d803e2d9248bc99d0a6a) (ReplayFast.packedGroup 6 0x238433942c39266199449685350fc10826331866113f6149449741978cca198c33089f713ea161c4bb41899e6a009a089c44d0769009e3328663166e044c2b080270a062cca013c113004e149c59b856103122ccc19e84d509a62c545ac833d0a0e1bac337817d03ba2d020c4c2ef0226009c2938b37059615840c4873100a6141c26586630cc22c5c5b984d509a62d4c5bb8349098e1bac78d866f057a05f478183d70b122aec5b78a0b05ca260a013cb370226158402985070cca198c0138b7309aa140c7cd8b52804f2cdc1658029022614dc2b0856503121cc402984cb0cc6198432f8655098212dc01382c313ca257447389fb07160b9403982090b9e27bc45985b5083e122c0b2826b163e17943ab87630efe1b6c3228197061d0b0e02984c105860d4a013c2cb00522cdc08985370312014c33286630cc2130425b8503004e282c47c896913ba0e2c0388f3f0f89009e33286630a060b2c59b81130ac2014c33084c1004e27241a982d1059a135c39a89cf1ebe16244b94027966e044c2b08a3b059600a429b856303121cc416e80530a0e195421380270b6238bc39e86f5171e0c6431d843f0e39009e33084c1096e0bec17e82b306a627944ae88e7071601c401387ba82270b2c0c4873105ba014c26586650cc6198432f84c11456281c47a8209022616cc2e782e50a062764371842716e617943af85b1058e27dc1a984d7062d0b1e1ca833d05f5044e2608053096e198433282cb0312281c1c58663145600a43988b370226135c269835313ee238c2da8a190f8e389c19e86e316ad044e02986650cc20a9414d831713ee0b1c08980370686069458b819912950b1e33086630cca28ac014805309b2238c28185b505ca2862089c6610cca23d43318a2b0052135408982c705ca284450c83630b6a2c7c0c58a5c8227135401484cb0992198432f86e305d629e47b489990226184a18bc0530cca1984260835305860b3426a86e306c62842165c1890e622cdc02984cb0cca198c260831706a61f1c21184d90a060b2c05484e306ba27d44f182e513da16d459e435d80a6141c471863706ba1bb2271c6650cc6197c25e85cf015a0b941f98a0513c627fc19e858516b10b2e17784c100a60d4c26586630cbe0a9414d85230596173c172819d08ad0b2e29285230982014c1a989330a0e162c1658b9916ba235459042cb89961324330865f0595108e59b89a109c61f1c0c48423166d138e05484d30f8e1304029831706a606243988b370a0e1994331852d1ed2138c2c5c0530a0e18dc2fd88e30e1514b605484d30982014c1a98665096e02b4234852d16ae2e3c19e85fb13e114b602984b7015a11a4265865f0cc6173c05484c106a6141c332852d0bf6138e5ae86ed09c514b63328a0305ca1dda18bc73100a6199433184d509ae0c5c2968b1716e62ddc3108b7b0b162de42ed88ef11e5162e32f86610992132c30a821f0c2610f402986630b9e174405683fb03e62dbc73a8b428a5b0c5c05484d703121cc459b852d0b16108c5cc458b8a0e18dc2fd8b97015a1a0c5c1452d966e06243108b3f0847197c33084cb0992184c21e88f686bb197c33084cb099223c218bc4d709aa06240298b370a0e132c26486610cbe15842918b73171218845c782cb8c2610f438541898e622cdc1ad835d059606243f782c305d10626165835d09ae13540c4835b0e6214b477e82e905860b1c2c58317022626642118b8914f20d0c33943178996132433286610cbe0a9414d86130c720c5c294819d128518e605486650ce6233c4f844238cca1e644cc842311ae0d0c496458b8cca2394294879911a114b6165835d09ae135459b818906ca0d6c39886650cc62a2c54b8a9d05d20b1c38a8a4485970d7426b84d5166e062429c835b0e62199433082a5052600a4192853511ea3bf417482c305960b1c4fb8a1106860c5c510836302263b8c211802b036d108e535818b1485044e02984cb0992198432f84b70786225423581130c290d8e33086630cca28ac5c485891ebe26021aec35d09820d6c39884bd06260ba21aec4c100a60d4c0c48731166e199433184db09a6140c177852d0fde0d741b1835b0a0e0a94150829b0526108c5518b128847130402983530a0e199431c842311ca23b419e858a8c732a8c26584c90cc2197c5ac862116ba3bf47c7861288471994152829b084627a4294819d1275108e33286630caa11ec2c5833d13ea19cc1048423147a3cda2d2cedb0e35162e5ac86730b1614a474b452d8cca198401485350c7227da0c4cb3706b61cc402986650cc61984150829b14722c5c46580290a6a123c51588f505d20bbc4778b5303122dcc2698b77069228442c481e913010d260298b53166e141c7c041898cca1984260805306a627dc1a283490cc628ac104850709b6062426c863f07a2169415e89810dbe05d4397852c8c7f160c33086630cca28ac0148655142216ac21181d70e4212c43b085e30c7e3a5c0cb86da91df014c26a8b730316294a465c053162e0d6c3988b370cca198c46584d509ae2dcc5bb856105d20b1c529871583161c5447948cb966e014c260835311961fbe29a87ee9197014c58b8b53166e141c332866311962ddc26c850305de3c5429488d58dd61c9c3378e3902fa162c15e48cb966e014c5a984c106a60d6c28386650cc6))) (q (q (ReplayFast.packedGroup 6 0xa4c0fe8415173a07d42008838825712f41fb8b990b0a161c41740af9dc63e82023c293054a0a8414d8ec5008d029e2c3897480df100446f40578cc2197c088810f0c2d011e25b829302ba0584032804700ae13041ab848101e202d415282a10536069402f862d0ef6199c09681e7016a009c331866100de16a42bb8f7a80df2cb41a18b1d03323d24484405f8cca0a8414d85830b0e07c402f890d0a5225da02fc5230a4a242202bc4c106ae120409080f1016a2cb4152829b013204ac0d286a70cce19d43bd862d0b06161c7af8eef0026023c02987b5032e242401c86a8808f120409084b7052605740788041016a0a8414d8037025a1a8433386fd0ef618b42c185850b0e011c00781e91ddd011e25b829302ba05840188fa105ba199426082a105361e6402383530022016403782e9058207ac027c2c312f9011e0328665097a0a8414d806100be004403783f903e225ec4be848f072214d41b44041896e0a4c0148f43014e05840ae8047048e0102023c4c1032a0d5c097806506a60acc0088037015200a429280b51f420ab459686610cbe195402780570fa2011c0a781690856044408780950736057c35488730c2e02bc33c8b87088612c2027c65f10462d344cc4041898206541ab812f01e201941a98011006e00a405480b51f420484240812d0d4e199c33a877b0d5218b42c185850296013c0378ee50081052e32f84bd0f7e0ac41fb412f898206541ab8fa1055a066a023c047104502ae240812e814f13040ca8357006e02a40148525016a197c32a80ab06ba029c3eb87d10fba05941238481025a013c35386671d6e1e8433a877b037e0e6c354862d0296053414485e10e31029e00d80a6829f208c02787a8815f120423d88570582219a053c35d015613040ca8357006e02a401485250cbe029c4428813009e091c24087af025a1aa433a86a6814f10ac1058169098206541ab8037015200a4596850b0caa034406980a70082013c05781bf07361aa434086751db6053c7be85e2829f18ac31486d5029e1c72057c42b041613040ca8357006e00a4596850b1f42197c3e087a91ee2091c240812d1ece1a942d980ad1db6178c15b858511bd0106260819506a60d5c0088037015200a429280b51f420ab432f84bd104625041238481025a1a9c33386750ef61aa431687b30b0616142c38041127e244400683bb015e0fda1aec4c1032a0d4c1598357006e02a401485251f42009c33186610cbe011402b804d110a1f743d980d101a6057c053894112463dc417282c10b4e24e403b893f00d2161454e40ab898206541a98357002200dc05480290a4a3e84156865f0caa0a6c078835d026e0114382804d110a1f743d9800d02ca04fc0a0820b037e1aa4055868512220904144435d898206541a980a9016a3e84013835d0d1e107c21385db0ac22e645c8857f0c81109e7d084c1032a0d4c0528b32883f3e8405683ad098206541a980a5015202d40138b9d171615fc2b086410f610d760788029016a197c25b846b0172087c213835d0b0a107c59684c1032a0d4c2858fa10cbe287422682c1141d109e596838d0a163e8425e84b70b66105477e835b06361bdc361867d168e100450d435d81e212dc2358029016a2cb432f835d089a107e5c282b70af62e1a1aec8730fd2082c215873a856f3e84260819506a6029405480b5004e2e1c5be86410ac22dfa0cac38d126506263328661031224ac4a28523128506260ca86650cc238b40c440b5816a3e8405282b7164d0b6636f835b1e610ade05a8b2d004e199433184fb05de144455140b585b202d45998027003a2cb428886630cc22cec34785790b4e2c9c1e8833d056d0b667d080b5015a2ccc013801d165a14443108b3d0bb61ca473387250e6613a478686630cc20a9414d819d161e05d44a740b5883e02d45be835d165a112c2888fa1004e0d2473f82d906720cf41e8899116ad0b665be8fa1165a009c1a48e7f06720f4416d82d886bb3e845968f090022003c1758b5715820fec78b40b5816a2cb42888b2f08963e8459680271cfe0f441a48339067a0b6c59343499c5e1bd47338e7d06ba0c6205ac027003a107c2fc84b708d22cb426082a5054200441a480b506a6064c22585fb072a1502211c0270cc6198433d441f965a107c21184c106ae2cb4288856900a60d0c73f802707a226144c88a7b07b62992211c511054a0a8414d82931cda29d220fcfaf16590e5619e8b5486c73a0c18f835d86b63a1c77e43498cca198c15282a11e12274c4e8819309be231a18bc3fb1d4e3bf2187c33d1c910bf6596833d06862d5c4cc8a7885f7009c2bd8640859b1cfc77642cb937603cc43842c781263aca05ac2a505423c240c980b4841308244fa42c38a4a242a013c4c91ed6009a0c4c6650cc211fa031c90f0a4e2602029c2a505420a6c1498343067a29c2013c053004e13c479a405380a62cb459b818905360a940ce84c100a613541a984d305960cf416682e916760cf414d82a5033a130402984d506a6142c16184c100a612dc1c584d506a624cc14d82a5033a009c26586630cc2197c46b802b058e14dc10485251d5201cc038817f1166018c02e85d1131e02c42db87e701a22baa166c4c1096e0e1c45d84568597062426a8b26858f130402984d506a6134c26686650cc20a8414d819713ee) (ReplayFast.packedGroup 6 0x176c2638b8f1e3613ec05282ef16ba1bb415d404385260a847d080ad03fa00fc596866109820a9414d818300e20d4c0278043001e07a40d2805311ae24c448485871675013e013832880873e8401f8293054202b40fe818300e2061c01382ad09a2000c05a86650cc612f414d81eb00860fe41e6843d015e13ec172804f169e2b345cc8b210dda2d740ef83dd1325013e01f8003097a0fe41e684c106a6009c7d082ad09a200740208661054a0a6c3208f390c222cdc0ce8137009e0f0408781971609013e25e83f9165a199419e805116b2161c2c2804e815f3e840c18071030a069c596850b15ae0ba41ad8551166e0c7c37987091dda2cca038c0a51e69010e0018fa1097a0bac1e582c907f100fe00e8fa1004e198c33084c1096e0a84149803f0086034c09580af01d602b405b857f03fa011407f83bf0786169c77e8071071503ae020803f01a604ac7d082ad0202066c075414b802e2eba097c7290e4a139a075c4bd054203ac596850b096e0a4c5978aaf021610540fe8b3d0b6a16dc41c87df013a237a085c29305360a841528b23165e009c331865f0af62c942e885cf167607cc1fd89f2820304ac330865f096e0a6c149810080e30614038805b06a602941cb8b328213217445780f31349034e095810b007e010c2608357015e0074097810901220a9414d81a1016a235c25e82a101d6198425b829b103624c444087d9041610ac0698929082a16cc39d85830b0a161c1fb81eb12150426152829b034213041ab8b2d096e11ac0848188825f15fc05b80ff054a0a6c0d084c106ae2cb401386630cc20a841498093077e08ac2d382db03d6014c0878af111ae2aa457b81db121103fe330865f05360a4c07f40b7812a119408b4043807e0074021812b016e00c40a5843d0232087c596850b1f42009c15282a105360a4c085812f1d420d6c18d86f70d860e2433e8b2282973e8400e803f008604ac05b8031054a0a6c0d084c106ae2cb4285802703121194085831d0dee39f409782fb0c822cbc2bb83b5076e0f4420082db1ce104be26084b707162a34596895b135102de152829b034213041ab86610cbe116430b843d016e042c087c6650cc2043c33b86650cc23cf429288b101e6217a087c915103603cc44040b7965a02dc72b410b85ea2cb2084cb2f089a2bd2021c0b5005a00ac021804512a104163fb888301ee21fa022cfa1004e198432f84b705360a4c320857f0201010e59b802b054a0a4c0db84c1096e0e2c016801d008616e4546813f15e9010e5968365151900fe00e80411f42009c26084b7054a0a6c14980b1020a0ef4084876902160114021813708d615fc320838b036e2bd477e83b913222cdc343810f007e2492087c5391206043a084c6610cbe0a6c1498617021208aa087c6650a72241201fc661027e00fc29288b8820b02c47d082ad0cc2197c087812d0c2e003410f8b2d0a160a6c08281371d3a2bdc5828e5d15e104b67d082ad096e0a6c0068107026e024c235410f9f420ab4330865f096e0a6c0788137021e185c734846a821f03c422c410188d603fe1158616816302d47bd401d816a198432f84b70526057400e81010206185c59f40478536004c00880cc803b007425b829302ba05840188fa1055a011c052812b00ae00344cc88db1e6a235c0a586611262234c17e4047808e007425b829302ba058401880b50cc2130425e82a106a602c40578091012a015c0758acd07ea1bb43f3809d13d502c62608353003a2cb433080b1001e053402988d7126102c625e82a101d613041a9801d0cc201443f380270cc20a94150829b052602c45558f61131225e455981dd159102c633082a10536026c0f3897880a312f415080eb165a199433082a505360cf455a8a4f01c21fb4293819d0fb5011e00e84b7052605747d082ad165a198426084bd0542011c1a98861067a014c0cd80eb156a1f3c0708a4e808f0074332866110ea12dc149815d02c200c402080b51f420a8414d80a5008e04440878091012a015c438884f169e04b451f8b8f170e121c2d984230ace1d040f58834808f199433088751f420ab4006814b11b621842938820803b12dc149815d02c200c405a8665003a091412380ff025e02bc028814b008e236c40d8523103d011e05a82a50536011c376819d1035011e01386630cc20a8414d80b0803b12dc149815d02c200c402080b5004e198c33082a10536011c07f80af029604bc028801d016315dc2d485a70182079a00ec583016a3e8459680270162053c052801106aa2e3c29d801d10a5053e07880b50cca12f43768b5d10be2174292848708ee206c31687710e2611541d6814d159a0fd41ec8858829b0a9414d800f034902c605a8fa1004e198c33084b708d202b43478579173a1bb42d385b51caa216a028c4b7052605840ae8031015e052c05a86650cc2197c14d80b1071e040408180cd0c2e26640288acd0dda298407087e50a4a1f62097c4b705260574330865f025604bc08081030c2d04be25b829302c202d407f815d006202bc0a58b2d0cca0a9414d812f001e004c02981a510be149440d412f825e161c7a4414b89820d5c4cc8352825f1994150829b03e220cc291882c825702d459f40ff896e0a4c0ae82a10536024407f809500ae2e1c5a7812d084607ac095412d969e2e1c25e84b70542)) (q (ReplayFast.packedGroup 6 0x53619e831a825b095409b412b8066145c19a410f895612b425785fd04c23c8a085c21b0d99040610285870bc503ae24e80ea81ff01ec03c849f04ea3d92075c2770b9a193a071c5470add034e2b9856f017f18c428980b782a618ca05ac43b0bed02ce2ca825309a2144c31840b180c2016c0e3808c815f06440fc8182803b007475c40ad803a116a054c01d044d029e00e820080c70074539405f803a3bca028c01d0989010e00e82a8808308cc1458234805307bc14a81ec804f0ff4171401d803a009c28b86610cbe0a94150829b05262c8c014843d0c2e087c1158035066e3d8c594804106f22cdc0db85071c9e07cc0c24029804e007428b88dd165e00a4021840316520edc73e8e670a0e2cdc750837d11f9010e013801d0a2e23745978029167a010459b8507098e3a0c7cf83b680530074013851702a1009e00e8043099e009c7ce827f1d3d009e59b8fa30a121bac263866f1d06018c02880290152198c33085610a4a017c1e885ab03ae009c332866316662c3c0bb84fc80bf014405480290a4a0a6c149822d014e3e8c32f82a5033a0ed4490843d00bd018e59d8051005218847d140519f46142439680a7008627542ba8fa300a218845a585fb0bfa1424331865f076e0fec3ad405180a20fec0568fa30d56029c284874280a3010c4ea80ad0aea2cec7d186ab166e029c28486650cc6198432f82a505420a6c14985d503e60144599856114561bac26386c71d062c8c0e88589076901463318665004e13f44ea865f0baa010c2ba80ad16763e8c3558b3705360a4c11680a70a12007433082a5054205fc0ce81e900a2258c1908ea900c614dc7408a2a815b2cdc14d82930086275411680a7075a007401386650cc6198415289c10a6e14d42b08957135e06dc1bc80ad0b9605fc4da84fd0d4502b6331865f097a12dc47440a7814e010c597857d13a9029e59780430af200a44e38fa280c71994330806312f1029616588c4811703d4427407192ae25642fd895480bf197c35585fd128d01660c386ae808f16441da8e830e99010e023804280af142472840538cd2181a021c043003a0abc01384d0808f3e8c02380530c4217ec054838d032a158429280270cca198c3308b3b1666169c2d484fb07a2075c17782c1164e3c7c58740539f46011c35586650cc20a6c149802900a614dc7d840538a6600a44ea8fa3008e1aac28480270cca198c330865f05360a4c2e881f3045a255c4e0817f0ac213f47278b4880a31cac19240478a663e8c331865f05360a4c11680470c4200a44ea85cf0ba221dc05f83fb1f46142400e84c70dce3a0c028888908c638a2028c3fb0052009c33286630ac214dc29a8b3309fa13ec17782e3165205fc1728324808f198c32f80470b9e14cc00e82af004e197c152829b13aa02a401481950a4a13440ce8327128d011e14d85331f46009c33286630cc20a9415080471676169c2d489d5167a06540598b3309f606740f3808b12d9013e36381d2808f2cec33180270cc2169c14d8293045a3e8c02380ad1649011e01384c1097a12dc209868f077239ac186870311d5010e00e8515166d010600e85151f3900fe1ed8e7e803b2b4c33286630cc20a9414d801d007e01045158527033a253a020c01d007e12f41508ebd008629340b48663003a199401f8523165a0d0419d838d016a195407080e3008223240688045132a16cc7b340419f420ab40588663003a199401f8523054a0a6c294894903422cb419e84b705260574020819b15690116249826b1ded010e33286630cc21fac29187f0808312dc149816102ba015c4cc403f816a2cfc00e803f098201041a98fa1004e198c330865f097a12dc02182eb05d21a5402283bb082a15ec2e880470122265c752404782d63e82022cfa1055a130425b804480870a847d084c100820d4c05282a503260a6c00e803f033a004425e84b700860b94023804f0562024420a810b155d013e7d0816b0305011e75082a5052626640db8180808700447d082ad098212dc77e8043008b266450980450715010e7d08efd055a198432f829b000e060c0c08f5b00b204b430b8ef91d7d010600e8346807f199433184c1054a0a6c1ab81a50411007601f8041016a130425e84b705420a4c021801d008e0d4c02885750aee10540fe8b9d0dda013a028c0270cc6198425e85a70b5203041fa40479f42009c3318661097a12dc150829b00260d540f38f2b05d500767d082a10526014401f804300be000c000801d1f420ab401386630cbe15ec2e884d10dba014c02381170c220452029c03f0086017c2bd865f0cc6173c1fd85d103e62cb4038833d00a60e545a08b59001e27cc55a4071807e010c038801714b501c625e83f309820d4c33082a1053601c40f58f73014e27aa038c66105420a6c007814d03d2235c49885871211017e05a86650cc2130425e82a105362e645c3805f06a60fcc5ae86ed07ae27ac4f485870a4a25d4493814d03d5017e05a8fa1165a1304052801311b600440388b8f06ae14ec02f854080a307f402880710305014614982a103fa010c01f801d00822cb428584c106a6014419e805311c60e545ac800f0b6a3dcc46f4051897a0fcc25b8415009e2e1473888ad13ce036c4c5404f8b6a16dc4c64043965a142c05a8fa1004e199433180ad008615fc2bc8b9d1732) (ReplayFast.packedGroup 6 0x130c15180810c2e02e406d85730bea17dc5c6886d0b66160c2b081bf0c861e0c3c58f250db618b4101847b1062167443240db80e205bc0b987a714be0094011885509f2205a041c02314bd020630f84bf09720a7c14880810ca6193c2f985130aee186a040c16d02de202c14385c5107603445684071897205bc14885f900e2193c04185c50b8602040fb8287050a03cc434883b01b62b42142c16d112622fc06a8ad083ef05b40b882990bf218c40b9816302de130c15188a10f7226ec42487e31366261c32c8481048e036c210848d03fe098c3108ae70bd215cc4db81bf07361b62040c5f909720a4432785b30ca20a64318816d02c605c4220844f089207dc110808b0cb2020407a82851346227c210871b0e1e1012040c65902da05cc0b1816f0ffe1e9441b884701a207fc1318421080a1c4438686270d2e1b3c36b808101cd07de0b6816f08ad020e03882990bf218c40b6816f010607dc22bc0f901ee17fc40841f78bf212e4148864f0b6619440b9816f08aa07dc22b828501ea1e941cd8393109615244214457844210ac10582990bf218c40458659089211040b9816302de130c15180a50e42136c3b085730bc6188c36c841f01ea1e940df884a883f05cc0b687ab037e228a0fbc2990bf218c4045822109720a44328864f0b66107c0fb445582da05bc45280f51099022e0b6816f0115107e0b9816f050a03d413387a5104e0e6c2a5884a850b05cc0b687ab07360e4c4518549113508860b6816f02e21f2c07a87d283ef0a0414284490882058c21587210ec207da041c5f909720a44038864f0b660a64318817302da058c26182a302e2020c2b98457044222843dc89bb0fc626e44db8659048e082c21581bf083e19e434b86db028a0504111c6a902460392110c17302da058c1108223050e03cc46188c50f5a1154460445782e6058c0b78171109221c443787a70f9a21b4110822308ab1964105842b037e1b6c20fc76303ef18842f140838bf212e414880710c9e16cc32882990c6205b40b784db010608941108223083e07dc43780f3118507de14385b302e6058c0b7865b041610ac2f287570ebe1d8c36587b70db61154052845701e6124424681430f4e218c43481f70372154c2e6882488af14cc0b9816d0f5a0c7c0dc88c10a96222a22ac53302e605b421f80f30f5a0c7c1c988c10a9222d221fc53302e605bc3d3831f072621b42a48862883f0a642fc863102da05bc20e862510e11076079848111890a1e0b6816f02e21f5407987cc814b196c105842b0b4a1792041c53302e605b40b1816f02e222843dc89bb10921f8c4dc86590902082c21585e50ebe1d843db831f136e15244d6849107261c82038c2990bf218c40b9816d02c605bc26182a302e202e432b80a5083e22843dc89bb10921f8c2498481087e10740dd81bf037a06e433889b711b201c40e4857309ea13dc2a689b9133e26b42158025073201a438e82870cea048c041441d82de212414c85f90c6226ec240824702da2284249826b02e21f8c0b987b90cae058c26182a3083a1b6c3c587630c9216cc22a89b70ae6136c22b89b909e6267c1cc84290db1115e14c85f90c6226ec0b887e3085618842f3445582c61b6c3a481710fc605cc3dc84bf053e0e6c18f86d909b610ac2fa89b8883b05b4450849304d605c43f181730f72195c25f829f02c6081c0ff820b040623644c389b912de110c4db839b08aa17d41df85b30b8e26c432489b3083a270a22ac4db09f204a44cf874708521c82221c4c3054613d42b9443f853217e4318816d02de02e4052841f109226ec12388a1092609ac0b987b90cae130c15185330ade26dc29b81bf073601c40b887e302e61ee40b688a102c60a8c14881b700ca108c4c3817f11b2008c1038427810e19d436a442381a207fc5628154814b05b40b786010bfa029220fc16d02de17ec045c08b114d018e1a78011138a0cd4154806305ad106e1fe8adc882f11841e3840385c601421fcc2a3053205bc0b989be87e70ba477e82ef07f60ac214dc3bb05350fae3278ced0ca50f0624f815c877f085c2ce85f6877b0fac02843bb85d60e7c77e43a98a3e16421cbc1a3089e3b421cac335073a0cda1c8c34f06610e3e2068efc871b141c393438b8a2a0cda1c4c30509aa13fa1b2c19902f10d76200813a86ab192c2aa43478a0e3cea1a0c4011ce904ee286813a867705cc0b6832986f201da193c5e90b510c9634886d2842b091c316420d842a08340c141a3889e0eda0cfc19f052e068a18fc1bf073604a218dc20b0856039c7aa808685fb106c259841685f7019c133815485f3082c2f142f5889e0ed2171c435085a0baa161c47108de125c15bc40b1df90ac61d98e8f05790aa6019837906650a9677e85590ab6144c0754205840a3bec2b841c585d23bf4217831282c307140b0820505d10a8628a837d06650a6e18982ea85270e941ac427f8422060a12ac6170c3a15dc31942458aba07142b9423585d23bf40bbc49502ed08ce2258b60844f3e0c316420985f20aea102c3a90ae108060da818483df17442eb84310bed07b6250865083d70bcc15d41c789423d3a0cbc4f9032506562308e3a83130ccc1748177885e029a0b5c30300a1059625184a50ab905861d0854d038a15c20afc49b00a1054632585ce829f155c2ae8a2f0301))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c2d9899f090210a402240e382e21f8c0b7884902da22840b185830b3a166c4d882cb08fa109411340b780721e6c0b688a100e205bc14c84c30546197432b8659148226dc05c82cb0c1602dc2b94081807206ec0d4808102e21f8c0b7884902e61ee40b688a100e212fc14f816305320a8c14486d10d0a3d2c0798f25133e065c46c802306ce26c407186330bee0b2c27989b7073614940448919047700dc0d24197807206ec0d4808102e61ee40388443032e0e6c4db41bb8f3605b4450816f04d6098c05c830d130d06a60b78039109205b44508299047e091c4b783250595065e0b887e302de21240b987b902da228425f816305121b447a58f2501e6267c08580e3136211f4212809d0db2050c07240f39e961a1421481f681c7160c2cc82cb090218b2040c1730f7206f40df88d9088626da01cc07102e605b40b1816f050e0204079823b0f2a1eb401c84a7095a12ac2128421085210ac45e88bf1156230c07181230172065c0d486db037a06fc43e8239118106a625f816d040e080c43e888f0b3a042a0cbc4bf053e05b43c5877d0c8a16cc2f985830b320a12091c4bf09720a7c14885c3023717d41f585f281c705b43ca816f04b60984449830d017100e60b6808101e605cc3d6879504760a1c038829f02c605bc14c80e310fa008c0de8207023602e409188c10cba0e6c0cb825b11260c3446184df00723d5c044809901361a044478edb0bce160c0f8403982da05bc14c82a3006e00e40d28104832f081c0de8023051206a434281ba824705cc0b687ad02c6130c151856f0a92042445a807b11160e4c336825d1466109a08dc287040e05cc0b680f30f5a06f4011823b02c6130c151865704c206a436d828902461e2c342808909520e6c32388c10a6615ba071c16d010203cc0b987ad0f2a0a1c038816302de0a640cb80e3050207fc10582031126230c447844311820e6c18680b9023616cc2e388bf091619143c48721083a0c962cd8632823705b40b780f30f2a0c3405c81730f5a0e6c11d84bf053e058c08d85f51d2a1074462861709b6160c5cd862d0ef21dec3db87210c7a0c7a186c4bf09720a7c14885c50bea0fac74a40e3810203cc0b680e304ba096c445817f1125042626182a30a9615ba071c08101e6065c0b9816d0f5a01c40b1816f0532130c1518109037206fc44588c101c615bc11c85330a9a152c45588b5017209541cc848f0c62191c20e89c2850b18b44624109810203cc0b68109111e0a1c0b987ad02c6065c11d86d30d220a2434281f7115608e44608299050a18cc2d182c1117904260b1808101e6065c11d86d30d220a1c04d810901d10b0604e802101d10a1604080f302da05bc14c82a3118a097e292819d020908e626182a309ee15ca0fbc0250732072607481bb824602220cbc16d0cba196c460844311850426040816d01e60a1c0b980210f590206143829f02e605b40b1816f05320a8c0b8880b0f4e097c04088710c6604242cd85991062031c43282370406027c2128a350352205c221886d037e1b4c34880e9004a065c42a41a9804606f419280e882130a640b7808110e218c4319857702da202c12f8791050e130c151886f041610ac084857310da06ec30581a9046e20c42d084d0835305bc0b987a7037e10ac105865b0b0605b440584b902c60a4436d86cf0ec61aec2f382f909ba137c2d98855102e194c0e481a900ce01a441481c710c506a6299816d02de202c0b18423035220ec0bf8828839305bc0b6880b097e130c248848d10c621a41728310837705bc15184c3010221c4143886f041610ac084857310da0a6431886330aee187428981ab966a1584598410982de21bc32d82990c6218cc2c1816d1016097c0b987a70f22058c26182a309b633b42f3856f0ec621b40df86db0472067440e40db89720a4430581e307d502060b6816f1016097c0b987a7050e130c30f823d010221bc105842b01b6185c08484db035606ec0dc81bf103a20a4436854b039106ae30f86170856082c32c816f02e61e9c0b6880b0972058c14886db0d9e1d8c3a486bb0bca16cc3298533087e3ad443685490a96218c41480690355042630f820b0856036c30b865902de05cc3d384b902c6130c15182910ae621b40df839b0db60a243b186851e9604242f28eb50b6614cc32941098c3e185c0b782a3098615cc43684dd10aa1df43b181730f4e0e6c215820b0cb205b4405807102c6148c28d810903ee18b425885850b0e051c0a186eb0d52039434580a283ef10ac25f84b902de130c148862908f60be443285b30582194c1a98359061a00bc1bb838a81b719640b781730f4e05b440580710972058c26182a30522036c32780b9092607dc26d857310da06fc2b08ed483ef05b40b7880b092619640b987a702c607dc43681bf07361b6c36c87630c52179a0fbc16d02de202c249865902e61e9c0b184c3054615bc29986470f0a1e243c58edb0db6179c0dc862910521c842a6839310c5036e32c816f02e61e9c038816d02c6130c2d980db09b617943ab87630efe1b6c0dd81b9037e2074414886d0392152c29986430171036e2d980710cb205bc0b987a702c6130c1518573171a21b40df84df0a4a1b6c40b881d0ec6178c0808583049e20c2040c23d0cb2187c0b6816f1016097c0b987a7050e01c425f829f02c6) (q (ReplayFast.packedGroup 6 0x227c44d809d114601ec04d80db01a218c412f808a81a3192c06840db82da0b941bb889709ba2dc2068c4bf0972106204dc42b02da05bc3ff879309720a6414886530ca216cc2e480ab0a2e186c26886330b42160c2cf888d05f2227404d8f20815712e42618387081a2db203dc04502da00e4242889b013a107c241889f0442019c22a842b041605cc3d5816f0ffe1e4c25c829909860a4426d807b0ca619442d985c90bca1d84079889705ca3cbc28b81e30c66186a03dc4db008a05b445180390442019c22a842b041605bc3ff847902e61eac3c980710a6602fc18f808b0e8e091c33380e30b06161c292888d00f6041204ec4c3054615242b74067819e05b40228793007205bc04e80ab00ce120c243889f024602e2067c16d008a1e4c038816f0532130c151865d0cae196452088a30172229c2b980db0c6502ae0b6804502de1ffc3c98039044212fc14f8425084210a444e889f112e048c05c8069083e00ec05585f50bee0efc2e38599111a224404582410136080c1328166815701a420f816d013a05cc3d584db09f221ec011820701121a0435c818c807705b40b987ab02de1ffc261803700760ae444c406989860a8c034409d82da05cc3d584c305460e6c1cc88a3112e01a6279857280cf00e40b6816f008a1ffc23c81730f5608840b184c305461c8438c84b10ef63adc33c869700ce228c2b9844309e621ec44b81bd040e07da033c03902da05bc02287ff08f205cc3d5822100e20a6426181bf00ce160c319808b0a46149444c810500d2227403d888d04061b240fb80370572225a03dc16d02de1ffc123829f053201ec01b80ab010702640f8407b85320a8c0d2406982da05bc3ff82990546027411d871680cf05b40b987ab02de1ffc14c8215114e18cc2cc859b113a223410182c0808b00e4110817302da058c0b7829902e203d424487a500ce02e432b806910960e6c02286310c6609542c1851700f611542cc859b108a20ac0638473084a027c38c8ab91dae11341ef407b82de00e407a8069109612240b680670172195c14c80450c66160c31882550a2e0884105842b0992020c03d81aa810717640b9816f0f4a212c1cd81630986136c27d85e70ec21c8423a8473108238d4422404580f605cc0b7803901ea1e94034884b073606fc0b680670172195c0228489044201c40b1808b0c2e11dc5ca8561171a020c22a820b08561b64390862b0ec2179a041c17302de1e9452f8025004620fc27c881480f705cc0b7803901ea1e94034884b073606fc0b680670172195c0228489044201c425f829f02c60a6429986470f0e1e243db812909b60204318808b08ee1c84215845500f617da040c2990a26095203dc5830f063c943c4816302de11dc316872104821094415859d108901a60b6816f00ce02e432b804502e600e407a87a50f1e1224110807109860a8c2b785730a66136c05f86470116185c3c287890f1611dc76d806908aa110c041881480d305cc0b787a502c6082c21585e70e4218ac1c986db108606e42a6882680cf01140b9816f007203d43d2878f091201c425f829f02da058c26182a300d2212c2b78573021215242a280bf104e210c03d80e5011606e40338393154219643258ced153e17cc54d84550bba177c208406982de00e407a878f044201c425f84b9053e0a440348081019e1154186883701a22bb4325811a819f05cc0b780f50f4a209c1cd865d091208840b1842b01de1b5c79680cf05f503be0b7829908ee213c0858630810300e407a816f008a12e4148808080d3011401c80f5097205bc14880690103194c32885b3010211540778477109e042e30580e481df00e4110842b041605cc0b780f50f4a0e6c0df865d008a12240b1829905461b6439087610bc6160c319819d1031020625c82910ca605cc0b780f50f4a0e6c0df865d0f1e1224110829f02c60a64151830d024620dc42380d103fe1084571856115be17a43198ae71dfe022a034c17302de03d43d2839b0cba1e3c244822102c614cc2a78553108601a4072808108aa0c340918837108e034421080ee810310ac04040e582de1e3c14c847708e6213c42280b786c218ca040c17302de1e941cd81bf0cba12fc0b184c30e421b5c3a386fd02520da426d84dd05ba0c4441f404582e605bc01c80f50f4a1e3c110816d050609ac0a2814104ce098c05c8827106e0424186884b08aa0e6c010831a807305b40b78039114202044db804504d6099c05c810912a901160b78039109205b4450879b09860a8c04089b70ade15cc05f82cb048e120429981710fc601144dc842b041602dc0b987b900e2058c07280b90926191c3c4878b0e421b6c1c981b9135a15344aa40e589860a8c2b781730f7205b44508163021215244aa89ad037212441c986d881c71d642f340bf853202fa040c17100721f8c02289b90856082c05b816f109205cc3dc816d1142058c14c82a3037e0e6c07180810486067448c40e382e21f8c0b987b902da22840a2814104ce098c18d8955130e008c0bf88d8810302041cd81bf0db20a2409281270d0a3d2c354813f01c902060df8149028e050c14486851e96088a022c0b700721e6c0b887e302de21240b987b902da228403884bf053e058c14c81a90102081c0ff820311b2261c4b78443061a26dc05c839b0926038c31985f30216) (ReplayFast.packedGroup 6 0x5f2093ce670dd620f4399866f0b2214a40be41258a4214740be8f0f0e661aca091c44b0a2239fa08dc17102de031c540410f83ba319a085c6c5087a3c6c74d833482130754304810583e618d42eb4101844a113c73a40f583ba03ce112844f1d0903be1bb80eb85d23bf41998177066d039e26480d281cb030c21b80ca81c70ccc19b8339087a3a4a06dc3d707b2310a069ce7f107a034621e83390669033e28382cc817f062477e40b98a1a16f205bc26d03f902d6283812e80c7142c552402f805e018a059c30102d502ae2898ec2814b142c0a6409f89ae38fa04ec4d700260fc4775409b8a260d52045c033065102260178390810f15ec0a8408584ea0f02041c0330675020610e80b480f715fc268407183ba3ab41d9406b805e0cd2034c61b0c2e15ec0e340678a1a150a022c57d081a0f3a01ec37d071500ee31b85c0804305b40b7811900422bca01cc4d30bd213ea012c7090a7d008e4a9831c804312fc14f817302da058c0b7829902e201c401c803b01f203dc3e487a30046203432e81bf0736009401e8533004202e404082610c62191c40887830f0e1dfc23b823d1e4a1edc36b862d025210ac2c184db0bee203a010c03d0a6600940b78039007603e40b9816d01ee1e8c011880d073619743c6816305320114010831f0e8e1c8423b84731022201c31886330c160d82010c039007603e407b8045007a00940b7817302da1e8c011880d0736197403884bf053e058c14c84db004216cc3258631102211dc11e85250e321c6c0828f251db618b42c185f7101e137c08087f5049e1fea010c4db008a05bc0b9816d0f460e6c0df865d0f1a05c43e484bf09720a7c14c82910c9e17d4289880f04161374400802100ce01a423b8473102202dc4034069808a05bc0b9816d0f460e6c0df865d02c61c7433a801b010d00860b7817302da1e8c0b880210f91019e0b7817302da1e8c0b887c902c6130c07386930d2219d438d808908ea11cc01b88030572201a01ec03d02de00e401d80f902da03dc14c86331022008c40682a304bd01160b7816d0f1a05c43e4842108562024091880e807b00940b78039007603e40b9816d01ee1e8c011880d073606fc32e878d02e21f2403881630b0600f44088477047a18b43bd8721084a108421588071012203c2ce81230ff602e4101810e807b160c012816f007200ec07c817302da03dc3d18023101a0e6c32e81710f92058c01e859b0b46203c403820b085611cc38d8edb0bce136c0d5403d853218c4012816f007200ec07c817302da03dc3d18023101a06fc32e81710f9201c40b184c305460a443fd82370406011405c825504c2145c14486db0d0a1e2c32385370ff206dc03286a9006e0d5c0d08803007a0412022c16f02da1fec14c86310aee05cc3d1839b0f1a05c43e484b902c60a44329860b0b6613441b08597100e031c4078473013e02942b08ac2804b00e401d80f902de05b407b878d02e21f2425c82990522120c2438447088a121440480b9100a009432986510b9a172405587fd0a2e134430d86330b3e168440387fb018e027c0e78ab0804b05bc01c803b01ee03e40b6878d0532009411e823710221fec31985a10165009601d803901f203dc0b6816f090e02e424288050aa61fe412e853302e21f243c684831012048c407820b02e61e8c011880d073606fc0b18eb509ba200417280d101d60612011c039007603dc07c816d02de130c151856f0046121c24280b90a922012011c039007603e407b8067008a05b40b7878d09860a8c2b78573017e204411e84770cb2136c0b987a302e21f2403884bf053e058c39084b10e361dec34b86e90c5a160c0118801004a0bfc1598069101e17cc52f864b0c2d01a62c1816d02e205bc3e484bf04161614074867f100d008e2c1806702da05bc3c684c3054615bc2b980bf102205cc3d181710f920a7c14c80690472203c3fa820b0b0e008c3fd808301d1019e0b6817102de1f24214842b100201a44074045807605b401c80f901ee05bc3c684c3054615bc2b980bf102208f432c853302e61e8c0b887c900e2058c254839307322014400809d0a9a01a405c87f9101e09840dc820b1da900ee01c807102e605b40b1816f0532130c1518221008a1e4c3ff87ab019e019c22a820b007612a41cd83931146226c2b7809d0a9a034c29980b9110e022c13481b9048e3b5201dc0390442019c22a842b0416033c0b6816f008a1ffc23c81730f5601c40b184c3054600ec05c84870e4212c43c486790d2e01ac2b785330c8e0a0c0fb809b112e008c11c887a80d700e4110806708aa10ac0b1816d02de01143ff8479019e00ec05c848701c900ee01c822100ce1154215820b019e05b40b780450ffe11e40b987ab02c6130c151807b096200ec2b780da8077033c01c822100ce1154215816d02de01143ff847902c601ec25886970cf21c843b0820b02e61eac3c984c30546038c44d80ef0ae6042426d80bf110e179c04581b900d616140fb8085113a00ec44b40ef82da011406780390442019c22a842b02de1ffc23c816300f60396258820b02e6036c3d540e3819e00e4110806708aa10ac0b6816f008a1ffc23c816300f612c410581730f56027406dc41f0042026e34b8679039101ee01c806708aa05b40b780450ffe11e411082990546120c2238445090a))) (q (ReplayFast.packedGroup 6 0x132c2648db30036317c1a38dc50a0e15841c68e2f0e7221441fc81870302060c0d381f30a7e23ec7278e5b0c6a372c10f817515fe18521fcc507016a0a7c0a8c2ef02a10d1e00382ed036a08041c1808500f9039e02d80e7068e06f2190c4c9000e0c821a3c4c9000e006c190cb0d02ce314a0dec2691af5039e159825109b6136426481bd0532039a18dc4c9000e0c6a073c4c9000e006c18d850701cd0c6e59a816718c906f626d80f104d21324003801b18ba06f46dc824501cf039c14f81870302060c0d381f3019e396c1ad817506660ce41a3429f87a20e3439c871f1cbe158405a84e502f60ad42ec81d7053e14aa0dec4c9000e06d41be814f037a01f4252815c855308946df429f8c3e16aa14ec5070696066479d425186760944264800700360a742698b3902ce319a14ecb3102ce318a14cc003000e0ddc077833309860fe41ac425184d2036e6dd84d31b6d016e06d805b0731079e69c80911941016e02d811b9a6a024464e405b80b602fc08d8e771cfa079c21e83b707f60bac77e82ef06b602d43a880ce83cf141c7178851071a1ce42b084c9000e0cdc19a835b0672033c29e852b034e18d40c2825103e635342fe8e4e82370eb426d8d470992001c1bb80ef02363bf425c84bf1c85046e264800706ee03bc77e84c3160e026c0f440bf84d234fa02dc2b309b613641d6809106360aa4212846708be016c14c829f0106079c00d811a80b710f426584c9017e141c2b0838d1cee38bc71c8e7d10a20edc1fd840105d63bf41dd82ef06b60de41908051057602d429e84390696062c31a805b0b9e2e8a05fc4c9000e03bc21e8cd30a12131c74183b70802132c264800701de334405f836b00a210242f5829d084f174c0f6c27703d9109618d80910992001c19b83f586f2006c61d431b84d2024465340db84d21324003831b07ea134c06d8b031ac6006c0b38c5081b7134c13484c9000e024465e8ac701de04b4073801b02ce036a211c3090843102417543f584d2132400383f515fa358400d816718990fd613484c9000e024465d8abf0036059c62042a985c60fd20b3c2a906f2059a20fc50b067a044a109c2130bed1076687809319050c9619280951aaa134c6a94411882237d220cce1d09a6386a208c0951aa1101628583698dd6396c3378368863f0c7c67e43eb9902024466b43df9c2e02546b643bf87fe1d2a1d4ccad012235121cdc5071b890e6665480911a810d561ec8f7e86370d54048831a86cf0d5404a8366872b0e5404980911ad10e56660809519290e4e644809119c10e4622684c71c963a0c170c2e10e950e2e643809119bd0e1e741818c850f0a1c6564113889a1dcc1eb811286d329fc15b43679c2a134c70c43559ade134c6b5433b9b86134c6e343299a06134c67f431b998a134c66143118636024418843259bfa134c6fd431f8126320218dcd7109a635ca188ccc909a6331a186c09305ff02446a142fb8c96187216ec3d905b90be60ee81db19610b761eb8cb0859b03f434e86c4859707cc10042c1803e344a15cc467066d0ade0ed817a853b132c2f585ce8523342400b8bf6851700645f14289803e341a143c0931b990a160ed818c8507141c6d542818122320a13cc185041e0602118c1cb011904de1128396825b141c667412583f20612083c5071b39038e1eb81dd024902c61eb80e2811b06040c2820f032501c61eb807080d7131c71787271e361cbc72f82310575017600b8baa80b7000c003806b0666016c1d1808d01620a5c083813680af089402b405b8006001c13c805d025a016a13dc2250a1216ea13cc003000e01ac083805a84df08942848e5c84db1b1c3b74269803e09a2135c50b0dd509a600c8bbe84cb007c00c8bc284c7347c130c017180d097e00c801f1789097600b8c0c84b7005c6074255889e143473f42458a0e36e2118c2310a5d026e264864b048a026a128c4cb09920cd430983391511093e68c80171801091e1eb83d91979090e00f80191765090600f8019178d08fe00c801f178108f613c815c84770f64071c0070992038a11cc42d07e908de24b846e846b2784052422b9e363a0c114cecb057907a619b849508d906760f48251018904862198ebc81f7048407d4145889a0512094c17d0a621cbc358412789960672092c127024a04a2113ce730765088e36380dd03a90886147829d031e3e6210ac4cb030606140c784ef1d821742105c50b18bd081e1ba82b68407061452b8180837f09b40df41ff85160a5c14a81fd0326060a0f8c4cb03e107de2ed83b083e3101c17183ca83c707d472d41cf802e2e9a0e4c507067a30620afc337072a057a0e3cebf045606fe137818481ab074406a80a0837b13240d9818504ee15720ddc64b0c2506e6203830905d506ae0bd81a990d61aca0d2c27b0ca1068631a85d0831319bc363818882e7244c19e86e513261b1c0b9419d8c9617420cbc44d0639063635a86c5031305cc0bd407183ba0ecc038817f8dfe397c71c817d0a520afa0b9c1871e3a07420b8c3b51db21bfa0b7c50b1e2628b20b6c40705d505460a882ea82d7142c61e4147898e3c6c0a8814682cf08d419b41638dca051a0a8c3fb11bd053672f86bf1cb105262858228828f2b8415e414596a20c720a1c1dd02f50506285812f867a20f2094c2bf0dca1b8433787330752) (q (ReplayFast.packedGroup 6 0x24425644f38aea12fa151c50706360a8c6be44ef87b20fca274cf95066112fe2f485ac89730ddc28a80ef1dfa13440f484b9097e3eaa273cbb301222eea272cc8b0122338a271c32919f5137e0f48efc869333bc285834886d317a42e74349867a0d242268368897b0d5418d43c588a20c7218dc31b078a33c218dc3c50635128e00b8bb4878b128c28285090a0e142c02d800b09a215fc1e28efd09be12ac25e44df80b6002c268857f1b2112ae00583770a2a12ac77e44dd86f212ce00d8c64895b005c5e644ab878a1342058c01b0161128e25184ad19d5128e005805b094601ec25984aa83db174c2e781ed1df9128e3938e39094513665e98091177109c61388652899b142c6e042a5870606d41528200898b0b2c0ea44c181e2026404b40ef8a2a03ba25ec3791a6612de00d8c788967002c02d857d081a13441758efd05de0cb47c083c6896314242858dca895f0cf44e544a98c3e12a2256c01717b112ae37586c7012a360c69a84ab0cfa33a2255c2251b0901ee28b807a8953075c2d744a7844a1fca251ce2b1af90bfe17f8caa8927005c5f941b783be362a02dc1b700b609a467c41b7836e016c67a428185023362244c37706aa340205fc50b067a02fa224cce5012232321b4cc7f0122335216cc50b05b10ca628582a3867a1122139c40d05d506de20284930912128c071805b09920acc14c8d0109460ca428384c905660a6423b800709b60da426c829f030e06040c181a704e6033c0db835b054603aa244c48900b60c7a244c49300b6132415982990946122468044a380b633a2249c05b19f501ae1a5819900d512461db8e8f0575122e10f81d486d3141c223405b86d2101402d4321802e302a02dc36900b6006c1908d7c88f309a46dc436980b606f218dc01717bd0c3623f8dce84c3001c00d830c846b005c5f5418d93c2139a02dc05b08e502fe719847e814b3b7405240a18a1e1baa02dc0bf00b6024c05081dd046a0cf42858e33031908d6050801b046a0774654818d07ba1a2423c423588ee038600b8ba880b702fc0ee818d0142038411a805b1b81038605f801b06d202860ee805b04d236d4049818d194e1a241ee80a101c22f9a05fc473017e0984245801b01e2124418d8493068e0d9c1cdc50b0735124e248831b0622317a18dc2b309920a64244831a8923024c22d448f83160ada1a2c33d1c650bde17b83450575122e1348395802e2f9a130c261080a0e5220bc38106e20142208c40f07023bf2202c50b1c6d0e56130805b00360da400b8c1086d3016c23b8c6084c3016c1348260864b3bf41dd84cb06ea105a186cc61084a370205fc0bf064a0c340498c91062234ea186c05b061a025a1b3c1db06d10c9605f80950122016c6558d990623076c2024235867a3c6c37c8235057502fe05f805b04d2132400384db09a60d9c19283111606358c0b38c51002a2f52188c05b09b6134c13484c9000e02541888e0d1702076c077848b1c4502fe20880bf00360e52244c1db09150e561ca8d5108ee31221cac05b072a35040ed84c9000e11dc54380ef0916313a1cac39508ee312c0498c38890f0ce423e4411812a016c264801b090e12242478007168a10440b38c6e891f132400381db091e109407f839b06d1123e0ed84c9000e31d454a80ef18ee122e28383688913024404a8cc108ee30fa243c095090b09a46da44839a76024465142dd9a92024416e4481889a120206ec0dd03a112062878480859b0b340ea448188fe3a0c7738e4a86ff103c1bf8efc88ff143c263447d88ce0cd223dc44f1cfd11e60f080a101c22fa223bc4c9000e109223acaa7000e142c2838c9501de325a16cc33d05b1016e02d8473802e2f8a031c0631a9d11be003842508ad11662838cae88af006c62d43f587ea32a2118c2691b29018e0488cb880b7016c0b780628227005c5ea406380b60cf4285845708b2115c089805b08b6024419e801b188e136c07f80631a8d03fe1768383036a0804506823101fd116e00b8bb680c70e340318e391411115e02d814904d2115665380911a7d044e02d833d0a16044c224811300b60cf4285845508ae0ea42698d4888af044c02d833d0a16115407880910752134c658411380b60cf4285826908ae044c06d445788ae016c13482bf1ac2134c6b183d703ba05ca22bc05b04d203c404882bf08ae0f5c076817288b311341a44457997a134c65d445587ae0b6648982d907e511260cb8a1d0de20bbc69542bf993e024469b40d593b60afc372868b0d8e0352223c38d11be38e47c5444384d236ca220c01b18bd10fe00b8c04885704fc21544378bb610041d8442b9da20ed2128c0171811017600d805c8163005c5d6405b80b60944058801717b910a61fc84258106059a1fcc01b18cd08ee65880911a91073e1348dba80b709a402d83d9039e08ec6c4835507e6363c142c383084908a638386e5045108ee02d81cf04d236cc115c28507b208aa0e7c23b039e0fe41bb837906aa006c62c43f9839e06f21aac50702a30f640a88354839f0f6426480e781ce0a12058c3f90162006c1bc81ce87f309a45de42bd8036073a128c3d704d2132403883fb04a23c6c07382bd05de0bac6d9425183ba0632073c0071e363a0c068c2bf01a20ed202dc05b04a2039c1fc8d7c884b006c62b43f98566136c26c80f104d2) (ReplayFast.packedGroup 6 0xd6c01c8167070605a40b7802082d30d546fb416787b2029400d8c6c81d703ac67e411b83121baa075c02102de33ea01cc0bf0456008601080390126328a042c2ef078613a201cc03900420214075802119ea05242378d96810b008404280eb883a005c5fd40858a0a00e401081491b2e145c6d1844f19ea01546d085170a2a133c078845700b60acc1bc808501d503a606c80fc8073120c010c0bf00b6002c08d84d101d20084049857f0af232d417c80568043046c01c802102ce0c541304167804213340b38dc081d3016c005811b09a200e401080bf02d2024c04a857d0af211d40748c9903ea23320b4c0210072005c26c411b8a0a00e4010811b03ea051c0b480931c6e32a428b88fb196905a601c811b03ea00840a3850502ce370428b88fb1ba9046e28280390236024c659840d1dfa12bc1fa411b8042051c07884cf0a0a00e41598dd302ce370428a85171baa23ec00d81f302363182042c00706f2046c1748efd0b8e021425e807d1e8224020b3c021028e03c401c8345003631841a3830c828f0bfc0498095192103a60748093012a326a074cd750122332a029c3791df900e618f8021828e02fc01c8053004207d4200806f0292040403883ad00b6059c078800b000e134425c80df9bc615dc6ef406f880201c40fa850700de39dc1d884c71cb6393c1ea83d30d1a39f432d8f1b03b20edc22280f9002e037c0b480e91e961a443b0871b05ee179a0b3c00b09a2372c2bb8dc6828f00e4010805303ea100408080bf00e2059c28b81471bcd059e05f80390042014c0fa82dd080201c40a38dc680a700e4010805b0016014c18d816709a205d42bb8d0682eb02fc0718d0282cf008401c80530636059c28b8d0682cf138c01c405380720ca4078802100b6002c0b384d119f605d42bb823b00a634c211dc3ad00b611020bac0f1075a05d41bb8d33089e09ea0bac00709bd059e680851519f5051e200805b0a0a133c0a38e5b07620f442534039804202fc01c83eb080201c411d403980b6002c01c84d1004215dc1f581f50802059c2838e670eaa00ec28e416780b6002c01c84d10aee101401083eb080207d415981670a3e142474584c71cce3a0c3aa83b70c0217020b3c299073100e601085050072145428b83eb0a3a059c27e403980720e62010c3f3065200840ba84291b9111060058007097110a6003842518d2006c68243f3804207940bac05302ea0ca402d800b09a215d46e380070852340a0bac05b001613442ba80bf01c608ea029c3d70881008601080bf03ca124428a8517196637a40298d0503ae07746f2817507e60de400d8c6882eb378426780bf00b60f440ba85af0b5a111c6ed44918042079416e8dc8888f08bc2f785ed1d7a031a0f2cd4b012232ca0a3c505028d00e62828e368043008401c82dd07e6111c0f24441817e058e0ee807103120fec0b141e58882371426e8d0080a708942278505017e06240e987070dca1dbc35f81a30c0e397c1fd817d05d614a44fe4039892214cc1eb83d105ba03c428283ad00b600e428c809700a6079468186eb1bce089407884cf05661b1c00d852103a9079626784bf0bd2079431885a680a7124429982dd07ae00e428c80f1099e0eb415980531a06379c47d801b0a4307cc08d8c6680a70b741eb803907a2133c28280bf00b605d40298ddc807314cc1e884cf017e016c28b8b2b1b8e05d46e184230bd2169c3058edf081e0144183803905d1014e227822500ae075c2d7861f00a512461eb83d105ba133c282805b0882371428b8de3089e08942488ddf0c0e187c2d781d700ad12462828668888303c428a8319868e110467d42dd889a0c62010c0210732145427e82dd088f141422342dd8a2a13f428b84cf017e016c1e883d705ba05d41d4829f897e17a42d382530c6105d61e884cf0a0a016c2b0838d053e1bac39c818903ae05d457f85ae8043050429183d700b60c642258521092210f405f82dd0a3a14941d48423007217a401082e509423b7a292c33d0a0a3cec050829f02ea0622291c3190896148419e82e905de0aec78d847e80430f5c1e884cf00b60b7428e83a90bd20c1c2d3860d00420142290c49109f9147e6bb809119a513f627e8cae8923144c28e4319867a1414248835b06321bc437b8e391cfa0aec76483b689230ba477e82ef07f6124228eccb501223532213c4270b9d00e62f480390a0207345b142a58706283407f82a509ee0ba2069c00701a5146e2338401066a0ce44ed44f999ce024464744a78bb228c218dc44f094d059e20081f502a3399c3aa803a823706140c18379082206c417486510ba213e407540bf817e141c18d8151023502fe05f82b3098635fa08dc11b18a6006c674411b863602fc08d8379000e020c0b385050a2e3bf41fd879f1b09130e28a82988967145c19b44ad802e2fba075c00705d2071425a84c3074a03ac198851708d9122625684ef06ee0de424483550965122624484ee8a07005c00d8ba489fb02446a344bd896a0e9425e44ad895a0faa25ec46d066112b6251809108b5128e00b8bce891707cc2454349802e304a16cc01718290a8e00b8be883cf005c60b40bf863602fc0f38348850b144c77841e786360f6416c8cef017f02fc251831b065235f205fc0bf06360f6416c8d8f050a13ba05fc2a3097a02fc0f344a38946)))) (q (q (ReplayFast.packedGroup 6 0x7a40294123814a136c091814b083202146c7414b89a613246dc809702960f5c6ef414b82ce3192091c0a509b6052c09183d70675048e28681230f3d05be1eb83488297134c264816f012e052c12a416f82de0952052c0a5034a005c60f41a5814a113c11281a51c120ab411182f50e021c1c34c80f484470f441eb82231c390696112844f055e06941e883d71bbe088e2c08505044d0696157822505ea1c1c36381d503e635fc0d280851bbd06962f481a50b01059e112844f0855029605283d107ae059c1118de681070de4041841105d2108c183805082cf02941eb83d1089e089428681670692089e2ba84bf06c6075c30f81d304da181a0b3c3d702ce0fec113805305ba0fe2140c2af1e8d089e1e8816f044715d414f416f87ae0c820a5c01b07ae052a0b3c50d0f3d029605281670246079a0b3c123028b0fec6df8efd06f2039a091c22505ea088c38340e7803631aa052c66b076501c60388e12812f00cc21240398aea0c9a00cc1230072025c14083d90042342c0738d0d0032029468a83fd1e2d029602d800b015634441af80a4812f059c01c8123012e05140b780e70032016c1c5839309f20ff411381c907ae139409b844882df0ad40b3c03901ce025c0a283d902de34a41fe83b30e0e059c67742b5828a025c073812300720064005838b09f20ff40e484e519da11242858f908393143c1af84c711be1b9c56582b50fc1051602d800b003202ac76180390246039c04b814507b2141416f41458716072427240e7804200e409180e71a160a041ec80190a2e001c0a28d1507fa1d9c19c806f19b1039e01c8ce90032145c15f83d901cd0afe091803900420f7c1aa4123807233d401c80970032048c28b8cfb0a0a0e4215cc50f0721089e17883fd0561048e091803919d1048e01c801900b6002c0918ef11a05048e04b812307fa01c2091c0390032016c0058ec31a09035638386e507ae034204bc02119f200e600f803880df145c23e40638a2e0ae201cc063007200840b7843e80c7008403784548073006401080970072035402d800b0156141c6f64039812e01bc01080630032145c01c40d5804201bc03180190a2e001c6a7851b1be1025e00c85170042001c1d680d50246026404b8467066a0ce44ed84011b7a145c0a2412380de008415f40d58032145c02d800b1de2035400c851700b6048c11340d58032145c00383ad01320f640ed8097090e0352113c06f00420d14113834080df007c00c806f0a2e008400b8149180901be00f806f00423652037c06f068d0f4e1eb8dba80df016c037801900420f4c09b83f5044e36ea1fac0211b7901be1e980211b7a0eb407880970132008403743f38d8216fa037c06f1b710f4e00c814580b6048e0058ec28033048c0a280211a4a00645e54145803e048c010825a82470f4c0918505028a0f6416f43d387a6008467c412387e60f4c0a283d9024633ea1f9c1450a1200e21eac1fb036206121e9c01f00420e520d2c4cf030a17442e9849d034905161e9814507aa0f7e00c84e687ab007c1e9c021028a11521e1c501039a15ba1aaccdd012232121a2cd65012232fa1a0cd63012232f218cc3fd076505160a28d07003e05140108dbe828b05141a08cf4828b14240a2834100b60c6209dc3fd02750c66112844f0b760d546824145889e1adc18c81448683007c0a243199a06113c1ff8742828b00841a0834500420c640a24383872a33e20a2c383089e008402d800b19f20c6c6de85810aea142428a81451b650e0e1c183468733302c00b8d22868f00846bd41459c8a0cf437b834702890d160108d9500420c3401083190732113c010805b068a36ec6de83558aea0d5473f434787a20d1a1ccc44f0d6d0e0e04280211b750d8e2ba85e90b4d0d561e88e67068f1b0c3b581d30952181a1a2c7f3063634821a0cbf9002e342a18dc1f506810c661128d9485bf1c9c46f8e3905bd0c5e6df85111b650c366df850d1b710bfe2278e0a83b3143c0ec42f7893a193216ec5750bd207b215bc44d0e0e1bec51442998a1e3672142c26d0c1109f613e865280f7144403d422788020f5c1138ada84f7005c5d8413780160a1206bc0d7026d0546286815082c70f5c0b14261977e0054622423b803603820ecc44d00a905a674181688353005c60d41698e96113418b416783b6062207ac6c701e903f66e5850d1b8903a634e80e881eb075406b80fc81d711fc069c6f906c502fe0ee811a810b0f5c07a407b88960c5c7bb40579a02143c67d403987b2034a010c05b007203ac2558021000e041c2638f1b19ea006c62d837905d2021477e4039804210146cb40218016016c075816700f60acc05f84c3007200840ed818900ae1bac2838de282cf02fc01081db031206a405f80390042076c0c4816701e20c620b3c50b0dca1bec54140eb80721304010403981d6025469d80bf0042076c01c805b0016059c0c4809500f612ac6a68f891a8d00e601c80951a76008405f81db031205a40d4c39b0dd505a60b48039012a0d1c28141698072025466b40eb81d636640b3c0bf0042076c0c482b30072130c075879d1b9d03ae24480398072366401c80eb02d20f7c283816682eb06a415b41698a16059e05f8367004103ae01c8dc1007203ac00d833d017e00840ed81890dca318415d8383135500e6075802109de) (q (ReplayFast.packedGroup 6 0x32321e9c1dd07a6142c08d43d3800e03bc65443cf84d236921e1c1890f39016e1e1805b19ed0f0e02d83bd802e2f92199c37f08d60a820bbc2e90992001c77e833702ee0cca1d9c3c309f50e8e0ee83a282bb09d40ae4329835e07ec19443a3831605ea11ec09504790c3e285830e842b12d410a42338a2208ca1cac51112d50da62ba836885ff15fc17f415389aa054a079c01101e504d604a8134814f10d4053427d894a09f21a6c5e90aea134c2d3825309e505860b0818085570aac74642d78006042a0e1c003000e01f403b839505ae070a087c34d021d0e862eb85d1069a127c2188050811304440444395800e0cbc7994393800e06d403e40f980a203e421980c8872310bc1d58050836f102402840ed836e37bc0768d8685af0e9c16b41b7836e076c0ee8cbc836f06dc64f40ad815a38ea138c49d04e10e2e24b8ed286ef125c1b5805086c707740cc8e62868f0d1c22e805083f707ec0fc8042850b0a1433e4359806603ba1aac2ef01690a9e22f8088847b118c01a82a70662133c1ba836b079a03e41e7410b860a042a07ac077047a01e2004c00b001203d21a6c4b50976104a1a4c36b159d0d1e1e78345881601421a0c34d06ea0cee059842100a10cbe1cf83ab00ed0a7e1b683328217135417582e9053e1354085427b8a2209ea194c3d5034a010a13bc451129906ce0d9814f04ee061215ac3fd05690afe77e8acf057d02061088a9101010c9e1e783cb1dfa0eec24b8254864b125c1ce80508217126c0854273860a09ca190c51707c10c2e38086f51d75054e55b8619060a126c0a940cd823e045c12580cc833b0d2c0f5415380260b5c775839d037503260ce80c882530d2c0cc8128826b132c2318153079d031609a80c482a7132c2648463006a054c1e642178996085c1e742ff88c20f3217ec49708d1083e0e6820f00850bee32585130aad0bd619783310992000416d42f189aa39ec1c4821b15262ada10ec21d08763af216ecd7b033230b215fce99021e02220bfc3a302fd0af62078efc856b0ffc68242b1822e092c11640258ac2009439442a18af6144c17d429f873a0c2c16b4237846e0f3a13dc44b1c95070628b80968217070408541bb838206ea07cc1c101f1054e0e08152821f0704087426d8382105a12ac1c1080508a60e0832481df0704077422783820ef2017c1c1005d05de0e0817681670704059401d83820072056c1c1015902a60e080a8814f0704053422383823c02028c1c100a1010e0e08042842f070477e8497077607c402840238a22112c011403d806600f210ac03102b23cca108c2ab09ae16020f6c35f0f8507a601982a083cf14444b341d987b20ac20bac1db02e9070656880171495052e2bd814a83770fb402841a5830607040c2417f8396023a09cc1391aba0bfc70341398272383c2288d5e827311342258d66809b01341ac412184220482061c139018505c60b8817f089a113c701417f9c0a114470041719ab635642258d5682df0e842a68f4082cf29dc17e415f8aee16bc2d38439042e17d20a9c42d02bd052e28981ba821f10b40874145867e0c72091c44b0a22180a087c49500a1042e77580f9885a014207bc3071df613ea07ac11509320472079c34f05ad039e1cf84bc8073134c01c409f8af2027a037c03500dd018e01a806281c318c42d540dd8262045206bc1eb17d9011e00f804680970ab47184047808e012c19482a28097052421f8047872a006c02382b3075a03c4070809700660de4029851705d210bc025408581ae0402025c4bd0625011e00f8047072a021406e804b002e0ab420081f502022fa45fa81d919da2fba025c3ad080207d4080801b00320acc038804b04f503761ca801717e2058c5eb4085808e124a025c053050200cc1bc82e9060e0c2420a8495093e0cc4045804b06b101c6157851702a5011e04280710af6011c269844d0a1639140b886f707a21b0c73e84bf0e96075c06e4085808e0ca40238017083e302a038c04700e2021406dc01717e9021622682250a220adc34f80f480e3011c2268315083e0c8418b807107a2096c2698225044d01c626980f31b7d011e03882a30a2e011c04284d3012e08540f982bd0a2e025c06d822907ae145c04b80d081b71b1c00d810f03a10346633801517e1011e157851702a6136c042814501b62ef402e81dd0a2e15ec01983d501a2011c10f80330a2e03c421e80f901ee0cdc30d837b0c66057475582590ff5011e0ee83b502fe011a068c1dd1d0a042c72c40a58e0e1b9406840858a2e0abc7614071810a01c40f3825b075a03c428a814b01cd021603880a509a6048c269808506ee0ba477e84f107f6060c0f98100828b0f5c06d40a5844a113c03880a5024615d40a282ad01e60f44113850509a103ce2f48575044a113c17a80f30e021c1c0eb8eaf0d8e00e40ea861f03e606843024145844a113c0a283d1062e089a0a2c22505ea059c3838c710d8e1312091c16f044a0bd40b387070d8e07540f9820118bd029615785150b021454042837706560ba477e85cb0b92060c27b8554810b0f4c11282f502ce1c1c36381d503e6080462a808518e501c607883ad014a132409180711c3e38440a584b680e3048c05284d300e238840718d9080e3134c03885071bce3e4c26582eb09da07b2038cd8d028a01c20a5c03306f2) (ReplayFast.packedGroup 6 0x8a61128e8a808b118428b857f055a0cac09f801b04520bfc13883610089013e0278ebc803b03bc2bf809307ce0b1c00e41f79b5236b40fb8dae84171be41a241f183e20d4416180510816082a1acc22508a20b32192c50f0a22378a163c1f1058e0c94567434f880a33da084c4510f86089437b86c30ed604221a3c017188906862888da2808b068402241c38036070a196c32d0be102b616b80ac805b0244016410f8772043a1a2c51107890d0604a8346866b15e419382cb880e0b2a10dc51108a2086a199c3bd19ed06a653481a902a234bc00b8c1c835306a4696432d8be63a547a6431f86e22b3a15dc01b00060aec73f4137803604da184cee905c9071e17781c6860f00846d342cb88160b2a138c61304e2186a0a4c1491b490c0e1fe8780850f266461142738e463b343b241c787a2071a056c57f1522135413983050a260a1c1f283e305e202b42b68b630c310b9e19c8ad48377144c54841b7860a28720cac01f184d032e1e883af0195044e1a781bb022501160ca857f08c2145c022840b036d0aee1e882ba85cb128c66b42bf80560afa16fc1af15f107261af81c905be0ebc72542d589d60bea169c1a7010109862bc8260859701441838284857f003c006427b86be09ea050c66f0141088e04f840d0afa03bc1758efd0446084a15ecd55007e324a025c00f00950aee72682da856f0d7c1ca428783c6007204fc287013d0ac617583fb1ef10a7e6a7801f19b10a1614282ea82df18640c0816f07110a3e0c08183034e07cc0338a2302a107be14a80e4833b38e40ce409f83de027c07783251df90a1e205840709ae0f940f18050850b08ec17440f781ee0eca13fc60f0b9d0986269832a84ab337c00b8bd084970ac408f423b880e09b211bc4a10c99029e05382e883cf2adc30c83fb06b6079a109c5cf0426175a111c39f044503461b680d083e308dc00981f107ce102c16a830100a108de00983e701260b6c26583ca815b0d140568347046e0b9a0f8c3e30606071c0f882d2846b072c1d3899c843718dc14242199b2a0aa469f4217899e0cda105c3e701260f220f7c3e50af20f1a03fc07f080e0dac1a2407f959e101c1a2402f805e004403f41e5806603d41c882e883c70c04169839d159d06de75882711cdd03ee20781b6819703ec06541c78006006c77541bb80660a7a0b4c3bb02d20baa0d9c34b057506861ac818d847609820bbcdb11d9e34f20b6cc210332314a0b4c30900a103fe07f830513f1056e19e8530829b142c07e40258c6e00920a5c017184904fe00d813e828f0ff43cf413f881a085a093c4c907b20292091c2ad1de901f6018807c81bb05341d1402d805a037203fc2af1e5100be00d834f1d3203cc017807f05c60c041ba8050805f006c017832d057d044e00d8e9901e6271421a80d186f6014202dc05b057a014200dc0d1003633a2077c30302d9034600d801717ad02c611a8cfc8137116c640401b80362f8c00d8099802e33d202ecfa7142a2b7202dc3030841013e10c827e804b141c0124029805237fc2288df4805311342278df88037006c02e80990052016c26b84490122044a014c01b00b6135c134839900360174049805b09ae00a4027847701a102060c28279011a0a3c0fe404f9ba2371c2408dde8053016c26a80ff0036135c068401b80b61354134804f1b6e00a4058809b0102013c02d84d5000e03bc07f801b1bb62b6c3628e831b86034e200874a805302c4027805d0122016c26a826900523582058c04f00ba026402d84d507520204027805b09aa09a46db8dd70a0e02c423b8ee91b8502c6027805b09aa02c404dc04f00b6135467f4081809e017404c805b09aa0a1a027c04f00ba024c67e808103ba016c26a80070246373c07780ff003637046e9850b03c5013e069808100b61354003812701de03fc00d809b009e1ad41d1813e813733ec04d8dc8827f2efc04d8bf2824f077404081231a02026c6f0805b0992000c00380bf07360d240bb83750682095419a82d506060dda091c507019f0e3472d871f03e606140c181a7030e063406740d38102077402e809900520f0c27e409b8bb610040fa83f315b500a602d84d501fe006c014408184d2049c04083a317cd02063598e5f0d860e3454782cb1b71013e28581688053001c07780290122026402d84d519ae051c6a28d4103ca142c21b401b83ba001c077805d01220264265804f0962006c28e81471a82188422580d30d8a1d343b68a8f0b1a048c0f985d90341006e02e801b009f016c1b7837f0376001c07780930122135426584c900060ccc04d81c70492092c12680c7029602041c5808705ca0b5200dc05d0122016c26a84c90366056c00380ef01260264020847100360c7c6308dc11baa04fc22882251141006e25881dd009e07bc00d8cfa83df07740c482b6809f317c63582b7044a013a093c269024d017602d84d705f20f0c02e412798ba006c67c405d805212b46804029800e00a4077805b09aa03fc1e981db031201741358cfa80bb076c0c4801b04161baa014c05b09ae00a41e981db04d206243a783d709aa132c67c805d030e05d40f981f51b7a192c093821b03dd01761348cf9141a01721ebc26900b6135c6dd81db1b7e18842c883db1b6a025469f8041044a18bc4b843d384d2329c02d84d501fe135c1e98c430036))) (q (q (ReplayFast.packedGroup 6 0x14246f1412983b60f641b381890a0a029207bc03306fa06d407b81e8823f007c680410b86ce090a084c181011a072c03c40ff8a1a353207bc079046a060202fc11f00be045a077c34901f5037677e821502cd00be1bc802f0385033e0b081cd0409033617480e7038902061af80808173112c2b48aad1cfd018e2278225027500d60318073006a119c06640a197ba005c677403786f60a9a00ac07b006e028407f8014814302e401b8017190234040508cfe817301ec04ec013015a0ab404e8037002b00541a3407b9c6e02e2034c44b060a0c2c15840119d8e0c72000c50b018601ec03480ad0002079c6f44001815a030c034807b036e0b9406780150216004418282e906b62adc1fd815312be10f400082f118d203fc1108b6280f7142c18880dd00d2033c00a80c3015a3ba4172807b006202cc659407b80f631ea06ec367015a030c03480cf017e00546348ee905ca00c405980ef1999033e0348bf2813b3c141844069862202742858069019e030c0568ee905ca005c64082ad00263c1403d8c6a813b00540674069819e01a40ed80c3015a046c0c485050a1e1c1c3a783e1002a02741ed8add0b1e0fec55b80dc813b319c07f8dde80d3033c061831500d2054c04e8015017e05ac28780ff195d02760618153156e18641ad83fb060a02b40848a6680d3033c0618069013a02fc287801501bb318c07f8dd6813b01a465680691bb2030c056831509ae02741f883e103c6142c0af8991098e046c774860d06ae3a0c0eb827305c901a606780ad031603dc0ee80bf01ba06240d58505043e1c1c39b874f03e63c447868183030a0694177861f03260bac174828d07f621e403440f7819e030c077c0ef01ee042628283e1196103de077818b015a1c9c7748015002e397c0bc819918760fac14340ef8316004c28580ad055a1c9c77480151cbe0b940bc819b1e0a05b2000c00105ae0ab40b78ced0322063c054811d023e291c13e8616819f142c01bc3670186033c01b8315176e02fc5f884d7013a0fc418083571321033e05682ad1dd22e845db819b179d031630f815a817302e400b8cf68187101419940b9880a2f92000c001021502ce04882aa815b007405840a18142123a053c29d1b85008e225833f1e163b24011409f86ce329203bc031003a3bf403b815902cd025611287bc8127011c67d408182120fec50d401d831a00742068081082205a2040c18d003a103417582ed071e10442be8093084e10e4040809f0535024e2be82ad027e134420682eb04460a6c171843904fe0f1a040c213016617da03fcd1b002e300a033c0b919e5013e5eb801719d101160fa8e5b094e0ec2012c2f7046e3bf2010ccfb09c233da00ec01d054a063200ec01d1a0212b400ec5330042024c00e8cf508e6007600e80450102069c67f8d05004a341a022c01d0042027c03f80f5031a01140188095055608a2010c067015a013c0108cf4809f06e4027402180ce0074056802101ea335c0538d051a0e340c375828f0cde061c0a18ce8815b019c00e818d1a0a341c67f828f030e0d54142406780ce11ca053c095066a0632033c045014e0074299851900ce09840dc80ac8173005c5f040ad814e03d415680ad1bd236bc6c18dc91bca18840ee817302520f7461a819b196502b60c681f51cce1b0c056815107f609b477e40ad9bce2a3c6c240a7812a063404b84cf014d019e0338daf1b92376c23f833d17e63c6c1044067815a007428384c703ea14cc04081a7017206a46ee83fb1336019a05cc0b9004a372a05ccf1b0ea600945fa40ad803a36c46d482d30049013e09a820700a1011601082e4803b0084299818d0afe0114056804f017203bc00e831f013e0e6c1a08ce519b233840618c7c8173013c2998021017214cc022839b1e720f442638f1b19f6244c67b40b9808a09542028cda809f00842bf818d009e03bc18f834105c902b60c682e505963c62027c533008a00840278d971a76364c14c8f3907a204ba027c493009e14cc022839a809f07d40108e4f098e087c78d818d05ca00c404a84651e723c1c08e83d1017a08ec45482848043013c056802101ea33ec67a8d051a0e089431b84510f7902b602780210a6602e4056801d013e0e6c67a8cff1902340c061c1df019d02e60278021069e33ea027c0f1031a0de4029840b03c900860108277013e03d40278de91b4237941128e5d1b05013e299802104ee024c04f80f5009e365c6d18d9b1b3e11442ed8e4b144602e2027c5330042013c049c0ef013e0cb426a830501ed013e010827701ea03c404f818d010207fc0d781b10086083406280ef009e024c00981f1018509de0108473015a027c299839b003a08a60628d831bb60be406740c583ea1bac72d86c705f232745248d808043124c01080c50452365c13b8da2845303d411480da84370cfc2c940f58a66143c07e40c581e205dc6d88d930436369a010c0c501ea15fc00d832b0a0a008411dcd79194a07de1b38d9281eb063414282ef0a660e6c1de857f1efe0f441e6843d002e0c3c5f440c58afe03c4299818d0126012c193823b050a0fec203840b05960bbc1c880f50002013c06283d107d20e6c7bf81f71b2502ce146865080ff01fc1758efd06ea02ca138c367190d08f617c811a826b0dac74840a7826a08f4231832706560f342058323014d) (ReplayFast.packedGroup 6 0x19417282a50082053400b8ee91b2d005e172844f054a08940338da717ca005400b84db0131019e0a980cf002a26dc6e285611b85019600480430092013c152805505ca05340328ee91bf101960a68db1013a372a02ac04b050200cc1bc805300260ba406683fb02ee039c16f808f011604f46d883971a79010e01c80090092010c23880650082015429981b504020b940f98231089e089408082cd12aa123413381ad0d7a1ab406c815480ab0124004804f0086015401c82e500ce36746ca827b1b2d019e112844f029a019c221807319f20214074808188fe36e2039c22500e630c40408e5d0aea30ca039c22502c21ad436281d503e6060c0c3836480cf0894227814d00ce01cc6dc8dbd06ba33e2039c0731b560adc6d74073844a058436281d303ae004c03983031bc101ce112844f06be07b44af82330dee1a6c06540679b6637140318dc880ab0104238802b1332003c006817702e21e6a021c28100260f3a01cc2891b7d002600480ad00121212011c19d0e4d0026024803101660024152804b0086053401c82911b46365c0118c2a807300241528043029a01240188ee300960154208807300ce058c04a808d185e30cc01c8014811b10440a680311dc6008c6e28dc7014e00e623480af0136030401c4067809601cc152814d00ce0284011814b173d01ce01880b30665015602180490062002402580dd00b20e040d8807308d2092a021c0490012012c04b837900a6141417483fb08a600c40598293066100ee0d08d96801308c401d8049008601541ea808d0336003c09882af0011023602480bb08f206d41008a0d00fa07cc0c38103011a075c0e886bf1cbe02dc0bd8bda816f06ac588408d836a09e407280f708d10156021804900aa066c15782fd03360abc098800f00623c9c0044051836a0162021c03b009200c405b805507aa092c0ac80bd17b604fc0da8201141a09e40f981870356075c0ee8dbb00720234084829706e601441f780e080730f5401882df0072010c1268259023902f605e8031009202cc05b805500762c44063811f036a04241ad801f19ee12c46138f8519f5031e01883d505be02bc0218133023a09241268039023e080450681f3030e06ac0ee8240817b00ec01e8db9007a047a05bc00f02621d940df80c680ab00ec02c81b508f100ee01d83d500aa012405b80bd0336003c0988008817b02ec23440b780760f5402480b70eca003c09880c6816f14cc01d83d50062092c0ac865100aa03d40de8049017a03ec06d80b71cce15d436183a103f203f206dc049037a015401d803107aa092c05e80fb0a66056432880f51cce1b0c07e81f9074215d406d40fd835e00c419481930266060c245811c81f700c405783290266047410f8249049a00e407d80db81ea02fc12040bd81ea04940c281f304d202f2004c0c7001211a2063c22d049207ba05dc497042901660c2820304ea01f201dc055007614cc0a14055837a14cc024805507aa016421e845f01b6194405d810301fa39fc08d80b707a2075c2ba80c70742048410e85ce81fb043405f8e7f023606941e881d7018e007c090821d01fa173a087c09b021e0da205dc53307aa194415780db033601f40d7810d1cfe131c08d80b707a23a0c0eb8575076e0fec05d410d817e39fc263811b07a23a0c0eb83b707f60ffc05d80fd8aea340a05dc5d70b9e07ec10e8133018d02de05f8dba80b301541ea804900620abc0cd81bd0a66092c0ac8651016e07cc05d81f900b20c3405ec2dd00621c9c7278e5f043e05e408e818702660ca40c0405980b200c414080bf0236393c0eb821f023a04cc05e83290212034400f8d0301c317ac07040bb87aa00c4157819b05be02bc0218133023a087c124824d007202ec07dc2dd1cca36ea05dc0591c9d02de0c283a100e6085a01dc533061a33e4733825d080207d43aa803b04b50166286828880ab03ec0ab804900620a040de820300e60154157819b066e0cc428284c9099e0ce402c80bd017608bc2d780bf039d016628280b3023a087c1168295049a03f405b82dd00b2060a07ec505017e046c39381d71c72393c07e801f1a3a07ac5e440fd899e132428281f5021a0f442d78d0281f7012401882af033601f40d8824b00ab10f406d80ef00aa33e2077ce671cfa04ea06dc5330a1a0a24186407d806201f403a817f0301026e1ea82df015e0d340214049809202c204cccf7036e33fa04ac0db1a0d01ee1518cfa8093026c024806981322f8a024c16700920a94027822b00d2369c192807a80d3076c1528095064a005455b83fb00d2036c1c38f7880d301a46834095854a025205acbff002e345a04ac0fd06cd01260b3803306f2014c174804901ce03ec0b38049012e141415280b5196632446578ca3196a18dc2278094816b0de417482ef00a60fec04b85050502076411d82c9058a114c17a404982ce0de417482ef00a60fec04b8505009e0a94024841101de045c09a8caf195a02d40c58bb6826b07640fb411786f20ba4029842f026a0142024c05306f20ba42178033050201dc79380dd04061054024806d08be045a0b3c2690705015602a825c82c31be474182e10f85057e6e582b91bc5056e00f8c8282a333d40ba8c808287007c67d8d051a0e0adc68041059cce1b0c11281d5020a1ef209fc2511a4104ee15a83b6825f)) (q (ReplayFast.packedGroup 6 0x4c2bd83d505f6192c0e6820f029e157405481bb002215ac27a838505421854002808706a6043c12c825704a6018407c80ed05ba1e5a009ca0d030e08040f981b504f200c40098075039602a40168d7b02ea329a016c013005a0142014c017005235ec6dc8dbb071a038c0ee8e5f1b4a266416e817c8053003c1cd8031002e00242bb8db31af636e40148db704d60d9c65380b31b4a050414e818907a21dd461640298e4e1ce413584d306ce329c0598da5028206241e881d70e4616bc16e80c480432a3c12040179622003c0048017036a0804506851304f207cc0c3802105f6192c0a7855d002213d41c28005010e0484091842d01360324012c2f90355008601082e504ca142c22680ee8043004c1328a0d030e08040f98175036a09e401880750396017c21e80a9022a01f4098850b0e8a32ca00bcb11001e0e6c00b82e504ca113445b894d1c8236ac1a189991861005e00b801f047e2efc1798020802f0e6c01880b30215004e0da8a628023144c16a8ec2801f003c6da825f001f06f400880090026365414080330a2e005c0078da5004a03b412381890149009628b82af0aee134465381db0312049a00bc51700660a046d2802501ee36e46168dbb053a01c46db4013851606f4008828101ee00cc00b800f0025005e07b8009002a005a012c1dd0312035200bc0bf0e4e38e411f824100e2005c1a58194802f3d4c06b401382160a0c094845880230a0407b80090a2e0abc009804f00223b0c10882d1025610f400b8107194600fc6cf4017847a091400ac507023d0046008804f00120c844cc8281002603dc00a8d95020e1bac733868b1cfa0b040ad83db03c2106c0518c36802b0a0407b8013064208f4122801503ba0624383850708b2106c6f0401581ee0c840098517055e17e400a843d02560b44268850701bd005609681db03121c1c1db83fd0a0e3892008c28101ee004c02780090a2e0abc0088ec304220b44095806f087a005c00a82bc8023013c0048281002603dc008829f0642005400bc5071a8d00561b380bf193100464cc8281002600d402c40098162002400c8011054a005400b802505ca053402140258012005c008805307f6025c2828015003200943cf8d3c804b00646d84017802a004400480170032030c03f401780120054008801706f20ba40128053085e020c1894025800e0cbc1d281110661005e004801900220054048804f06f20ba4029842f07f6001c7938097099e141400d820300ee105403683ab08be08e4198804d023208b41248295049a07f42d78183030e027c65b805d1bd5005601480090022005c152814d05ae013c012844b002a03ac5fe4025809e00a40048011002e0a9418f8025005f104419d4025829a0094017847105ca01042278d97044a00dc18d82d8806f349c2278225137a18dc694402f854602441388d0c805300240088017054a053416b804f1b96005405a4017863e0de4029802f05d2016c77040118012004400b8019049d005e01180088023005c00481bd0022080450681f3030e00a418b8db31b2a36fc225802b05520d640ea813d0d8a0e4c37c86ee805705d422a4029802206f400b8009005600dc01d80290576365a01bc009005608040f9801b00060a242278101044a0ffc0ea86c50df23a0c1da83d105b60ce41a28cfa80570b9400f8091141a061c10081f302a100460de80170012006c001814d007200ac6d98d95089600dc112801103b607746538dbb07e20b6c0408339041500de6ca836708a9004600d800303a63a1436283d10df20042015c039002e0024132814d0036000c05c40178012006400b8da50047006411f4017802e06f4004801b02263a64011850507a200e4015847b1a7d00ae282802b08f634ea015c505003e39fc1b3844f07d5008e00d80f31d3210d404883f7006e006c0798e99086a001c11380d101120cba00bc231001200340de80390056005c0118c29186230b40318c3504de00f2011c009001a06f401c802b033e005c02080231a7e0b746dc8219089e24641b187f308da36ec6de84950aea0412011c1bd0012003401c802b002e008c08f8009001a06f401c802b017e00f600f8e7706ce39f41f58d030346113c2ba83fb020900ae286812e8047008c6a381471bc1008e0cc801f0dd619bc0be81db07d6018c6824017837a0024048800d007203c41188009002e329c1868366802f005c097836709f9005e286810a801b06d4100803d06fa1454167811102ca0572004c009015a1214004c0170012003401182e5054a053477480931b2d008e00680490096005c159800900660de402982e9019a039c16f808f011601e40d883c0801b00240118471002e01240068201008207cc0158317027208643cd82bf1b66365461681d50eba0512015c02300120034172820103e60a2400f8cf5044a0754362816119f50036004802308e2005c0248041001a04e417282190f3600ac15f8db3043630b2015cdf3008e3492006c017037a008c0a68009008211c4024805505ca113c03280730056003c006879b044a019c6ce407380ce36740398dc480cf007c13d8cfa80cb051c6e481c91bc10156011800902be0b92011c049002e0024140800f01ee008c1348d95008e33e2011c0551a7e30a40118bce80ab03fc6a340439dd2369a00bc0090092013c021805508e2) (ReplayFast.packedGroup 4 0x3075a0002001c0b1003a059a000c18d00060004061804f0012000c0e082a51b8a0e6c000838d0e7238e472f8da7060e365c0048003038202fc1b38dc71952012c617806b069606641b281b31b8614bc0c382ef09a6157c27f400180060c7c01780030012013c0e0807b000201a2001c4850462001400d80090016000c0558137141a061c10081f3001a001c6bd8db31b7636f40158a8f0d8a33e474180d2800f006c004800b015604dc10081f3001a2c4400382e504ca003c6828de514de0efa007c3fd0e961c1c3638020800f28340c3820103e604dc0488024800708c40de8005000e0e0c00c823f003e003c02b8e2f098e1bd47418002801f003c00f80568007000c67d400f803e0d9c1f54007837a001400c801b0016002428b8ec3000e36e46de8da502260b74122838d1cbe05f40ee81db1b7633e4653857707e20042003c0050046002400a801b0016145c7618007098e007c3738e831a0a0c640e3800e8007006c0018197089a0b9a008c4010089003e3a28027087a0d6c2594005800a098c12f80058462005c0078009000a0b940088db31af6052410081f313322c0416e89cd1b750046172839b1b66052422689991cda30b2002c017001e00240188029036a0804506851304f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27164 : (runProg 6 (evenMask 217) (s27164,get4 s27164 0) p27164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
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
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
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
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h75 h82 h83 h85 h89 h110 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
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
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s27164 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5063,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1420 32),Z5824,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2205,(R Z6839 u68 68),Z2205,Z2205⟩,⟨Z3121,Z7741,Z3121,Z3121⟩⟩,⟨⟨Z372,Z5213,Z372,Z372⟩,⟨(R u32 Z1628 32),Z6102,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z7176 u21 21) u75 75) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3394⟩,⟨⟨Z647,Z5427,Z647,Z647⟩,⟨Z1845,Z6336,Z1845,Z1845⟩,⟨(R Z2678 u115 115),(R (R (R Z7339 u21 21) u75 75) u85 85),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3701⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5648,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z2021,Z6642,Z2021,Z2021⟩,⟨(R Z2942 u89 89),(R (R (R Z7509 u21 21) u82 82) u85 85),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3881⟩⟩,⟨⟨⟨(R u3 Z146 3),Z5100,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1476,Z5864,Z1476,Z1476⟩,⟨(R u48 Z2249 48),(R (R Z6889 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u54 Z3163 54),Z7816,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5263,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1654 96),Z6166,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2435 112),(R Z7207 u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3451⟩,⟨⟨Z671,Z5463,Z671,Z671⟩,⟨Z1899,(R Z6400 u82 82),Z1899,Z1899⟩,⟨(R u54 Z2744 54),(R Z7366 u75 75),(R u54 Z2744 54),(R u54 Z2744 54)⟩,Z3762⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5713,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u112 Z2064 112),(R (R (R Z6719 u21 21) u68 68) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2990,(R (R (R Z7641 u21 21) u85 85) u89 89),Z2990,Z2990⟩,Z4750⟩⟩,⟨⟨⟨Z277,Z5139,Z277,Z277⟩,⟨(R u32 Z1532 32),Z5951,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2305,Z7047,Z2305,Z2305⟩,Z3232⟩,⟨⟨Z505,Z5303,Z505,Z505⟩,⟨Z1749,Z6212,Z1749,Z1749⟩,⟨(R u112 Z2484 112),Z7265,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3555⟩,⟨⟨Z736,Z5498,Z736,Z736⟩,⟨(R u54 Z1932 54),(R Z6496 u89 89),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R Z2810 u51 51),(R (R Z7426 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3823⟩,⟨⟨(R u96 Z1232 96),Z5748,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2119,(R (R Z6769 u68 68) u75 75),Z2119,Z2119⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7660 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4893⟩⟩,⟨⟨⟨Z298,Z5163,Z298,Z298⟩,⟨(R u32 Z1576 32),(R Z6028 u68 68),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2338,(R (R Z7111 u21 21) u85 85),Z2338,Z2338⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z567,Z5377,Z567,Z567⟩,⟨(R u3 Z1783 3),(R Z6272 u75 75),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2647,(R Z7301 u75 75),Z2647,Z2647⟩,Z3637⟩,⟨⟨(R Z775 u75 75),Z5564,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1990,Z6576,Z1990,Z1990⟩,⟨(R u54 Z2841 54),Z7455,(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z3863⟩,⟨⟨Z1327,Z5788,Z1327,Z1327⟩,⟨Z2162,(R (R Z6805 u68 68) u82 82),Z2162,Z2162⟩,⟨Z3068,(R (R Z7683 u21 21) u85 85),Z3068,Z3068⟩,Z5001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5067,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1431 32),Z5834,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2223,(R Z6852 u68 68),Z2223,Z2223⟩,⟨(R Z3131 u57 57),Z7772,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z379,Z5227,Z379,Z379⟩,⟨(R u32 Z1642 32),Z6112,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2405 48),(R Z7182 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3418⟩,⟨⟨Z652,Z5434,Z652,Z652⟩,⟨Z1852,Z6344,Z1852,Z1852⟩,⟨(R u54 (R u49 Z2686 49) 54),(R (R Z7343 u75 75) u89 89),(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,Z3708⟩,⟨⟨Z1002,Z5671,Z1002,Z1002⟩,⟨Z2025,Z6664,Z2025,Z2025⟩,⟨Z2962,(R Z7531 u82 82),Z2962,Z2962⟩,Z3885⟩⟩,⟨⟨⟨Z161,Z5110,Z161,Z161⟩,⟨Z1508,Z5868,Z1508,Z1508⟩,⟨(R u48 Z2260 48),(R (R Z6934 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u54 Z3175 54)⟩,⟨⟨Z489,Z5267,Z489,Z489⟩,⟨(R u96 Z1658 96),Z6176,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2458 48),(R (R Z7230 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3456⟩,⟨⟨Z692,Z5475,Z692,Z692⟩,⟨Z1906,(R (R Z6460 u21 21) u85 85),Z1906,Z1906⟩,⟨(R u54 Z2754 54),(R Z7375 u75 75),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3767⟩,⟨⟨(R Z1172 u21 21),Z5722,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u112 Z2073 112),(R (R (R Z6736 u21 21) u68 68) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2994,(R (R Z7646 u21 21) u85 85),Z2994,Z2994⟩,Z4767⟩⟩,⟨⟨⟨Z284,Z5143,Z284,Z284⟩,⟨(R u96 Z1546 96),(R (R Z5968 u68 68) u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2311,(R Z7071 u89 89),Z2311,Z2311⟩,Z3236⟩,⟨⟨Z509,Z5307,Z509,Z509⟩,⟨Z1753,Z6224,Z1753,Z1753⟩,⟨(R u113 Z2507 113),Z7275,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3564⟩,⟨⟨Z740,Z5503,Z740,Z740⟩,⟨(R u54 Z1941 54),(R Z6512 u89 89),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2821,(R (R Z7431 u21 21) u85 85),Z2821,Z2821⟩,Z3832⟩,⟨⟨(R u96 Z1242 96),Z5759,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2131,(R (R Z6777 u68 68) u75 75),Z2131,Z2131⟩,⟨Z3037,(R (R Z7665 u21 21) u85 85),Z3037,Z3037⟩,Z4904⟩⟩,⟨⟨⟨Z309,Z5178,Z309,Z309⟩,⟨(R u32 Z1581 32),Z6044,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2342 u110 110),(R (R Z7116 u21 21) u85 85),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3322⟩,⟨⟨Z591,Z5393,Z591,Z591⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6284 u75 75),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R (R Z7308 u21 21) u75 75) u82 82) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3654⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5584,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2002,Z6596,Z2002,Z2002⟩,⟨Z2865,Z7461,Z2865,Z2865⟩,Z3869⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z5798,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2172,(R (R (R Z6821 u21 21) u68 68) u85 85),Z2172,Z2172⟩,⟨Z3080,(R (R Z7687 u21 21) u85 85),Z3080,Z3080⟩,Z5050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5071,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1445 96),Z5848,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2236,(R Z6856 u68 68),Z2236,Z2236⟩,⟨Z3151,Z7793,Z3151,Z3151⟩⟩,⟨⟨(R u65 Z437 65),Z5247,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1646 96),Z6136,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),(R (R Z7190 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3434⟩,⟨⟨Z657,Z5442,Z657,Z657⟩,⟨(R Z1869 u68 68),(R (R Z6360 u82 82) u89 89),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u49 Z2698 49),(R (R Z7349 u75 75) u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3724⟩,⟨⟨(R u83 Z1024 83),Z5679,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R u48 Z2038 48),Z6692,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7545 u82 82),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5122,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1516 u85 85),Z5872,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2274 112),(R (R Z6978 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R (R Z3208 u110 110) u118 118)⟩,⟨⟨Z496,Z5281,Z496,Z496⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6190 u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2471 48),(R (R Z7235 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3491⟩,⟨⟨Z702,Z5479,Z702,Z702⟩,⟨Z1919,(R (R Z6470 u21 21) u85 85),Z1919,Z1919⟩,⟨(R u54 (R Z2759 u50 50) 54),(R Z7392 u75 75),(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,Z3774⟩,⟨⟨(R u83 Z1191 83),Z5733,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6747 u68 68),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2998,(R (R Z7651 u21 21) u85 85),Z2998,Z2998⟩,Z4795⟩⟩,⟨⟨⟨Z290,Z5147,Z290,Z290⟩,⟨(R u96 Z1557 96),(R Z5996 u68 68),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2315,Z7079,Z2315,Z2315⟩,Z3261⟩,⟨⟨Z518,Z5323,Z518,Z518⟩,⟨Z1757,(R (R (R Z6246 u21 21) u75 75) u85 85),Z1757,Z1757⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z7288,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3615⟩,⟨⟨Z747,Z5507,Z747,Z747⟩,⟨Z1963,Z6536,Z1963,Z1963⟩,⟨Z2829,(R Z7436 u89 89),Z2829,Z2829⟩,Z3852⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5779,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2136,(R Z6785 u68 68),Z2136,Z2136⟩,⟨(R Z3047 u115 115),(R (R Z7670 u21 21) u85 85),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4920⟩⟩,⟨⟨⟨Z336,Z5185,Z336,Z336⟩,⟨(R u96 Z1602 96),Z6062,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2346 u110 110),Z7137,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3331⟩,⟨⟨Z618,Z5409,Z618,Z618⟩,⟨Z1821,(R Z6296 u82 82),Z1821,Z1821⟩,⟨Z2670,(R (R Z7313 u75 75) u82 82),Z2670,Z2670⟩,Z3661⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5606,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2010,Z6606,Z2010,Z2010⟩,⟨Z2891,Z7468,Z2891,Z2891⟩,Z3873⟩,⟨⟨(R Z1359 u82 82),Z5807,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2182,(R (R (R Z6826 u21 21) u68 68) u85 85),Z2182,Z2182⟩,⟨Z3099,(R Z7703 u89 89),Z3099,Z3099⟩,Z5054⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5091,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u96 Z1456 96),Z5858,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2240 u75 75),(R Z6870 u68 68),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3155,Z7800,Z3155,Z3155⟩⟩,⟨⟨Z459,Z5259,Z459,Z459⟩,⟨(R u96 Z1650 96),Z6156,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2431 112),Z7199,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3445⟩,⟨⟨Z667,Z5459,Z667,Z667⟩,⟨(R Z1892 u33 33),(R Z6376 u82 82),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7353 u75 75),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3758⟩,⟨⟨(R u54 Z1114 54),Z5706,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u48 Z2048 48),Z6708,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2984,(R (R (R Z7636 u21 21) u85 85) u89 89),Z2984,Z2984⟩,Z4512⟩⟩,⟨⟨⟨Z261,Z5132,Z261,Z261⟩,⟨(R u32 Z1521 32),Z5922,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2285 112),Z7038,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3223⟩,⟨⟨Z501,Z5290,Z501,Z501⟩,⟨(R (R Z1734 u2 2) u33 33),Z6202,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2476 112),(R Z7239 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3510⟩,⟨⟨(R Z721 u110 110),Z5487,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1924,(R (R Z6482 u21 21) u85 85),Z1924,Z1924⟩,⟨Z2797,(R Z7403 u82 82),Z2797,Z2797⟩,Z3810⟩,⟨⟨(R u32 Z1209 32),Z5744,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2110,(R Z6757 u68 68),Z2110,Z2110⟩,⟨Z3009,(R (R Z7656 u21 21) u85 85),Z3009,Z3009⟩,Z4854⟩⟩,⟨⟨⟨Z294,Z5158,Z294,Z294⟩,⟨(R u96 Z1561 96),(R Z6016 u68 68),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2320,(R Z7091 u82 82),Z2320,Z2320⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u3 Z530 3),Z5368,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨Z1762,(R Z6260 u75 75),Z1762,Z1762⟩,⟨(R (R Z2574 u82 82) u118 118),(R (R Z7296 u75 75) u89 89),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,Z3619⟩,⟨⟨Z765,Z5541,Z765,Z765⟩,⟨(R (R Z1976 u110 110) u118 118),Z6560,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2836 u115 115),Z7446,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3859⟩,⟨⟨Z1309,Z5784,Z1309,Z1309⟩,⟨Z2145,(R (R (R Z6795 u68 68) u82 82) u89 89),Z2145,Z2145⟩,⟨Z3052,(R (R Z7675 u21 21) u85 85),Z3052,Z3052⟩,Z4957⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5192,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1606 96),Z6080,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2352 48),Z7169,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3339⟩,⟨⟨Z634,Z5415,Z634,Z634⟩,⟨Z1834,Z6312,Z1834,Z1834⟩,⟨Z2674,(R (R (R Z7334 u21 21) u75 75) u85 85),Z2674,Z2674⟩,Z3668⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5623,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z2016,Z6624,Z2016,Z2016⟩,⟨(R u113 Z2927 113),(R (R (R Z7502 u21 21) u82 82) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3877⟩,⟨⟨(R u83 Z1395 83),Z5813,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R Z2188 u110 110),(R (R Z6830 u68 68) u89 89),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3105,(R Z7711 u89 89),Z3105,Z3105⟩,Z5059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5064,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1425 32),Z5828,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2209,(R Z6840 u68 68),Z2209,Z2209⟩,⟨(R Z3126 u57 57),Z7747,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z375,Z5217,Z375,Z375⟩,⟨(R u32 Z1629 32),Z6104,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2402 48),(R (R Z7177 u75 75) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3395⟩,⟨⟨Z648,Z5429,Z648,Z648⟩,⟨Z1846,Z6338,Z1846,Z1846⟩,⟨(R Z2679 u115 115),(R (R (R Z7340 u21 21) u75 75) u85 85),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3703⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5649,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z2022,Z6644,Z2022,Z2022⟩,⟨Z2946,(R (R (R Z7510 u21 21) u82 82) u85 85),Z2946,Z2946⟩,Z3882⟩⟩,⟨⟨⟨Z158,Z5101,Z158,Z158⟩,⟨Z1482,Z5865,Z1482,Z1482⟩,⟨(R u48 Z2254 48),(R (R Z6905 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3165,Z7827,Z3165,Z3165⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5264,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1655 96),Z6168,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z7227 u21 21) u85 85) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3452⟩,⟨⟨Z676,Z5472,Z676,Z676⟩,⟨Z1900,(R (R (R Z6450 u21 21) u85 85) u89 89),Z1900,Z1900⟩,⟨(R u54 Z2748 54),(R Z7367 u75 75),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3763⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5716,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u112 Z2065 112),(R Z6729 u68 68),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2991,(R (R (R Z7642 u21 21) u85 85) u89 89),Z2991,Z2991⟩,Z4751⟩⟩,⟨⟨⟨Z281,Z5140,Z281,Z281⟩,⟨(R u32 Z1533 32),(R Z5956 u68 68),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2306,Z7050,Z2306,Z2306⟩,Z3233⟩,⟨⟨Z506,Z5304,Z506,Z506⟩,⟨Z1750,Z6218,Z1750,Z1750⟩,⟨(R u112 Z2485 112),Z7266,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3559⟩,⟨⟨Z737,Z5499,Z737,Z737⟩,⟨(R u54 Z1934 54),(R Z6504 u89 89),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R Z2813 u51 51),(R (R Z7427 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3829⟩,⟨⟨(R u96 Z1235 96),Z5749,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2122,(R (R Z6771 u68 68) u75 75),Z2122,Z2122⟩,⟨Z3031,(R (R Z7661 u21 21) u85 85),Z3031,Z3031⟩,Z4900⟩⟩,⟨⟨⟨Z299,Z5167,Z299,Z299⟩,⟨(R u32 Z1578 32),Z6032,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2339,(R (R Z7112 u21 21) u85 85),Z2339,Z2339⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z574,Z5381,Z574,Z574⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6278 u75 75),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2648,(R Z7303 u75 75),Z2648,Z2648⟩,Z3639⟩,⟨⟨Z777,Z5579,Z777,Z777⟩,⟨Z1991,Z6580,Z1991,Z1991⟩,⟨(R u54 Z2843 54),Z7458,(R u54 Z2843 54),(R u54 Z2843 54)⟩,Z3864⟩,⟨⟨Z1330,Z5792,Z1330,Z1330⟩,⟨Z2164,(R (R (R (R Z6818 u21 21) u68 68) u85 85) u89 89),Z2164,Z2164⟩,⟨Z3075,(R (R Z7684 u21 21) u85 85),Z3075,Z3075⟩,Z5007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5068,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1432 32),Z5835,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2226,(R Z6853 u68 68),Z2226,Z2226⟩,⟨Z3133,Z7775,Z3133,Z3133⟩⟩,⟨⟨Z403,Z5230,Z403,Z403⟩,⟨(R u96 Z1643 96),(R Z6116 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2407 48),(R Z7184 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3420⟩,⟨⟨Z653,Z5436,Z653,Z653⟩,⟨Z1856,Z6348,Z1856,Z1856⟩,⟨(R u54 (R u49 Z2687 49) 54),(R (R Z7344 u75 75) u89 89),(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,Z3710⟩,⟨⟨Z1005,Z5673,Z1005,Z1005⟩,⟨Z2027,Z6668,Z2027,Z2027⟩,⟨Z2965,(R Z7536 u82 82),Z2965,Z2965⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5116,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5869,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2261 48),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u54 Z3176 54)⟩,⟨⟨Z491,Z5272,Z491,Z491⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6178 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2461 48),(R (R Z7231 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3460⟩,⟨⟨Z694,Z5476,Z694,Z694⟩,⟨Z1907,(R (R Z6462 u21 21) u85 85),Z1907,Z1907⟩,⟨(R u54 (R Z2755 u50 50) 54),(R Z7384 u75 75),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩,Z3769⟩,⟨⟨(R Z1173 u19 19),Z5723,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨(R u112 Z2074 112),(R Z6739 u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2995,(R (R Z7648 u21 21) u85 85),Z2995,Z2995⟩,Z4773⟩⟩,⟨⟨⟨Z286,Z5144,Z286,Z286⟩,⟨(R u96 Z1548 96),(R (R (R Z5982 u21 21) u68 68) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2312,Z7075,Z2312,Z2312⟩,Z3248⟩,⟨⟨Z510,Z5308,Z510,Z510⟩,⟨Z1754,Z6228,Z1754,Z1754⟩,⟨(R u113 Z2508 113),Z7276,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3572⟩,⟨⟨Z741,Z5504,Z741,Z741⟩,⟨(R u54 Z1943 54),(R Z6524 u89 89),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2822,(R (R Z7432 u21 21) u85 85),Z2822,Z2822⟩,Z3847⟩,⟨⟨(R u96 Z1244 96),Z5764,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2133,(R (R Z6778 u68 68) u75 75),Z2133,Z2133⟩,⟨Z3041,(R (R Z7666 u21 21) u85 85),Z3041,Z3041⟩,Z4910⟩⟩,⟨⟨⟨Z310,Z5179,Z310,Z310⟩,⟨(R u32 Z1582 32),(R Z6048 u82 82),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2343 u110 110),(R (R Z7117 u21 21) u85 85),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3324⟩,⟨⟨(R Z614 u75 75),Z5394,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6288 u75 75),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2667,(R (R (R Z7309 u75 75) u82 82) u89 89),Z2667,Z2667⟩,Z3656⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5586,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2004,Z6600,Z2004,Z2004⟩,⟨Z2872,Z7462,Z2872,Z2872⟩,Z3870⟩,⟨⟨(R Z1356 u89 89),Z5800,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2176,(R (R (R Z6822 u21 21) u68 68) u85 85),Z2176,Z2176⟩,⟨Z3081,(R Z7694 u89 89),Z3081,Z3081⟩,Z5051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5072,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z1446 96),Z5849,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2237 u75 75),(R Z6860 u68 68),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3152,Z7795,Z3152,Z3152⟩⟩,⟨⟨(R u65 Z441 65),Z5253,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1647 96),Z6140,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2411 48),(R Z7191 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3436⟩,⟨⟨Z663,Z5453,Z663,Z663⟩,⟨(R Z1870 u68 68),(R Z6362 u82 82),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2718 113),(R (R Z7350 u75 75) u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3733⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z5692,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R u48 Z2039 48),Z6696,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2978,(R (R (R Z7633 u21 21) u85 85) u89 89),Z2978,Z2978⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5123,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5883,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2275 112),(R (R Z6979 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R (R Z3210 u110 110) u118 118)⟩,⟨⟨Z497,Z5283,Z497,Z497⟩,⟨Z1712,(R Z6192 u89 89),Z1712,Z1712⟩,⟨(R u112 Z2473 112),(R (R Z7236 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3493⟩,⟨⟨Z703,Z5480,Z703,Z703⟩,⟨Z1920,(R (R Z6472 u21 21) u85 85),Z1920,Z1920⟩,⟨Z2787,(R Z7394 u75 75),Z2787,Z2787⟩,Z3793⟩,⟨⟨(R u83 Z1192 83),Z5738,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6748 u68 68) u75 75),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2999,(R (R Z7652 u21 21) u85 85),Z2999,Z2999⟩,Z4812⟩⟩,⟨⟨⟨Z291,Z5148,Z291,Z291⟩,⟨(R u96 Z1558 96),(R Z6000 u68 68),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2316,(R (R (R Z7083 u21 21) u82 82) u85 85),Z2316,Z2316⟩,Z3262⟩,⟨⟨Z519,Z5325,Z519,Z519⟩,⟨Z1759,(R (R (R Z6248 u21 21) u75 75) u85 85),Z1759,Z1759⟩,⟨(R u113 Z2550 113),Z7289,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3616⟩,⟨⟨Z748,Z5508,Z748,Z748⟩,⟨(R (R Z1971 u110 110) u118 118),Z6540,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2833,(R Z7438 u89 89),Z2833,Z2833⟩,Z3854⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5780,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2138,(R Z6786 u68 68),Z2138,Z2138⟩,⟨(R Z3049 u115 115),(R (R Z7671 u21 21) u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4926⟩⟩,⟨⟨⟨Z346,Z5186,Z346,Z346⟩,⟨(R u96 Z1603 96),Z6064,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),Z7142,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3333⟩,⟨⟨Z621,Z5412,Z621,Z621⟩,⟨Z1822,(R (R Z6302 u21 21) u85 85),Z1822,Z1822⟩,⟨Z2671,(R (R Z7319 u75 75) u82 82),Z2671,Z2671⟩,Z3663⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5615,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2013,Z6608,Z2013,Z2013⟩,⟨(R Z2892 u118 118),Z7471,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3874⟩,⟨⟨Z1360,Z5809,Z1360,Z1360⟩,⟨(R Z2183 u110 110),(R (R (R Z6827 u21 21) u68 68) u85 85),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3101,(R Z7704 u89 89),Z3101,Z3101⟩,Z5056⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5093,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u96 Z1457 96),Z5859,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2241 u75 75),(R Z6872 u68 68),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3156,Z7804,Z3156,Z3156⟩⟩,⟨⟨Z471,Z5260,Z471,Z471⟩,⟨(R u96 Z1651 96),Z6158,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2432 112),Z7200,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3446⟩,⟨⟨Z668,Z5460,Z668,Z668⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6380 u82 82),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u54 Z2736 54),(R Z7354 u75 75),(R u54 Z2736 54),(R u54 Z2736 54)⟩,Z3759⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5707,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2050 48),Z6710,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2985,(R (R (R Z7637 u21 21) u85 85) u89 89),Z2985,Z2985⟩,Z4536⟩⟩,⟨⟨⟨Z262,Z5133,Z262,Z262⟩,⟨(R u32 Z1522 32),Z5930,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),(R (R Z7041 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3225⟩,⟨⟨Z502,Z5291,Z502,Z502⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6204,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2481 112),Z7259,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3536⟩,⟨⟨(R Z723 u110 110),Z5490,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u54 Z1927 54),(R (R Z6484 u21 21) u85 85),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2807,(R (R (R Z7423 u21 21) u85 85) u89 89),Z2807,Z2807⟩,Z3813⟩,⟨⟨(R u32 Z1215 32),Z5745,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2113,(R (R Z6764 u68 68) u75 75),Z2113,Z2113⟩,⟨Z3018,(R (R Z7657 u21 21) u85 85),Z3018,Z3018⟩,Z4874⟩⟩,⟨⟨⟨Z295,Z5159,Z295,Z295⟩,⟨(R u32 Z1573 32),(R Z6020 u68 68),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2333,(R (R (R Z7107 u21 21) u85 85) u89 89),Z2333,Z2333⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z531,Z5369,Z531,Z531⟩,⟨Z1763,(R Z6264 u75 75),Z1763,Z1763⟩,⟨Z2628,(R Z7297 u75 75),Z2628,Z2628⟩,Z3620⟩,⟨⟨(R Z771 u75 75),Z5555,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1977,Z6564,Z1977,Z1977⟩,⟨(R Z2838 u115 115),Z7452,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3860⟩,⟨⟨Z1315,Z5785,Z1315,Z1315⟩,⟨Z2146,(R (R Z6797 u68 68) u82 82),Z2146,Z2146⟩,⟨Z3054,(R (R Z7676 u21 21) u85 85),Z3054,Z3054⟩,Z4964⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5197,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1607 96),Z6092,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),Z7172,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3341⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5416,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1839,Z6320,Z1839,Z1839⟩,⟨(R Z2675 u115 115),(R (R (R Z7335 u21 21) u75 75) u85 85),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3670⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5625,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2018,Z6628,Z2018,Z2018⟩,⟨(R u113 Z2930 113),(R (R (R Z7503 u21 21) u82 82) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3878⟩,⟨⟨(R u83 Z1404 83),Z5814,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2189,(R (R Z6832 u68 68) u89 89),Z2189,Z2189⟩,⟨Z3108,(R Z7712 u89 89),Z3108,Z3108⟩,Z5060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5065,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1426 32),Z5832,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2212,(R Z6848 u68 68),Z2212,Z2212⟩,⟨(R Z3128 u57 57),Z7753,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z377,Z5221,Z377,Z377⟩,⟨(R u32 Z1631 32),(R Z6108 u75 75),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2403 48),(R Z7179 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3397⟩,⟨⟨Z650,Z5430,Z650,Z650⟩,⟨Z1847,Z6340,Z1847,Z1847⟩,⟨Z2681,(R (R (R Z7341 u21 21) u75 75) u85 85),Z2681,Z2681⟩,Z3704⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5652,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z2023,Z6648,Z2023,Z2023⟩,⟨Z2958,(R (R (R Z7511 u21 21) u82 82) u85 85),Z2958,Z2958⟩,Z3883⟩⟩,⟨⟨⟨Z159,Z5103,Z159,Z159⟩,⟨Z1485,Z5866,Z1485,Z1485⟩,⟨(R u48 Z2255 48),(R (R Z6918 u75 75) u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u54 Z3166 54),Z7849,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z486,Z5265,Z486,Z486⟩,⟨(R u96 Z1656 96),(R Z6172 u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2437 112),(R (R Z7228 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3454⟩,⟨⟨Z678,Z5473,Z678,Z678⟩,⟨Z1901,(R (R (R Z6452 u21 21) u85 85) u89 89),Z1901,Z1901⟩,⟨(R u54 Z2749 54),(R Z7369 u75 75),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3764⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5720,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u112 Z2067 112),(R Z6733 u68 68),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2992,(R (R Z7643 u21 21) u85 85),Z2992,Z2992⟩,Z4757⟩⟩,⟨⟨⟨Z282,Z5141,Z282,Z282⟩,⟨(R u32 Z1534 32),(R Z5960 u68 68),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2308,(R (R (R Z7056 u21 21) u75 75) u85 85),Z2308,Z2308⟩,Z3234⟩,⟨⟨Z507,Z5305,Z507,Z507⟩,⟨Z1751,Z6220,Z1751,Z1751⟩,⟨(R u112 (R Z2487 u110 110) 112),Z7269,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,Z3560⟩,⟨⟨Z738,Z5501,Z738,Z738⟩,⟨(R u54 Z1936 54),(R Z6506 u89 89),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2815,(R (R Z7428 u21 21) u85 85),Z2815,Z2815⟩,Z3830⟩,⟨⟨(R u96 Z1236 96),Z5751,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2125,(R (R Z6772 u68 68) u75 75),Z2125,Z2125⟩,⟨Z3032,(R (R Z7663 u21 21) u85 85),Z3032,Z3032⟩,Z4901⟩⟩,⟨⟨⟨Z300,Z5173,Z300,Z300⟩,⟨(R u32 Z1579 32),Z6036,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2340,(R (R Z7114 u21 21) u85 85),Z2340,Z2340⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z588,Z5386,Z588,Z588⟩,⟨Z1796,(R Z6280 u75 75),Z1796,Z1796⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7304 u75 75),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3641⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5582,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1993,Z6588,Z1993,Z1993⟩,⟨(R u54 Z2844 54),Z7459,(R u54 Z2844 54),(R u54 Z2844 54)⟩,Z3866⟩,⟨⟨Z1352,Z5794,Z1352,Z1352⟩,⟨Z2170,(R (R (R Z6819 u21 21) u68 68) u85 85),Z2170,Z2170⟩,⟨Z3077,(R (R Z7685 u21 21) u85 85),Z3077,Z3077⟩,Z5025⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z5069,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u96 Z1440 96),Z5837,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2229,(R Z6854 u68 68),Z2229,Z2229⟩,⟨Z3140,Z7779,Z3140,Z3140⟩⟩,⟨⟨(R Z404 u68 68),Z5236,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1644 96),(R (R Z6124 u21 21) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2408 48),(R Z7185 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3427⟩,⟨⟨Z654,Z5439,Z654,Z654⟩,⟨Z1865,(R (R (R Z6354 u21 21) u82 82) u85 85),Z1865,Z1865⟩,⟨(R u49 Z2692 49),(R (R Z7345 u75 75) u89 89),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3716⟩,⟨⟨(R Z1014 u19 19),Z5674,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨Z2028,Z6670,Z2028,Z2028⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7538 u82 82),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5118,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5870,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z6973 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3181⟩,⟨⟨Z492,Z5278,Z492,Z492⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6180 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2466 48),(R (R Z7232 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3465⟩,⟨⟨Z695,Z5477,Z695,Z695⟩,⟨Z1911,(R (R Z6464 u21 21) u85 85),Z1911,Z1911⟩,⟨(R u54 (R Z2756 u50 50) 54),(R Z7386 u75 75),(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩,Z3771⟩,⟨⟨(R (R Z1174 u19 19) u21 21),Z5727,(R (R Z1174 u19 19) u21 21),(R (R Z1174 u19 19) u21 21)⟩,⟨Z2083,(R Z6742 u68 68),Z2083,Z2083⟩,⟨Z2996,(R (R Z7649 u21 21) u85 85),Z2996,Z2996⟩,Z4779⟩⟩,⟨⟨⟨Z288,Z5145,Z288,Z288⟩,⟨(R u96 Z1549 96),(R (R (R Z5984 u21 21) u68 68) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2313,Z7076,Z2313,Z2313⟩,Z3258⟩,⟨⟨Z511,Z5309,Z511,Z511⟩,⟨Z1755,Z6232,Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z7281,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3613⟩,⟨⟨Z742,Z5505,Z742,Z742⟩,⟨Z1951,(R Z6528 u89 89),Z1951,Z1951⟩,⟨Z2823,(R (R Z7433 u21 21) u85 85),Z2823,Z2823⟩,Z3848⟩,⟨⟨(R u96 Z1245 96),Z5765,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2134,(R (R Z6779 u68 68) u82 82),Z2134,Z2134⟩,⟨Z3044,(R (R Z7667 u21 21) u85 85),Z3044,Z3044⟩,Z4916⟩⟩,⟨⟨⟨Z334,Z5183,Z334,Z334⟩,⟨(R u96 Z1599 96),(R (R Z6056 u21 21) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2344 u110 110),(R Z7120 u89 89),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3326⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5399,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6290 u75 75),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2668,(R (R Z7311 u75 75) u82 82),Z2668,Z2668⟩,Z3658⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5597,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2007,Z6602,Z2007,Z2007⟩,⟨Z2885,Z7464,Z2885,Z2885⟩,Z3871⟩,⟨⟨(R (R Z1357 u82 82) u89 89),Z5803,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2177,(R (R (R Z6823 u21 21) u68 68) u85 85),Z2177,Z2177⟩,⟨Z3092,(R Z7701 u89 89),Z3092,Z3092⟩,Z5052⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5077,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u96 Z1450 96),Z5852,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2238 u75 75),(R Z6861 u68 68),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3153,Z7797,Z3153,Z3153⟩⟩,⟨⟨(R u65 Z450 65),Z5257,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1648 96),Z6142,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2428 112),Z7194,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3437⟩,⟨⟨Z665,Z5455,Z665,Z665⟩,⟨Z1871,(R Z6364 u82 82),Z1871,Z1871⟩,⟨(R u113 Z2719 113),(R (R Z7351 u75 75) u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3739⟩,⟨⟨Z1095,Z5702,Z1095,Z1095⟩,⟨(R u48 Z2041 48),Z6698,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2979,(R (R (R Z7634 u21 21) u85 85) u89 89),Z2979,Z2979⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5125,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5887,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2279 112),(R (R Z6980 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3211⟩,⟨⟨Z498,Z5287,Z498,Z498⟩,⟨Z1723,Z6196,Z1723,Z1723⟩,⟨(R u112 Z2474 112),(R (R Z7237 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3495⟩,⟨⟨(R Z719 u110 110),Z5484,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1922,(R (R Z6478 u21 21) u85 85),Z1922,Z1922⟩,⟨Z2795,(R (R (R Z7399 u21 21) u82 82) u85 85),Z2795,Z2795⟩,Z3794⟩,⟨⟨(R u83 Z1193 83),Z5741,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6750 u68 68) u82 82),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3005,(R (R Z7653 u21 21) u85 85),Z3005,Z3005⟩,Z4829⟩⟩,⟨⟨⟨Z292,Z5152,Z292,Z292⟩,⟨(R u96 Z1559 96),(R Z6004 u68 68),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2318,(R Z7086 u82 82),Z2318,Z2318⟩,Z3264⟩,⟨⟨Z522,Z5362,Z522,Z522⟩,⟨Z1760,(R (R Z6252 u75 75) u89 89),Z1760,Z1760⟩,⟨(R u113 Z2551 113),(R (R Z7293 u75 75) u82 82),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3617⟩,⟨⟨Z749,Z5537,Z749,Z749⟩,⟨(R Z1972 u110 110),Z6544,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2834 u115 115),(R Z7441 u89 89),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3855⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5781,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2141,(R Z6790 u68 68),Z2141,Z2141⟩,⟨(R Z3050 u115 115),(R (R Z7672 u21 21) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4932⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5188,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1604 96),Z6074,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2350 48),Z7145,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3335⟩,⟨⟨Z622,Z5413,Z622,Z622⟩,⟨Z1828,(R (R Z6304 u21 21) u85 85),Z1828,Z1828⟩,⟨Z2672,(R (R (R (R Z7332 u21 21) u75 75) u85 85) u89 89),Z2672,Z2672⟩,Z3665⟩,⟨⟨Z894,Z5618,Z894,Z894⟩,⟨Z2014,Z6616,Z2014,Z2014⟩,⟨(R u113 Z2921 113),Z7472,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3875⟩,⟨⟨Z1376,Z5811,Z1376,Z1376⟩,⟨(R Z2184 u110 110),(R (R (R Z6828 u21 21) u68 68) u85 85),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3103,(R Z7705 u89 89),Z3103,Z3103⟩,Z5057⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5097,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1458 96),Z5862,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2243 48),(R Z6873 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3157,Z7812,Z3157,Z3157⟩⟩,⟨⟨Z472,Z5261,Z472,Z472⟩,⟨(R u96 Z1652 96),Z6160,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z7203 u21 21) u82 82) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3447⟩,⟨⟨Z669,Z5461,Z669,Z669⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6392 u82 82),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u54 Z2742 54),(R Z7360 u75 75),(R u54 Z2742 54),(R u54 Z2742 54)⟩,Z3760⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5709,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u112 Z2058 112),Z6712,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2988,(R (R (R Z7639 u21 21) u85 85) u89 89),Z2988,Z2988⟩,Z4720⟩⟩,⟨⟨⟨Z263,Z5137,Z263,Z263⟩,⟨(R u32 Z1523 32),Z5942,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,Z7045,Z2295,Z2295⟩,Z3228⟩,⟨⟨Z503,Z5293,Z503,Z503⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6208,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2482 112),Z7262,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3542⟩,⟨⟨Z724,Z5492,Z724,Z724⟩,⟨(R u54 Z1930 54),(R (R Z6488 u21 21) u85 85),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R Z2808 u51 51),(R (R Z7424 u21 21) u85 85),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3820⟩,⟨⟨(R u32 Z1218 32),Z5746,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2115,(R (R (R Z6765 u68 68) u75 75) u82 82),Z2115,Z2115⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7658 u21 21) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4879⟩⟩,⟨⟨⟨Z296,Z5160,Z296,Z296⟩,⟨(R u32 Z1574 32),(R Z6024 u68 68),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2334,(R (R Z7109 u21 21) u85 85),Z2334,Z2334⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u3 Z532 3),Z5370,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨Z1765,(R Z6268 u75 75),Z1765,Z1765⟩,⟨Z2645,(R Z7298 u75 75),Z2645,Z2645⟩,Z3632⟩,⟨⟨(R Z773 u75 75),Z5557,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1980,Z6568,Z1980,Z1980⟩,⟨(R Z2839 u115 115),Z7453,(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3861⟩,⟨⟨Z1316,Z5786,Z1316,Z1316⟩,⟨Z2156,(R (R Z6798 u68 68) u82 82),Z2156,Z2156⟩,⟨Z3055,(R (R Z7677 u21 21) u85 85),Z3055,Z3055⟩,Z4965⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5203,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1608 96),Z6096,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),(R Z7173 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3392⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5417,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1843,Z6326,Z1843,Z1843⟩,⟨(R Z2676 u115 115),(R (R (R Z7336 u21 21) u75 75) u85 85),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3680⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5634,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2019,Z6632,Z2019,Z2019⟩,⟨(R u113 Z2933 113),(R (R (R Z7504 u21 21) u82 82) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3879⟩,⟨⟨(R (R Z1409 u75 75) u89 89),Z5816,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2203,(R (R Z6835 u68 68) u89 89),Z2203,Z2203⟩,⟨Z3109,(R Z7715 u89 89),Z3109,Z3109⟩,Z5061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5066,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1430 32),Z5833,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2217,(R Z6849 u68 68),Z2217,Z2217⟩,⟨(R Z3130 u57 57),Z7769,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z378,Z5224,Z378,Z378⟩,⟨(R u32 Z1636 32),Z6110,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2404 48),(R Z7180 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3399⟩,⟨⟨Z651,Z5432,Z651,Z651⟩,⟨Z1850,Z6342,Z1850,Z1850⟩,⟨(R u54 (R u49 Z2682 49) 54),(R (R (R Z7342 u21 21) u75 75) u85 85),(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩,Z3706⟩,⟨⟨Z989,Z5658,Z989,Z989⟩,⟨Z2024,Z6652,Z2024,Z2024⟩,⟨Z2959,(R (R Z7513 u82 82) u89 89),Z2959,Z2959⟩,Z3884⟩⟩,⟨⟨⟨Z160,Z5104,Z160,Z160⟩,⟨Z1502,Z5867,Z1502,Z1502⟩,⟨(R u48 Z2259 48),(R (R (R Z6920 u21 21) u75 75) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u54 Z3167 54)⟩,⟨⟨Z488,Z5266,Z488,Z488⟩,⟨(R u96 Z1657 96),Z6174,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),(R (R Z7229 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3455⟩,⟨⟨Z680,Z5474,Z680,Z680⟩,⟨Z1905,(R (R Z6456 u21 21) u85 85),Z1905,Z1905⟩,⟨(R u54 Z2750 54),(R Z7373 u75 75),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3765⟩,⟨⟨Z1148,Z5721,Z1148,Z1148⟩,⟨(R u112 Z2071 112),(R (R Z6734 u68 68) u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2993,(R (R Z7644 u21 21) u85 85),Z2993,Z2993⟩,Z4763⟩⟩,⟨⟨⟨Z283,Z5142,Z283,Z283⟩,⟨(R u32 Z1535 32),(R Z5964 u68 68),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2310,(R (R Z7070 u21 21) u85 85),Z2310,Z2310⟩,Z3235⟩,⟨⟨Z508,Z5306,Z508,Z508⟩,⟨Z1752,Z6222,Z1752,Z1752⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7272,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3561⟩,⟨⟨Z739,Z5502,Z739,Z739⟩,⟨Z1937,(R Z6508 u89 89),Z1937,Z1937⟩,⟨Z2817,(R (R Z7430 u21 21) u85 85),Z2817,Z2817⟩,Z3831⟩,⟨⟨(R u96 Z1241 96),Z5752,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2130,(R (R Z6776 u68 68) u75 75),Z2130,Z2130⟩,⟨Z3035,(R (R Z7664 u21 21) u85 85),Z3035,Z3035⟩,Z4903⟩⟩,⟨⟨⟨Z308,Z5177,Z308,Z308⟩,⟨(R u32 Z1580 32),(R Z6040 u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2341,(R (R Z7115 u21 21) u85 85),Z2341,Z2341⟩,Z3318⟩,⟨⟨Z590,Z5388,Z590,Z590⟩,⟨(R Z1812 u115 115),(R Z6282 u75 75),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7305 u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3649⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5583,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1996,Z6592,Z1996,Z1996⟩,⟨(R u54 Z2853 54),Z7460,(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z3868⟩,⟨⟨(R (R Z1354 u82 82) u89 89),Z5796,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2171,(R (R (R Z6820 u21 21) u68 68) u85 85),Z2171,Z2171⟩,⟨Z3078,(R (R Z7686 u21 21) u85 85),Z3078,Z3078⟩,Z5027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5070,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1444 96),Z5846,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2232,(R Z6855 u68 68),Z2232,Z2232⟩,⟨Z3145,Z7781,Z3145,Z3145⟩⟩,⟨⟨(R Z405 u68 68),Z5242,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1645 96),Z6132,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2409 48),(R Z7186 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3433⟩,⟨⟨Z656,Z5441,Z656,Z656⟩,⟨(R Z1866 u68 68),(R (R (R Z6356 u21 21) u82 82) u85 85),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u49 Z2693 49),(R (R Z7346 u75 75) u89 89),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3719⟩,⟨⟨(R u83 Z1022 83),Z5678,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R u48 Z2032 48),Z6672,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7542 u82 82),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5120,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1515 u89 89),Z5871,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2273 112),(R (R Z6974 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R (R Z3205 u110 110) u118 118)⟩,⟨⟨Z495,Z5280,Z495,Z495⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6188 u21 21) u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2467 48),(R (R Z7234 u21 21) u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3488⟩,⟨⟨Z697,Z5478,Z697,Z697⟩,⟨Z1918,(R (R Z6468 u21 21) u85 85),Z1918,Z1918⟩,⟨(R u54 (R Z2757 u50 50) 54),(R Z7387 u75 75),(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,Z3773⟩,⟨⟨(R u83 Z1180 83),Z5730,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2084,(R Z6745 u68 68),Z2084,Z2084⟩,⟨Z2997,(R (R Z7650 u21 21) u85 85),Z2997,Z2997⟩,Z4783⟩⟩,⟨⟨⟨Z289,Z5146,Z289,Z289⟩,⟨(R u96 Z1556 96),(R Z5992 u68 68),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2314,Z7078,Z2314,Z2314⟩,Z3260⟩,⟨⟨(R u3 Z517 3),Z5312,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨Z1756,(R (R Z6240 u75 75) u82 82),Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z7287,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3614⟩,⟨⟨Z743,Z5506,Z743,Z743⟩,⟨Z1957,(R Z6532 u89 89),Z1957,Z1957⟩,⟨Z2828,(R Z7435 u89 89),Z2828,Z2828⟩,Z3849⟩,⟨⟨Z1255,Z5772,Z1255,Z1255⟩,⟨Z2135,(R (R (R Z6781 u21 21) u68 68) u85 85),Z2135,Z2135⟩,⟨(R Z3046 u115 115),(R (R Z7669 u21 21) u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4919⟩⟩,⟨⟨⟨Z335,Z5184,Z335,Z335⟩,⟨(R u96 Z1600 96),(R Z6060 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2345 u110 110),(R Z7121 u89 89),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3328⟩,⟨⟨(R Z617 u68 68),Z5408,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1818,(R Z6292 u75 75),Z1818,Z1818⟩,⟨Z2669,(R (R Z7312 u75 75) u82 82),Z2669,Z2669⟩,Z3660⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5603,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2009,Z6604,Z2009,Z2009⟩,⟨(R Z2890 u118 118),Z7465,(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3872⟩,⟨⟨(R (R Z1358 u82 82) u89 89),Z5805,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2178,(R (R (R Z6825 u21 21) u68 68) u85 85),Z2178,Z2178⟩,⟨Z3093,(R Z7702 u89 89),Z3093,Z3093⟩,Z5053⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5083,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u96 Z1452 96),Z5853,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2239 u75 75),(R Z6862 u68 68),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3154,Z7799,Z3154,Z3154⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z5258,(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R u96 Z1649 96),Z6148,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2429 112),Z7198,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3439⟩,⟨⟨Z666,Z5456,Z666,Z666⟩,⟨Z1873,(R Z6372 u82 82),Z1873,Z1873⟩,⟨(R u113 Z2724 113),(R (R Z7352 u75 75) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3756⟩,⟨⟨(R u54 Z1113 54),Z5704,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u48 Z2047 48),Z6704,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2983,(R (R (R Z7635 u21 21) u85 85) u89 89),Z2983,Z2983⟩,Z4320⟩⟩,⟨⟨⟨Z247,Z5127,Z247,Z247⟩,⟨(R u32 Z1520 32),Z5914,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2281 112),(R Z6990 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3222⟩,⟨⟨Z500,Z5288,Z500,Z500⟩,⟨(R (R Z1733 u33 33) u50 50),Z6200,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R Z7238 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3496⟩,⟨⟨(R Z720 u110 110),Z5486,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1923,(R (R Z6480 u21 21) u85 85),Z1923,Z1923⟩,⟨Z2796,(R Z7402 u82 82),Z2796,Z2796⟩,Z3800⟩,⟨⟨(R Z1198 u85 85),Z5743,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z6752 u21 21) u68 68) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3006,(R (R Z7654 u21 21) u85 85),Z3006,Z3006⟩,Z4848⟩⟩,⟨⟨⟨Z293,Z5156,Z293,Z293⟩,⟨(R u96 Z1560 96),(R Z6008 u68 68),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2319,(R Z7087 u82 82),Z2319,Z2319⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u3 Z529 3),Z5363,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨Z1761,(R Z6256 u75 75),Z1761,Z1761⟩,⟨(R u113 Z2556 113),(R (R (R Z7295 u21 21) u75 75) u85 85),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3618⟩,⟨⟨Z764,Z5540,Z764,Z764⟩,⟨(R (R Z1974 u110 110) u118 118),Z6548,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2835 u115 115),Z7445,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3858⟩,⟨⟨Z1307,Z5782,Z1307,Z1307⟩,⟨Z2144,(R (R (R (R Z6794 u21 21) u68 68) u82 82) u85 85),Z2144,Z2144⟩,⟨(R Z3051 u115 115),(R (R Z7674 u21 21) u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4936⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5189,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1605 96),Z6076,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2351 48),Z7154,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3337⟩,⟨⟨Z628,Z5414,Z628,Z628⟩,⟨Z1830,(R Z6308 u89 89),Z1830,Z1830⟩,⟨Z2673,(R (R (R Z7333 u21 21) u75 75) u85 85),Z2673,Z2673⟩,Z3666⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5621,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z2015,Z6620,Z2015,Z2015⟩,⟨(R u113 Z2924 113),Z7485,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3876⟩,⟨⟨Z1383,Z5812,Z1383,Z1383⟩,⟨(R Z2185 u110 110),(R (R Z6829 u68 68) u89 89),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3104,(R Z7708 u89 89),Z3104,Z3104⟩,Z5058⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5098,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1466,Z5863,Z1466,Z1466⟩,⟨(R u48 Z2248 48),(R Z6880 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3158,Z7814,Z3158,Z3158⟩⟩,⟨⟨Z475,Z5262,Z475,Z475⟩,⟨(R u96 Z1653 96),Z6162,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2434 112),(R Z7206 u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3449⟩,⟨⟨Z670,Z5462,Z670,Z670⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6396 u82 82),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u54 Z2743 54),(R Z7363 u75 75),(R u54 Z2743 54),(R u54 Z2743 54)⟩,Z3761⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5712,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u112 Z2061 112),(R (R Z6717 u68 68) u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2989,(R (R (R Z7640 u21 21) u85 85) u89 89),Z2989,Z2989⟩,Z4732⟩⟩,⟨⟨⟨Z276,Z5138,Z276,Z276⟩,⟨(R u32 Z1531 32),Z5950,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2303,Z7046,Z2303,Z2303⟩,Z3229⟩,⟨⟨Z504,Z5298,Z504,Z504⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6210,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2483 112),Z7263,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3553⟩,⟨⟨Z735,Z5493,Z735,Z735⟩,⟨Z1931,(R (R Z6492 u21 21) u85 85),Z1931,Z1931⟩,⟨(R Z2809 u51 51),(R (R Z7425 u21 21) u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3821⟩,⟨⟨(R u32 Z1221 32),Z5747,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2116,(R (R (R (R Z6767 u21 21) u68 68) u75 75) u85 85),Z2116,Z2116⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7659 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4888⟩⟩,⟨⟨⟨Z297,Z5161,Z297,Z297⟩,⟨(R u32 Z1575 32),(R Z6026 u68 68),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2336,(R (R Z7110 u21 21) u85 85),Z2336,Z2336⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z535 u9 9),Z5374,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u3 Z1774 3),(R Z6270 u75 75),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z2646,(R Z7299 u75 75),Z2646,Z2646⟩,Z3635⟩,⟨⟨Z774,Z5562,Z774,Z774⟩,⟨Z1989,Z6572,Z1989,Z1989⟩,⟨Z2840,Z7454,Z2840,Z2840⟩,Z3862⟩,⟨⟨Z1317,Z5787,Z1317,Z1317⟩,⟨Z2159,(R (R Z6799 u68 68) u82 82),Z2159,Z2159⟩,⟨Z3056,(R (R Z7682 u21 21) u85 85),Z3056,Z3056⟩,Z4996⟩⟩,⟨⟨⟨Z354,Z5211,Z354,Z354⟩,⟨(R u32 Z1627 32),Z6100,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2362 48),(R (R Z7174 u75 75) u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3393⟩,⟨⟨Z645,Z5423,Z645,Z645⟩,⟨Z1844,Z6328,Z1844,Z1844⟩,⟨(R Z2677 u115 115),(R (R (R Z7337 u21 21) u75 75) u85 85),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3697⟩,⟨⟨(R u83 Z967 83),Z5643,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z2020,Z6640,Z2020,Z2020⟩,⟨(R u113 Z2936 113),(R (R (R Z7508 u21 21) u82 82) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3880⟩,⟨⟨(R u32 Z1419 32),Z5819,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2204,(R (R Z6838 u68 68) u89 89),Z2204,Z2204⟩,⟨Z3115,(R Z7717 u89 89),Z3115,Z3115⟩,Z5062⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27164 ok27164)
