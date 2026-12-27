import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s18209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8117360107336654782484) (lf 57349) (lf 57349)) (lf 1564839) (lf 70926084202545) (lf 8265006123018195828766)) (node (node (lf 7822230220957885309060) (lf 7305676353091263610912) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 57729796874249) (lf 8523833403) (lf 12013600776)) (node (node (lf 35736342732825) (lf 8117459198623085019178) (lf 35736342732825) (lf 35736342732825)) (lf 9150593986187708924056) (lf 3178785) (lf 7969660047360073564168)) (node (node (lf 59926672416811) (lf 130856782774366) (lf 59926672416811) (lf 59926672416811)) (lf 9003074085041039229092) (lf 123155772080156) (lf 8707863076682223829000))) (node (node (node (lf 11074084997) (lf 8707836061681529323540) (lf 11074084997) (lf 11074084997)) (lf 12953542829) (lf 141303419363505) (lf 8412553059507934543912)) (node (node (lf 7969822190145161576584) (lf 8560181050895361425440) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 893021) (lf 115457138711704186634747966) (lf 806234503990509600)) (node (node (lf 15235113123) (lf 122057602613296) (lf 15235113123) (lf 15235113123)) (lf 70925010329693) (lf 3408183) (lf 90169080578056)) (node (node (lf 1941677) (lf 8560262142076933308496) (lf 1941677) (lf 1941677)) (lf 66527500755017) (lf 136350717116456) (lf 7674584203072756809742))) (node (node (node (lf 9740205143286557491204) (lf 8781415875692177211418) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 17114341567) (lf 958547) (lf 8486285994806401679404)) (node (node (lf 10805813403) (lf 108862657576996) (lf 10805813403) (lf 10805813403)) (lf 132506252353737) (lf 141304224686273) (lf 12013928496)) (node (node (lf 11745435815) (lf 8191345257408394657840) (lf 11745435815) (lf 11745435815)) (lf 141302345490653) (lf 3473749) (lf 7674638242969750470664)) (node (node (lf 62125695688745) (lf 8781713156148537688168) (lf 62125695688745) (lf 62125695688745)) (lf 9150666052579047833768) (lf 136352864600136) (lf 8117459183229922230286))) (node (node (node (lf 148436083138566) (lf 8191291202118238208026) (lf 148436083138566) (lf 148436083138566)) (lf 1630279) (lf 16980549845) (lf 8412724202890844700724)) (node (node (lf 1302559) (lf 9445723847825856102436) (lf 1302559) (lf 1302559)) (lf 52232775721031) (lf 3326217) (lf 1062977067421630568)) (node (node (lf 8560118005452542083208) (lf 127557308317776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141302345375905) (lf 3252619) (lf 8117459179931387346952)) (node (lf 483379) (lf 1648386740367253606) (lf 8855211858086892765208) (lf 8560009907512451268628)))) (node (node (node (node (lf 1161947396767268868) (lf 120956211920916) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 9076653869361316282518) (lf 62129722695729) (lf 9371954882630858309662)) (node (node (lf 14429708439) (lf 7969786161343779700768) (lf 14429708439) (lf 14429708439)) (lf 119310502125705) (lf 2072701) (lf 1062947927477813256)) (node (node (lf 10625756967207516225560) (lf 8707836073776157229098) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 123160135106716) (lf 3227941) (lf 7969687068957837836296)) (node (node (lf 130304007577771) (lf 140753058660456) (lf 130304007577771) (lf 130304007577771)) (lf 1892455) (lf 116558836432926) (lf 9445795890026731372552))) (node (node (node (lf 1006706695) (lf 8707854076080038838292) (lf 1006706695) (lf 1006706695)) (lf 12953428125) (lf 132507057856689) (lf 8486403086197690269736)) (node (node (lf 1270046982769180699) (lf 8781623044573571514400) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 1712271) (lf 9445881521099733975230) (lf 16577232932)) (node (node (lf 55528357437477) (lf 140749300564016) (lf 55528357437477) (lf 55528357437477)) (lf 53332690018337) (lf 3408193) (lf 8707601867903835865096)) (node (node (lf 61026184060943) (lf 8707854113463434182744) (lf 61026184060943) (lf 61026184060943)) (lf 66527500738601) (lf 109962840309806) (lf 96766553096206))) (node (node (node (lf 9740205152083657170948) (lf 108861986488346) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 12819226783) (lf 2023603) (lf 9150611975841031946284)) (node (node (lf 121506572230805) (lf 122056797306916) (lf 121506572230805) (lf 121506572230805)) (lf 1744981) (lf 3162371) (lf 16577593424)) (node (node (lf 26940786647049) (lf 8781695110963702595632) (lf 26940786647049) (lf 26940786647049)) (lf 141302345490641) (lf 3342687) (lf 8707655911099364409352)) (node (lf 62126769446953) (lf 139104396091621) (lf 138553498501216) (lf 8707836058382994440206))) (node (node (node (lf 1204243) (lf 8560280126788628873242) (lf 1204243) (lf 1204243)) (lf 1468229558448218118) (lf 991351) (lf 8855446071655795523656)) (node (node (lf 52228882915343) (lf 7674638261661448142890) (lf 52228882915343) (lf 52228882915343)) (lf 66526963769431) (lf 3260687) (lf 1112519965682810988)) (node (node (lf 32438747504683) (lf 120960775323736) (lf 32438747504683) (lf 32438747504683)) (lf 9445746397715736690848) (lf 3416479) (lf 8191291192222633558024)) (node (lf 1466515) (lf 16175194343) (lf 8855337958876459368472) (lf 7674584206371291693076)))) (node (node (node (node (lf 1335431) (lf 130851816718356) (lf 1335431) (lf 1335431)) (lf 12953526425) (lf 70926083956785) (lf 7379481348182792060968)) (node (node (lf 48929945329673) (lf 118757993938976) (lf 48929945329673) (lf 48929945329673)) (lf 128107132035209) (lf 141304224653533) (lf 806237801317482510)) (node (node (lf 8265006124671624773784) (lf 9445732858323645743146) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1826911) (lf 3244331) (lf 6272613635771236352008)) (node (node (lf 15906218155) (lf 7969930297422576746566) (lf 15906218155) (lf 15906218155)) (lf 9076870068535266394278) (lf 94569274638376) (lf 8117234003248553295886))) (node (node (node (lf 4764852231) (lf 9445732846229017837588) (lf 4764852231) (lf 4764852231)) (lf 864793395117523100) (lf 141303419314385) (lf 8412679160297501147176)) (node (node (lf 102265185861787) (lf 8707908125872637149216) (lf 102265185861787) (lf 102265185861787)) (lf 1958111) (lf 70927023841401) (lf 990890335318802468)) (node (node (lf 125905692598437) (lf 7969930285327948841008) (lf 125905692598437) (lf 125905692598437)) (lf 53332555800609) (lf 3260743) (lf 93467615510536)) (node (node (lf 7010555477762724118670) (lf 8560289170271767347292) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 108807751488355205353373736) (lf 126455514972206) (lf 118756785979406))) (node (node (node (lf 900812294652502148) (lf 122056126218266) (lf 900812294652502148) (lf 900812294652502148)) (lf 35738356162593) (lf 1728691) (lf 8486403089496225153070)) (node (node (lf 10805813397) (lf 140748495257636) (lf 10805813397) (lf 10805813397)) (lf 121510599237843) (lf 3260675) (lf 15838576691)) (node (node (lf 92919941079177) (lf 122059079008326) (lf 92919941079177) (lf 92919941079177)) (lf 141302345474265) (lf 3342697) (lf 120955406614536)) (node (lf 11216124835161333678120) (lf 131957302001836) (lf 139654083887216) (lf 84672327663636))) (node (node (node (lf 1220629) (lf 8781650062872800903194) (lf 1220629) (lf 1220629)) (lf 48933703852103) (lf 2023655) (lf 8855464099248444571744)) (node (node (lf 7010483411371519295630) (lf 108863060230186) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 123709622509721) (lf 3195157) (lf 78074452492296)) (node (node (lf 102816082665643) (lf 130856380121176) (lf 102816082665643) (lf 102816082665643)) (lf 1876069) (lf 92369177608216) (lf 8560262102494514708488)) (node (lf 93696104730989123072213014) (lf 1974385) (lf 7379472334386467536924) (lf 8781388850795878055956)))) (node (node (node (node (lf 1409359877) (lf 8191291198819703324692) (lf 1409359877) (lf 1409359877)) (lf 1531963) (lf 132507192107185) (lf 8855220874082240544808)) (node (node (lf 6789122479188201341064) (lf 129753110380576) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8560262142083443769480) (lf 16980484317) (lf 1044933529370951694)) (node (node (lf 1335331) (lf 108863462883376) (lf 1335331) (lf 1335331)) (lf 1576329145255452702) (lf 3211569) (lf 8560009900915381501960)) (node (node (lf 15906250925) (lf 8560280150977884684358) (lf 15906250925) (lf 15906250925)) (lf 1908841) (lf 123156577386536) (lf 7305631307199385174030))) (node (node (node (lf 13356032135) (lf 7969732114849716273178) (lf 13356032135) (lf 13356032135)) (lf 1135012671294636188) (lf 8892402629997261095088) (lf 9150611973642008690728)) (node (node (lf 18143888236565) (lf 7674638258362913259556) (lf 18143888236565) (lf 18143888236565)) (lf 1712209) (lf 116061638501487749844697152) (lf 1153019921904435236)) (node (node (lf 8412526040113757855906) (lf 8117540266714912718896) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 53332287299617) (lf 3211601) (lf 8707628889501600137224)) (node (node (lf 8781505959783715618958) (lf 9445777921807710224476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 132506789388457) (lf 109963242962996) (lf 129751902421006))) (node (node (node (lf 1409180) (lf 140747824168986) (lf 1409180) (lf 1409180)) (lf 141300197744801) (lf 7852564533) (lf 9150611976940543574062)) (node (node (lf 1286293) (lf 8191327236412815376420) (lf 1286293) (lf 1286293)) (lf 990910679573217428) (lf 3211529) (lf 936857586157355078)) (node (node (lf 128104984289417) (lf 140750776959046) (lf 128104984289417) (lf 128104984289417)) (lf 141302345474209) (lf 3285391) (lf 130851011411976)) (node (lf 8855301943827497320616) (lf 1957999) (lf 6346436649659320827928) (lf 6493974571253223391252))) (node (node (node (lf 117110136316053) (lf 90170691190816) (lf 117110136316053) (lf 117110136316053)) (lf 48933166964745) (lf 113643491687329514818043960) (lf 9372026978707803340900)) (node (node (lf 8191210140077751713934) (lf 122057199960106) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 136904298930329) (lf 3195163) (lf 6051198663690790535176)) (node (node (lf 102266125508770) (lf 130856648556636) (lf 102266125508770) (lf 102266125508770)) (lf 130307766132963) (lf 123155503644696) (lf 8707854069482969071624)) (node (lf 1515671) (lf 62129856946225) (lf 9371954881531346681884) (lf 8781415872393642328084))))) (node (node (node (node (node (lf 155653) (lf 108861583835156) (lf 155653) (lf 155653)) (lf 1564823) (lf 62129856716849) (lf 8265096195010743402526)) (node (node (lf 10671562903) (lf 8560054950105794822176) (lf 10671562903) (lf 10671562903)) (lf 57730333745161) (lf 17114833147) (lf 936847137911209992)) (node (node (lf 10625612834976808796184) (lf 8781541985277836836906) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1810525) (lf 3211553) (lf 8117233999950018412552)) (node (node (lf 59926403964965) (lf 140752387571806) (lf 59926403964965) (lf 59926403964965)) (lf 1062977070778040484) (lf 92369580261406) (lf 8707908112678497615880))) (node (node (node (lf 1220741) (lf 8781623037976501747732) (lf 1220741) (lf 1220741)) (lf 12550840493) (lf 132507191877809) (lf 9371783751342576058408)) (node (node (lf 7969822190145161560200) (lf 8191291205416773091360) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1712327) (lf 141304358887647) (lf 806237802793877540)) (node (node (lf 1351717) (lf 127555160834096) (lf 1351717) (lf 1351717)) (lf 53332690051105) (lf 3391803) (lf 7674584199774221926408)) (node (node (lf 1433647) (lf 8707908152260916215888) (lf 1433647) (lf 1433647)) (lf 66527500754985) (lf 139649252048936) (lf 93468018163726))) (node (node (node (lf 9740205152082650513412) (lf 96767358402586) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 12819325103) (lf 2007267) (lf 9150368781461153497132)) (node (node (lf 10805813403) (lf 114360215797796) (lf 10805813403) (lf 10805813403)) (lf 131956429430984) (lf 141303956250817) (lf 936847140595564592)) (node (node (lf 15503532199) (lf 8560280138883256778800) (lf 15503532199) (lf 15503532199)) (lf 123710025212065) (lf 3211615) (lf 7969786148149640167432)) (node (node (lf 62126769446959) (lf 9445804952201567518828) (lf 62126769446959) (lf 62126769446959)) (lf 9150666052578913616040) (lf 126458870415456) (lf 8707754993589701623822))) (node (node (node (lf 148437156880390) (lf 8117540254620284813338) (lf 148437156880390) (lf 148437156880390)) (lf 56630687899719) (lf 16443547861) (lf 9150611980239078457396)) (node (node (lf 18144022454287) (lf 9445732855025110859812) (lf 18144022454287) (lf 18144022454287)) (lf 9076798002144061571222) (lf 3162383) (lf 1071984266676387944)) (node (node (lf 8560118009301034123400) (lf 129756331606096) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8302034753247350751392) (lf 3408249) (lf 8191246156226359771144)) (node (lf 1482931) (lf 1648379043718676526) (lf 7084333434206809341976) (lf 8707583860102396117012)))) (node (node (node (node (lf 1106053) (lf 122055723565076) (lf 1106053) (lf 1106053)) (lf 8120639541) (lf 70926084186161) (lf 6420241649148895789096)) (node (node (lf 1253401) (lf 8560081971703559094304) (lf 1253401) (lf 1253401)) (lf 128106595147913) (lf 141304224768237) (lf 1071955126732570632)) (node (node (lf 10625756967207516209176) (lf 8707854088174666743850) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 138553499295900) (lf 3326245) (lf 8117261021547782684680)) (node (node (lf 11611234469) (lf 130857722298476) (lf 11611234469) (lf 11611234469)) (lf 61029942616135) (lf 123155906297886) (lf 9445804897225986129928))) (node (node (node (lf 1543577607) (lf 8781641052375011262484) (lf 1543577607) (lf 1543577607)) (lf 16980123821) (lf 141303419347153) (lf 8855337967672552390696)) (node (node (lf 1270046982634954770) (lf 8560280130087163756576) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 1827015) (lf 9445881518900173848766) (lf 891811143516471332)) (node (node (lf 55528894341157) (lf 7674737344151785357360) (lf 55528894341157) (lf 55528894341157)) (lf 70925010329681) (lf 3547567) (lf 8781388844198808289288)) (node (node (lf 61026049810447) (lf 8781641089758406606936) (lf 61026049810447) (lf 61026049810447)) (lf 57731139051561) (lf 116559910174766) (lf 7674638246268285353998))) (node (node (node (lf 900803497552822404) (lf 114359544709146) (lf 900803497552822404) (lf 900803497552822404)) (lf 17114325167) (lf 2056371) (lf 8412580084404233699374)) (node (node (lf 1286299) (lf 127554355527716) (lf 1286299) (lf 1286299)) (lf 51133264076821) (lf 3195139) (lf 14765416540)) (node (node (lf 57727649128485) (lf 114362497499206) (lf 57727649128485) (lf 57727649128485)) (lf 123710025113761) (lf 3391845) (lf 108860778528776)) (node (lf 11215908654132681343016) (lf 132507057823917) (lf 139653010145376) (lf 8560280120191559106574))) (node (node (node (lf 1812111379) (lf 8707854079378573721626) (lf 1812111379) (lf 1812111379)) (lf 1468229559387742214) (lf 1040503) (lf 8486529204579442917448)) (node (node (lf 88521357615247) (lf 7969786166841337839658) (lf 88521357615247) (lf 88521357615247)) (lf 53332287332425) (lf 3293455) (lf 1153052358504087662)) (node (node (lf 1342097980676988962) (lf 122060286967896) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 6913040483) (lf 3539327) (lf 8560226073697495678984)) (node (lf 1482805) (lf 132507192058031) (lf 8265096191712208519192) (lf 7969732111551181389844)))) (node (node (node (node (lf 1335443) (lf 8117459186528457113620) (lf 1335443) (lf 1335443)) (lf 12416524441) (lf 132507192107241) (lf 8264925063722461151272)) (node (node (lf 48930482233353) (lf 120957017227296) (lf 48930482233353) (lf 48930482233353)) (lf 972891882211819656) (lf 17249050861) (lf 12013649934)) (node (node (lf 1008911880453079196) (lf 8781695107665167712298) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 69825498701911) (lf 3309867) (lf 6493974564656153624584)) (node (node (lf 15906218155) (lf 8560226107782356140102) (lf 15906218155) (lf 15906218155)) (lf 9076843046387410583718) (lf 95668786282536) (lf 8707529813608332689422))) (node (node (node (lf 10134560903) (lf 8781713109969049321492) (lf 10134560903) (lf 10134560903)) (lf 1135012671697354924) (lf 132506789224625) (lf 8412724196293774934056)) (node (node (lf 102265051635858) (lf 7969759141945038684196) (lf 102265051635858) (lf 102265051635858)) (lf 1826959) (lf 70927023808609) (lf 999897534573559844)) (node (node (lf 125906229469349) (lf 8191291214212866113584) (lf 125906229469349) (lf 125906229469349)) (lf 70925010313297) (lf 3293511) (lf 7674611221371986198536)) (node (node (lf 8781505959783715651750) (lf 8707863122861712195676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 132506789404901) (lf 131953073193006) (lf 120955809267726))) (node (node (node (lf 11544002692) (lf 127553684439066) (lf 11544002692) (lf 11544002692)) (lf 35737953509409) (lf 9224480056518695862450) (lf 8855337970971087274030)) (node (node (lf 1319069) (lf 8117459195324550135844) (lf 1319069) (lf 1319069)) (lf 119311307530389) (lf 3318163) (lf 15839158380)) (node (node (lf 97318121808009) (lf 127556637229126) (lf 97318121808009) (lf 97318121808009)) (lf 123709890961569) (lf 3195245) (lf 122054918258696)) (node (lf 11216124835161333661736) (lf 138554573168812) (lf 6346382606463792283672) (lf 7674539170375017906196))) (node (node (node (lf 29138736029715) (lf 9445732849527552720922) (lf 29138736029715) (lf 29138736029715)) (lf 57729796874311) (lf 2023639) (lf 9372026976508780085344)) (node (node (lf 8191075032088930599054) (lf 114360618450986) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 136903762026697) (lf 3227925) (lf 7674485120582419595272)) (node (node (lf 837765199746654370) (lf 122060555403356) (lf 837765199746654370) (lf 837765199746654370)) (lf 59930430971941) (lf 95667712540696) (lf 8707836055084459556872)) (node (lf 1515699) (lf 62129856946281) (lf 7895981168451274506268) (lf 93468420816916)))) (node (node (node (node (lf 2483101701) (lf 8560226080294565445652) (lf 2483101701) (lf 2483101701)) (lf 11585104751532957909034) (lf 141303419363561) (lf 9150368779262130241576)) (node (node (lf 7969714099905612644488) (lf 130852622024736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1044953874766045320) (lf 9445872513900345131228) (lf 1062947927880466446)) (node (node (lf 2885984291) (lf 114361021104176) (lf 2885984291) (lf 2885984291)) (lf 1843297) (lf 3244337) (lf 8707583853505326350344)) (node (node (lf 15906250925) (lf 8560289158177139441734) (lf 15906250925) (lf 15906250925)) (lf 66527500755045) (lf 125355600674856) (lf 7969714093854136991758))) (node (node (node (lf 1122313) (lf 8117306067439661121562) (lf 1122313) (lf 1122313)) (lf 8523341883) (lf 9445818464107209818288) (lf 9371972902526925963304)) (node (node (lf 51129505521691) (lf 7969786163542802956324) (lf 51129505521691) (lf 51129505521691)) (lf 1513271053890756680) (lf 141304359002305) (lf 936847140192911402)) (node (node (lf 8412526037914533249156) (lf 8191327243009885143088) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 70925010214945) (lf 3244369) (lf 8781415865796572561416)) (node (node (lf 8781505959233624260750) (lf 8781713149551467921500) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 128108474212521) (lf 131954281152576) (lf 130851414065166))) (node (node (node (lf 11544002692) (lf 7674737332057157451802) (lf 11544002692) (lf 11544002692)) (lf 17248559265) (lf 16980582645) (lf 9371972905825460846638)) (node (node (lf 14832345237) (lf 8707836070477622345764) (lf 14832345237) (lf 14832345237)) (lf 1098997070630109332) (lf 3227913) (lf 1044943977214443590)) (node (node (lf 6789194545579406164104) (lf 118761215164496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141302345441489) (lf 3309935) (lf 140746616209416)) (node (lf 1080969475564880044) (lf 69826572574823) (lf 8412471985918548705304) (lf 87970862596116))) (node (node (node (lf 6641530511650192507012) (lf 7674584212968361459744) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 57729259986953) (lf 141303956185305) (lf 806222407751811080)) (node (node (lf 1318945) (lf 129753781469226) (lf 1318945) (lf 1318945)) (lf 9150593986187843240136) (lf 3244315) (lf 6493920521460625080328)) (node (node (lf 102266259726498) (lf 140752253354076) (lf 102266259726498) (lf 102266259726498)) (lf 134706081112293) (lf 131951596797976) (lf 8781641045777941495816)) (node (lf 1564851) (lf 70926084202601) (lf 8264916051025648255006) (lf 96766955749396))))) (node (node (node (node (node (lf 155655) (lf 114359142055956) (lf 155655) (lf 155655)) (lf 2023615) (lf 70926084186217) (lf 8486511167091189219358)) (node (node (lf 14429659287) (lf 96767761055776) (lf 14429659287) (lf 14429659287)) (lf 119311039013063) (lf 17114816699) (lf 1044933528968298504)) (node (node (lf 10625756950164884652056) (lf 7969930282029413957674) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 6510321693) (lf 3277089) (lf 8781316786604770230280)) (node (node (lf 59926672416805) (lf 129757942218856) (lf 59926672416805) (lf 59926672416805)) (lf 1099005867797004452) (lf 94568603549726) (lf 8781695088973470040072))) (node (node (node (lf 1351813) (lf 9445705824631253565460) (lf 1351813) (lf 1351813)) (lf 16980074669) (lf 141303419347177) (lf 8412580081105698816040)) (node (node (lf 1269787) (lf 8560262115688654241824) (lf 1269787) (lf 1269787)) (lf 1827025) (lf 9445881521099734106334) (lf 806241101328810020)) (node (node (lf 29140078338083) (lf 129754184122416) (lf 29140078338083) (lf 29140078338083)) (lf 53332690018385) (lf 3522875) (lf 7969732104954111623176)) (node (node (lf 26941189349391) (lf 8781695128555888640080) (lf 26941189349391) (lf 26941189349391)) (lf 57731273269289) (lf 125355869110316) (lf 7674611224670521081870))) (node (node (node (lf 79791760605869319544422404) (lf 7674638252865355120666) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 12819325087) (lf 2007251) (lf 8855301941074556616748)) (node (node (lf 121506840682651) (lf 118758262374436) (lf 121506840682651) (lf 121506840682651)) (lf 14430150867) (lf 9482770506746634698944) (lf 13289021510)) (node (node (lf 15503581351) (lf 8707854091473201627184) (lf 15503581351) (lf 15503581351)) (lf 123710025179345) (lf 3277151) (lf 8117360100739585015816)) (node (lf 35737416605737) (lf 1941613) (lf 131956428636256) (lf 8560226076996030562318))) (node (node (node (lf 148437157003279) (lf 8707836064980064206874) (lf 148437157003279) (lf 148437157003279)) (lf 1468229559387750471) (lf 16443547829) (lf 9371972909123995729972)) (node (node (lf 52229017165851) (lf 8781713118765142343716) (lf 52229017165851) (lf 52229017165851)) (lf 9076798001593970114710) (lf 3211535) (lf 1153049059969204328)) (node (node (lf 8560118009301034107016) (lf 130855843250256) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445746397716005191840) (lf 3187075) (lf 7969930263337716285448)) (node (lf 1532083) (lf 1648386740367253550) (lf 8264925054926368129048) (lf 8781370836397368541204)))) (node (node (node (node (lf 1204357) (lf 127553281785876) (lf 1204357) (lf 1204357)) (lf 12953526453) (lf 62129722499121) (lf 8412490009113151242280)) (node (node (lf 18143619751945) (lf 108862389141536) (lf 18143619751945) (lf 18143619751945)) (lf 128107668971721) (lf 141304224768221) (lf 1153019920025387016)) (node (node (lf 123705863938201) (lf 8781641064469639168042) (lf 123705863938201) (lf 123705863938201)) (lf 138553297895580) (lf 3162411) (lf 8191047997842755108872)) (node (node (lf 130303739125925) (lf 140753327095916) (lf 130303739125925) (lf 130303739125925)) (lf 128108608643271) (lf 126454441230366) (lf 5903624714399380570126))) (node (node (node (lf 2617319431) (lf 9445723839029763080212) (lf 2617319431) (lf 2617319431)) (lf 16980123805) (lf 141303419347121) (lf 9150485872852442087464)) (node (node (lf 1270046982769172498) (lf 8707854082677108604960) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 1958087) (lf 9408965512754617893054) (lf 936847139790258212)) (node (node (lf 88253503491431971867082756) (lf 7969885249331675054128) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 53332689952801) (lf 3162439) (lf 9445471630853560107016)) (node (node (lf 97318524510351) (lf 8707908156658962727000) (lf 97318524510351) (lf 97318524510351)) (lf 66527500509225) (lf 117659421818926) (lf 108861181181966))) (node (node (node (lf 900812293645844612) (lf 118757591285786) (lf 900812293645844612) (lf 900812293645844612)) (lf 17114325151) (lf 1859795) (lf 8855301942174068244526)) (node (node (lf 14832345243) (lf 129753378816036) (lf 14832345243) (lf 14832345243)) (lf 12544200349672429731860) (lf 3219847) (lf 16577708126)) (node (node (lf 57727112224777) (lf 118760544075846) (lf 57727112224777) (lf 57727112224777)) (lf 141302345490593) (lf 3457381) (lf 114358336749576)) (node (lf 11216124826914795126824) (lf 139104396091565) (lf 126459138850916) (lf 8707863079980758712334))) (node (node (node (lf 10403094675) (lf 9445723842328297963546) (lf 10403094675) (lf 10403094675)) (lf 1035945575462789254) (lf 2040055) (lf 9150611991234194735176)) (node (node (lf 105014166282395) (lf 8117360119431282688042) (lf 105014166282395) (lf 105014166282395)) (lf 66526963769429) (lf 3326223) (lf 5460875831733246869512)) (node (node (lf 1342104577746755618) (lf 127557845188696) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 15504023779) (lf 3309953) (lf 9445669789237164769288)) (node (lf 11363716797751741530132) (lf 17114734831) (lf 7379454319987958022172) (lf 8117306064141126238228)))) (node (node (node (node (lf 89070240841860) (lf 8781541973183208931348) (lf 89070240841860) (lf 89070240841860)) (lf 16711622825) (lf 141303419363565) (lf 8412499016312405999656)) (node (node (lf 119307280490633) (lf 122056528871456) (lf 119307280490633) (lf 119307280490633)) (lf 1044949476249747592) (lf 17249050845) (lf 16577052686)) (node (node (lf 1008911880453079192) (lf 8781713122063677227050) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 53332690001951) (lf 3326251) (lf 87970057289736)) (node (node (lf 11879686309) (lf 8117540278809540624454) (lf 11879686309) (lf 11879686309)) (lf 9076870068535266164902) (lf 105564391079976) (lf 84671925010446))) (node (node (node (lf 11208302727) (lf 87971265249306) (lf 11208302727) (lf 11208302727)) (lf 1135012671697289372) (lf 141303419117745) (lf 8486529186987256873000)) (node (node (lf 102265185853586) (lf 96768029491236) (lf 102265185853586) (lf 102265185853586)) (lf 1958031) (lf 70927023808577) (lf 1062947929356861476)) (node (node (lf 125905692565637) (lf 8560226095687728234544) (lf 125905692565637) (lf 125905692565637)) (lf 53332555735073) (lf 3342663) (lf 8117333079141820743688)) (node (node (lf 8781442908838841073806) (lf 9445732885811436437596) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 132506789404841) (lf 136351119769646) (lf 122055320911886))) (node (node (node (lf 1278084) (lf 129752707727386) (lf 1278084) (lf 1278084)) (lf 70922862469153) (lf 8121131109) (lf 9150485876150976970798)) (node (node (lf 14832378013) (lf 7969930278730879074340) (lf 14832378013) (lf 14832378013)) (lf 134705007239381) (lf 3416479) (lf 15838666860)) (node (node (lf 101716168319113) (lf 129755660517446) (lf 101716168319113) (lf 101716168319113)) (lf 141302345474257) (lf 3211631) (lf 127552476479496)) (node (lf 132504104607919) (lf 138554371768492) (lf 6420169582758764707864) (lf 7969687075554907602964))) (node (node (node (lf 83417800140907063963435012) (lf 8781713113267584204826) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 44535120453641) (lf 2039929) (lf 9150621013826612281444)) (node (node (lf 8191210140627843104910) (lf 118758665027626) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 119311307448473) (lf 3277077) (lf 8117206978352254140424)) (node (node (lf 95669055742114) (lf 127558113624156) (lf 95669055742114) (lf 95669055742114)) (lf 13134604257418583777378) (lf 109961363914776) (lf 8781623031379431981064)) (node (lf 1564857) (lf 70926084202605) (lf 8264916049926136627228) (lf 7969759133148945661972)))) (node (node (node (node (lf 2483200005) (lf 8117540251321749930004) (lf 2483200005) (lf 2483200005)) (lf 12550758555) (lf 132507192074449) (lf 9371729708147047514152)) (node (node (lf 7969822190145161576596) (lf 140748226822176) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 761937) (lf 2089087) (lf 1071955127135223822)) (node (node (lf 11476967587) (lf 118759067680816) (lf 11476967587) (lf 11476967587)) (lf 53332690051161) (lf 3309873) (lf 9445453616455050592264)) (node (node (lf 1417381) (lf 9445732873716808532038) (lf 1417381) (lf 1417381)) (lf 57731273498697) (lf 126455112319016) (lf 8560009904213916385294))) (node (node (node (lf 40134926082057) (lf 7969759136447480545306) (lf 40134926082057) (lf 40134926082057)) (lf 12953575611) (lf 9445818464106941382832) (lf 9150620980841263448104)) (node (node (lf 51129237069845) (lf 8117360116132747804708) (lf 51129237069845) (lf 51129237069845)) (lf 16174948553) (lf 141304358969585) (lf 1044933531249999914)) (node (node (lf 8412526040113556504708) (lf 8560262124484747264048) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 123710025212121) (lf 3293521) (lf 96766150443016)) (node (node (lf 1450033) (lf 9445777922907221852254) (lf 1450033) (lf 1450033)) (lf 136905372803241) (lf 125357748158536) (lf 140747018862606))) (node (node (node (lf 1171471) (lf 8191246166121964421146) (lf 1171471) (lf 1171471)) (lf 141300197695649) (lf 16712114389) (lf 9150620984139798331438)) (node (node (lf 14832345237) (lf 8781623046772594769956) (lf 14832345237) (lf 14832345237)) (lf 1098999269854716052) (lf 3260681) (lf 1044949474772582480)) (node (node (lf 8560118009301034123428) (lf 120960238452816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 123709622460577) (lf 3342703) (lf 7674737322161552801800)) (node (lf 1080969475564863656) (lf 62129856897071) (lf 6420241640352802766872) (lf 7305631310497920057364))) (node (node (node (lf 7822230220957885309074) (lf 8117306070738196004896) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 57730333810761) (lf 9445854497302812360888) (lf 806234502379896840)) (node (node (lf 35736342749213) (lf 130853293113386) (lf 35736342749213) (lf 35736342749213)) (lf 8265118743802991411352) (lf 3277083) (lf 81372987424776)) (node (node (lf 1417261) (lf 127558247841886) (lf 1417261) (lf 1417261)) (lf 130307766132901) (lf 94568469331996) (lf 9445723832432693313544)) (node (lf 1466535) (lf 62129856913457) (lf 7822203200455068467230) (lf 7674638249566820237332))))) (node (node (node (node (node (lf 286727) (lf 118757188632596) (lf 286727) (lf 286727)) (lf 1368215) (lf 62129722695761) (lf 8855446048566051340318)) (node (node (lf 10671546503) (lf 7305703374689027883040) (lf 10671546503) (lf 10671546503)) (lf 128107132035271) (lf 139654890217658) (lf 1112516660436992008)) (node (node (lf 10625756967207516225564) (lf 8560262121186212380714) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 139103322218653) (lf 3195173) (lf 84671522357256)) (node (node (lf 11879686315) (lf 130857453863016) (lf 11879686315) (lf 11879686315)) (lf 1099008067021611172) (lf 95668115193886) (lf 8781713103371979554824))) (node (node (node (lf 1105927) (lf 8191345242015231868948) (lf 1105927) (lf 1105927)) (lf 16980074653) (lf 132507057856721) (lf 8412616109902717845544)) (node (node (lf 1270031589472165906) (lf 8707836068278599090208) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 1958097) (lf 9445881521099734106302) (lf 12013830180)) (node (node (lf 29140078370853) (lf 130853695766576) (lf 29140078370853) (lf 29140078370853)) (lf 70925010329689) (lf 3350935) (lf 8117306057544056471560)) (node (node (lf 61026184060971) (lf 8191345279398627213400) (lf 61026184060971) (lf 61026184060971)) (lf 66527500738633) (lf 105564793733166) (lf 8560054940210190172174))) (node (node (node (lf 9740205152083657170950) (lf 7969786158045244817434) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 17114325179) (lf 2007219) (lf 8486529189186280128556)) (node (node (lf 10537361557) (lf 120957285662756) (lf 10537361557) (lf 10537361557)) (lf 14295916691) (lf 9482770504547611443392) (lf 13960110160)) (node (node (lf 1384489) (lf 8707908134668730171440) (lf 1384489) (lf 1384489)) (lf 141302345490649) (lf 3318163) (lf 8191147077034557440008)) (node (lf 62126769446957) (lf 13429788193594314358828) (lf 136354475212896) (lf 8117540248023215046670))) (node (node (node (lf 1215997190170861574) (lf 8191345245313766752282) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 1468220762355195910) (lf 16443416757) (lf 8855446067257749012544)) (node (node (lf 52229017165839) (lf 96768432144426) (lf 52229017165839) (lf 52229017165839)) (lf 1777753) (lf 3244303) (lf 1071986465699643500)) (node (node (lf 1400875) (lf 140751448047696) (lf 1400875) (lf 1400875)) (lf 9445746397716005126304) (lf 3219847) (lf 8117504215927661133832)) (node (lf 1466531) (lf 13503584177088541540398) (lf 8855220865286147522584) (lf 90169885884436)))) (node (node (node (node (lf 1335429) (lf 129752305074196) (lf 1335429) (lf 1335429)) (lf 12953526441) (lf 62129454063665) (lf 6641611585233067819048)) (node (node (lf 48930482233365) (lf 114359947362336) (lf 48930482233365) (lf 48930482233365)) (lf 119311039013001) (lf 16980599005) (lf 806234502782550030)) (node (node (lf 1008894837821505688) (lf 8781650071668893925418) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1135030266232471708) (lf 3195179) (lf 8781343808202534502408)) (node (node (lf 1417387) (lf 140753461313646) (lf 1417387) (lf 1417387)) (lf 9076870068535266394310) (lf 131951999451166) (lf 81373390077966))) (node (node (node (lf 4764803079) (lf 8560289130689348747284) (lf 4764803079) (lf 4764803079)) (lf 16980025501) (lf 132507057660081) (lf 8412670153098246389800)) (node (node (lf 86871888846994) (lf 8560289137286418513952) (lf 86871888846994) (lf 86871888846994)) (lf 1630351) (lf 2105473) (lf 972875936809287716)) (node (node (lf 88255274378863047984037892) (lf 8117459201921619902512) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 70925010329633) (lf 3227975) (lf 6494019600652427411464)) (node (node (lf 131403519221931) (lf 8781713147352444665944) (lf 131403519221931) (lf 131403519221931)) (lf 108807456308923179341512744) (lf 123156980039726) (lf 114358739402766))) (node (node (node (lf 900812294652502150) (lf 120956614574106) (lf 900812294652502150) (lf 900812294652502150)) (lf 1581121) (lf 1859763) (lf 8412616113201252728878)) (node (node (lf 14832345243) (lf 130852890460196) (lf 14832345243) (lf 14832345243)) (lf 12544308438262711230484) (lf 3227907) (lf 15570722920)) (node (node (lf 57727649128457) (lf 120959567364166) (lf 57727649128457) (lf 57727649128457)) (lf 123709890961617) (lf 3309929) (lf 118756383326216)) (node (lf 11216124835161333678124) (lf 138554573168868) (lf 136354743648356) (lf 8781695092272004923406))) (node (node (node (lf 14161240211) (lf 8560289133987883630618) (lf 14161240211) (lf 14161240211)) (lf 1646665) (lf 2089207) (lf 9150620998433449492552)) (node (node (lf 122606352326811) (lf 8707655929791062081578) (lf 122606352326811) (lf 122606352326811)) (lf 119311441764505) (lf 3178773) (lf 5903597689503081414664)) (node (node (lf 1342104577880973346) (lf 129756868477016) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 126459139874978) (lf 86871619387416) (lf 8191327221019652587528)) (node (lf 9002839869819446395028) (lf 1144046262788341934) (lf 6420241642551826022428) (lf 8707601874500905631764)))) (node (node (node (node (lf 1089541) (lf 7969930269934786052116) (lf 1089541) (lf 1089541)) (lf 16711622809) (lf 132507192107217) (lf 8486285992607378423848)) (node (node (lf 119307817394313) (lf 127554087092256) (lf 119307817394313) (lf 119307817394313)) (lf 1044953874296258696) (lf 16980549853) (lf 936847138313863182)) (node (node (lf 1008911880453062808) (lf 9445804915917683802154) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1576312652513853470) (lf 3178801) (lf 7305631303900850290696)) (node (node (lf 1450157) (lf 8191345269503022563398) (lf 1450157) (lf 1450157)) (lf 9076870067985174806694) (lf 109962437656616) (lf 87970459942926))) (node (node (node (lf 13355786375) (lf 90170288537626) (lf 13355786375) (lf 13355786375)) (lf 1135009372759752860) (lf 9445818464107210014896) (lf 8855464068462118993960)) (node (node (lf 1286173) (lf 7305703376888051138596) (lf 1286173) (lf 1286173)) (lf 1071978771065127054) (lf 70927023611969) (lf 1071955128611618852)) (node (node (lf 6641602578041397330052) (lf 8707800048277673082928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 70925010313249) (lf 3178833) (lf 8191120055436793167880)) (node (node (lf 8781505959783715651726) (lf 8781695135152958406748) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 132506789388489) (lf 139649654702126) (lf 127552879132686))) (node (node (node (lf 1409156) (lf 130852219371546) (lf 1409156) (lf 1409156)) (lf 11806492703664705568816) (lf 7852564565) (lf 8486529190285791756334)) (node (node (lf 14832378013) (lf 8117540260117842952228) (lf 14832378013) (lf 14832378013)) (lf 121510599237781) (lf 3178761) (lf 15973376110)) (node (node (lf 128104447385737) (lf 130855172161606) (lf 128104447385737) (lf 128104447385737)) (lf 123709890896033) (lf 3244399) (lf 129751499767816)) (node (lf 132503030833321) (lf 1135039063399366828) (lf 7822122132363240767512) (lf 8781343814799604269076))) (node (node (node (lf 83418980732527781374738436) (lf 6493992592248802672672) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 57730333745223) (lf 70926621024345) (lf 9150666049822886068324)) (node (node (lf 8191210140627843072142) (lf 120957688315946) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 123709622395033) (lf 3162395) (lf 5903624711100845686792)) (node (node (lf 102266259734699) (lf 129757136912476) (lf 102266259734699) (lf 102266259734699)) (lf 13134604255219359170596) (lf 116558433779736) (lf 8560280116893024223240)) (node (lf 1515687) (lf 62129856946257) (lf 8486276978811053899804) (lf 8117333085738890510356)))) (node (node (node (node (lf 1122437) (lf 8560262109091584475156) (lf 1122437) (lf 1122437)) (lf 16845856939) (lf 141303419363537) (lf 8412526037910170271784)) (node (node (lf 7969822186296669536392) (lf 7674737335355692335136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 893009) (lf 70927023726687) (lf 1153019920428040206)) (node (node (lf 11476983971) (lf 120958090969136) (lf 11476983971) (lf 11476983971)) (lf 53332690051153) (lf 3391797) (lf 6493992579054663139336)) (node (node (lf 15906218149) (lf 8781713137456840015942) (lf 15906218149) (lf 15906218149)) (lf 57731273498665) (lf 131952670539816) (lf 90169483231246))) (node (node (node (lf 9740061028098481635332) (lf 8117333089037425393690) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 12953575583) (lf 9445818463007429755056) (lf 7379481350381815316524)) (node (node (lf 51129505521685) (lf 8191147092427720228900) (lf 51129505521685) (lf 51129505521685)) (lf 16175079633) (lf 141304224751857) (lf 1071955129014272042)) (node (node (lf 8412526040113757855876) (lf 8707836077074692112432) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 123710025212113) (lf 3342673) (lf 7305703361494888349704)) (node (node (lf 35737416622121) (lf 8781713150650979549278) (lf 35737416622121) (lf 35737416622121)) (lf 132506789159081) (lf 126457259802696) (lf 7674737325460087685134))) (node (node (node (lf 1215997190170861574) (lf 7969930273233320935450) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 9445602264933327044768) (lf 16980549861) (lf 8855301945472603127860)) (node (node (lf 1810589) (lf 8781641061171104284708) (lf 1810589) (lf 1810589)) (lf 1761367) (lf 3293449) (lf 1062963873282097232)) (node (node (lf 8560081976655523119240) (lf 122059750096976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141302345441441) (lf 3482023) (lf 7969885227341442498568)) (node (lf 434227) (lf 69826438291503) (lf 7379472332187444281368) (lf 7674566191972782178324))) (node (node (node (lf 7822230220957683957892) (lf 93469226123296) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 48933703852041) (lf 9445854497302812229816) (lf 806241099449761800)) (node (node (lf 53328528793629) (lf 140748897910826) (lf 53328528793629) (lf 53328528793629)) (lf 9150593986187843141784) (lf 3326235) (lf 7674512142180183867400)) (node (node (lf 26941055131685) (lf 129757271130206) (lf 26941055131685) (lf 26941055131685)) (lf 1099008067021611234) (lf 95667980976156) (lf 8560289124092278980616)) (node (lf 1466519) (lf 70926084202577) (lf 8855220868584682405918) (lf 7969786154746709934100))))))
set_option maxRecDepth 524288 in
private def p18209 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12845484087810e020c0254ab5803e2a12559c49f06312ac606f8aaf832e0162337c00d00a9031606280ae8cdb0b84335c03104cd18b61af825b022d18a6017826689df023405c806b00ee13bc4e68a78873f0e7c31686290736189a1cfc39f07520e8c335439f8cde0e7c3364aad875e134c2994aab819a01624f8c02513e12a2e5458a04955301a40574aa78046036c0294a5580322952552c0d514992a8e10c80b29447288c26b4aa18232132a524c49114912a7e08d84ca8a7f13b429f49e980d627a254ec04f0a7d2a6e08d812e953307340328a97939a145a1a0c3410615274e0a6801b06e629644e9812e8acb09e42b24a1181b6284254ac4ed14b929d60498a74952706a40324a91830205aa547c1ab139d2a3627284f9014d29c60358a70848f121412384a6951709140594a898356277e4ef855e950f033402a4a858336015a4e2c1ab13892a0e073832314cd2a06017801904f615345148a5494ff06ac2af89c7139d29f60358a2094f70f8c2ad84ea94c300640148a5509ae27345304a3789f228da53cc0e30a8d29de531806494eb00a453449e98062038c26589e894e701b40594565827e00bc170856494e303940534a6f81c6029c536ca0b020928860718a21014d29ae4e3806494d3039c1948a6794ba29960828a638a0a13a2530c0e300c1297e035807694bb039c0304a5b83560192090c12106dd29660a6850e94af024c014804094ab02340204a53848606e2528c1a500c515b62b6817480e7046c0bf812d00e61322527c19f004a014a526c19b00b113ce27984fa949703a40324a4986b20c2a132c38b04c9291e07780ae948b10b4521c49107a5290628e81cc947f0b84133455f8236157a51ec3d107aa124421e4a3b8ac228e6271803e8103057c2cb407d8102003403e4a378a860c5a255c00704d10f3e24883ce8907091c24284aa86f70dec2414a35834a273a4f2c1ab13c928ce1b883d09463104c1e84a2f86fa0f42516c3170a6315142984a2b859201da514c52d09ad289e012819500a5289603580bd014d288e4e68060944309742748060943f01ac05349e989ca01824e2c9e900cd06be0c381af0adb003c029456b823605aa0d7c187035d15a61b983ae802b00dc00a456780d602ac0d1806309ca13e42658559023208640bc40ab82ea05dc08c8219099213ec055456589ae14b41334561805227822afc1ab02d51496292856a8ab301ac055454d871609a22a5c26907c6156c299454780520182295c1a907c9149e0b584a1800e019a23cc9cd00c511a6234847888d711ac25045258a56149228ac5270a29142e293850a89ff149c27f44ed8a4e13b2265c5670995141e2b385068a5f157c2a645238ad2152a290c5690a4513462a3856c8993158426444cf8ac214ba256c565095907c629081f08013134400444cb89960022264c4cf001112b6264800888df030402a41b788de06da1c1c4710705050e2388142895711bc25644a788de129a23ec46d08f911fe23784aa889311b423f439388e20e4a1cbc47113890e462388396871f11c41c742e588e60b92177c4490721021617780848a8b15642a2455b8a8e156a50ec49f07c9286e01980350411286600c80910081138606a8051803e0152027c52709c1002e027800b00a106be0d78174827f00bc50c4139827e003c09c44f789ee1594280810689f3159c27c43c387860f041b683969433024c13c8040942f024c0204a1589ee01dc2b284ee94270b142294a11867a0b5c1844a0f829e143a278c093008d136e2b384f08093158426d80478092000402344f38ac213ca506c103141713dc2b2850094130a040a7804280b700940c5805a940f022c01f411d8316047212cc25902290b760c582dc8a0b1564282450d8a1a159428b4a0580da02ba27ec0d500a90e460fe844f072109762ac84fc84b3096412e8208940707a40f380148a3b151c28e4a01801a016a1c3c46f048e0e1a4ffc0610082138e271856509ad27f60fc81f501f10d0e1a1830a93f7158426d45538ace154a22dc46d08b512f617f82fd097a27e622e89f7877a27da078c1f903ea03c24fbc46d042a11f228fc0e9014d13d6101825e89ab14bc2b084e68953018400280a6894b03a441a41df89aa147c0ef448386f2114a232c2d108a5110e11f825e83db05040dd41df83be07b21f5c46f0906129207ac3cb027501fe16b807e81e703cc10180f4872b0d3c1844387890a12a21c1c14507d60e5210dc46503df078c0f741e183c2086a0dbc483094d06d60da8201036d047608e817485c7156427a408588e6021416282e281470e0c22183868137028c0fc809a93eb07d410081608143118c1bf409f8142027c068c0d10a9f008c02a44d389a6153a4f9c19f05bb009402b42d98046036c02a420f841e084c08a416585b2111416e414382860e520afc15f03ee0592287c27b13b51336266850f02d527c60ca805693df038c4f6c03100c127ae00d814d0085144e269851293d3271c0b549e78ace143a4f2c02900c5278e01889e18352018a4efc063138f271c28749dd830e015a4edc02f008527660d3816a88b7116c23f49d7801e27560c98056809b0564026452d8aca14b24e9c5070ace13624e8c08d0209273e0188062939b159427149cb8aca13da4e4c4f9138f159c27245098ac214224e2c145072d) (ReplayFast.packedGroup 6 0xb44bb898d015610ec407807901d20ac44bf407980561ee403c85468157037c1f0892507e201640c782a7054a23ec4c5897f034a127c593407980320f84492802d12ee037c23488cd029201e401587b90052139c4fd803f01160244055896f049e0d4c08b40ab8032139c4fd83e1124a00ac3dc8029005a25dc06f8469119a052401f84eb0a3a00b44bb808b012225bc0558b0102fa063c22a88fa815701e4016897706a601d44c680df07c20fc44b1843b0616273429b84e90a8a13ac2688489056225fc195831709720aec16f847504de0bfa03cc075131a00b44bb83e1124a00ac3dc889901c6095416c880f011a02e40818a630a8d01d6016897701be00ac3dc849500ea2264071854709d2141403c82d9101d01e60718019011a02e42778ab9020901d60168977092a00ac3dc80df07c224941f8825b068625fc074854709ca13ac27c851d05b2203c03580ad04322b6c0be819d031e233447d814900bf06940e6402d80561ee401682f500561ee41f089250052006403580bd00be018c52881a311f6063c055405f80f2226402f825b07c2249401587b9005a00a418f807501c203a4045897f069a044203ac0bd00d6006427284e709b613e44fd80750ab200fc0f58219029208c40ce88cc80bf00ac3dc802d00be02f417ac54f101d017e4c68079113200ac3dc802d00be03a44bf82f513ba0d2c2c042f586660a944b1405f80f222641f0892500561ee418f802d00520bd402f431f89ca13e451280d1101d0bd60d181a511f60af60c7856c80f30f84492802b0f7200b407180bb00f2263419b825514ee041c0d181a50a0623ec27c818f015208640bb4079817600ac3dc80e30052151c51084eb00d61474407802313ba0f84492802b0f72107c029898b03522caa016c029016e034c06c889914fa203a015c02b01be0bd2015c02b11320bd403c83e109fa0d4c1ab82d9004a203c01682bc805711a417a805902fa01e458683e1124a23340a4831b07e21b5436882b900560c7c13a832512a911a6012805488b302fc4e8445587c224941f881d3039e053c0d38985083a262a1bac9dd12ed01e603c82fb804a067402b407987c200b417a82d9101e0aa415e807916290af649288cd029200ec4b7809115e615d415e859680f3233400d83e1124a05240168b0d05ce00bc01d82750b2e010c0af83bd0772135c1cc83b50b8216f429685bf08aa0dac314837505be148c17f82fb0ac6084c2348079041616e218fc96300760c6c1a88af315e20c7a192c2ad08750c7e01d896f15e613c217ac9770552277215ec213013e081c0ad402d919a09bc01682bd12c6094c3dc8b1b06360cb418f832b064a22644bb898d12de0354184830b05ea130408b425387c2249400d81490052288c02184d7139a14b42b0898b056225fc18a866b055a2552128c0b9143d07c615787b8805b0f8401d8ae7005a23320efc0d900a500b6137801b07c224940a483f10b320b044b182bb0a7627ec0218029005e2c543dc402b8036052415d85390a7a14ec283851d13f6074c021804704a60944003802b005a0234096812f03e211640ef4b2982922ca2595c3e1124a0fc40be819d039a05244664b2982fe133608d81cd099a1462593cb1900c52c96155897e964700340594b218046015a585c2cb0b550f861f08963032e2c2a58fc0df16052abe05b8aae963b280405741ad830e06b204ac09500152c6e159897e93bb0a744b143e193ba1d5c211898b086a2634219898507e20a8c4aa827b071609a4299855b07c22c4e24f8b12963313ac2ad83e4962f14cc2ad83e094b3006c52c4b15855e25524eec433130a108c4c58b0f07e20aa43dc801f13ba27c458488fb119a05f40d5855f0abb0f8c28ac5150ab92c3e1c58b0e96270a944bf40618a9213b40304b1181a60162587c2a312a92c36154896296170a7402c80df12ed02a607180a89613007c02b4b0789d2151418c450f805e09ec2878a290a992c16066805096070a744bb4b0185b2203c02b8ae3003e2264046875694ef038c53b810695ff039c5114afd803e277257dc40f057528c610e8176822b0d7404b811486fb0df40cf8a30835b06b402b800f02e92a560d08058945b19b40188a950a69099e13c802f05c228b41334af9803e063c02b4269805e09a2220c33904fe024c57582ba859f124c1eb42cd859e11041664af7819a0c2257ac2a305cb0a941724af392de1d5c13f896295e32a7415d4aef88220aea576c08d02152bae54e8046947f00bc51f4ae9811e15da573c3bf02bd2b96074854695c7035402c407d81ba01f2570c24d08fd2b7e3cf87b906e61eda56ec0df00a5288e0148a23008501fe0f181e900fd2b6e06b823495b309fc13c894a83df253413a895a80f301e40f74ad784f2254a347c68f005219f256ac29f0da52b4e24a830e8c6f052c31b4ad1924203a43d44467882a0f4a0f7c46703dd2b3e1b98626959b00c40334acb95961d3413d894a959709cc140874a957b09f455e4ac992be03a43d7473f806200a439f4ac78036264601480428ebf1d7c4c8827704f61d924c8c75f13220a0c3ae475f84e60a0413e875e826b04d40514ac586e61a9a561c1cf152e273a560ca4b157f272428f4abd84e6253255dc01f00952ae61648ab786360c3a548c03104d112860c081a5039e146428b89e7139a)) (q (ReplayFast.packedGroup 6 0x2d0e140827f12d928ae0348a2a8a5f0a7c44c44fb9686008c54282d90aa213ea1bbc52f06ed0f764f3852d0a7615ac36a83dd05752c5e1c584d507f6127c58b41df8046077a5a1c4fb16862ac45a3c29d11252d0e4f884fb035a2ac45a18b470c922d2614e8750968f2d1c14e8808968f09d4017801914aa136414e88c711ee046c265806b109e25dc5a2c0cb15292d0e14f84fb93e213ec46144d5805e135218cc0e5063215b2374c33b07fe0aea27dcb430c92258c447874d005e006c0d6819b11e6016402b811b00462014065884b00d6132427d856d0dd100260358008955b006c0a6850e84d30e2c1f9827b029a0dcc556826896870aa45a142f5832e0bd25a1cab116830a844ae4349869217aa573c2a11011155e15088c68aab0594165857689570b2c2eb416b87c615542ab89e7099e12ac0b5455d8aba15b24dac2a11315154614f8b028a1725741508962875f0ebc28585508b870abc4a54307860e0f4a1e6c3cd0615099613982648abb2b9c27fc4ff0a9114c62ae856a84cb0b842e1853104c91ba6159895e8dcf15ac1c5855c8c1b0dcc3064649803e065c02b41df832e077a323c02116710c6627c854306311836323860d07461922104c6e70dd20822247c495019d0c7e247831e866b0cd44da40dd85ae03720fbc20703ee027259fc28d058506ee0fb81f503750b3e0cc82ce872b0b5c1ca4b3d867e0c2259dc42907a12ace0748ab287ab12641ea42f981ce27b210bc21705f202721f7c38907dd11c61a482c288db11c423683c09673078c0f38136966f10d45864095851e0252548c9cf07ba2a42262c3550989116e0a68a9a8893116c224845d06192cb61468b2c966b0c6c1614b3381060262343c1e503ce05ea025c011001e012a01bc03704d90e361c681208d0b1a1c342820896630d5c18549ff805227fa4eec28d13b92cbe08b80830225119621a836186c20b0a16ac2d508c92cb62188b0d86b60b0a067c0cf06152b4e1948b0c81bb03745694b2b829e143a4d2c3f908122692085c2550215299e197825502110d7e2058a66868f106c23d834681d703ac2374077812202f403b40eb801a03ac06080ae84b30d7c12c44bb897606da594c46d05fd08461088098941b0394506856c963f024c04688168ba316ec2e8847f848211fa1f7c1a307dd2c6e011818f03bd2ae60128ab894e7031c5394b158406081c0d9413b83c6079c09d4ab9833a077a263c0df00a1128e1c58ab8868f128c1a384c69627078c0f38447089e0dfc09d41558822299a0a8c15502a20822587c21902dd2c361708ae69293060c2b54407880e0fdc4a449c18806103c4e04b0186720aea15ec0df05792bb612a832f020d2856046856d017201ac50a4ae781ca0c5a56dc18f043a032c591805295b303340584ad786a20c2a55cc1a707c529f60cc826a94ef078c0f28236936b0cb419d89b48687126406b834294e3020c04e4a2181762882537c0bb14dd0f860d583e08a570fe4295404d85220132054c0bb015107be56c81ee94d70a0c56b44ef803213ba2acc0bd0ab102b64e480ac895b12b426b804294cf09540e74a5f89321b4250fc3f907c528161908ab293bb0d7416149d188560f4a004c2e3001127160648a048dab09d413446d1819e0c32337c1a100ad19ae002850309b601da2e1c32905c20c5a2e0c3390b7f023c08245bd830e014a2dcc19300a516660148a5c8adb02e453845638172297a292c1490052006c28f804280c3039c19180608a47008c029451f89ae273452844d584f61532268c11b138913060738a6688eb06a423a446b847612040f0852508d5090e12181b08497092c23f43e7817629da1f0ca6b0abd0e0e24a830a862710b415fc49307a509ae24c83d2823b0a14161402b80560f8449283f1054e0aa415282a3057e262c3dc897f12aa06a44f1803109d6139c2ad84cf023a10c44c28b0f07ce09ac18985af0706170a08ec02b05521ee4151895500620f8449282a7131606a408e44b993c600c426a854c80c3018418b449789da152223ac0e90a3e2724566445580ca2a5c0e7402b8056258a21dc0df08d10d3606680528697157c47d402b80561d5c58f80508667046c4ec431f892e114a08ec98d07e22c4c593402d819e00b2023c091008d03be19b825515d900b610e80b080570f84492802b0f7200a4016885501de226418f85170a3627344fd8063023a23340a4801b007e02344078325818e153a18fc02d10aa00ac3dc83e1124a0c7c0d181a511f6063c518431f805a215459582f58196016212dc025033a032c02940478506011a08ec1a3034a047447d40ef805a21541f0892500561ee41f880c101de015402c802502fa23340a482a71316094e2b081a900f103be01587b900520f8449283f112c6096c077806314a2068c47d811d119a052400d825315e2010a077c25b01de25fc4b1802d10aa03041f889cd0a6e0a7415d897706360cac18584951319096e4b1802d10aa03041f0803b15e609d44aa829d12ee0d4c18582ad092a10ea118c0c1022319bc05740ef805a215407780c1016200ac3dc83e1124a0fc410e88fb034a2ca423488cc8207009427e4075854e262a016c02b0f7200a41f0892507e200b44bb80df08d223340a480750046014c0be818f11f602ae0d28a5100f32a5c0e6407580ea0f8401587b90052) (ReplayFast.packedGroup 6 0xe644a486b4804f0fc400a8b5302a60b940e7813b05461a4c1c8839903fa07ec0dc83c50362007c1d0802716261aaa1d0c38b0b6106c61e2839903fa07ec0dc8949078a0e64227844707021adc0a583730c2904ee17281cf0732054c0fe81fb002a06e45a9844b088e07cc09d83a10d3619ec2158687029e129c23e869f03ae18740d8861b058212cc30943a185ca073c0a981fd03f600540dc83a1029e1a1c0eb8592874304ec17281cf073207f40fd801503722d4c225844703e61a2c34481a90856129c23e868d073706c416085af0b6a12cc2db413b85ca073c1cc8015078a054c0fe81fb0372113c223839b06fe04ea1cdc399002a0fc433e869307360dcc35b868f01e90e6e00a8693078a0e64223844f070219f430a839183521b5a172cb53002a07f422782a30721073e0a98b53002a0fc40fe81fb03e607fc17281cf08621b8c34c8685035200a403c83a10cf9073e34981fb002a07f40dc81cf0d0e1a420e7c2e50d02054c0fe81fb002a06e45a983f10d9e109c1cd81cf039a052436b856109d6156c1d086b90d6a0954150852b0d421ac425b83570b5d0e86012819d16710e6e01484790a2d0b960fe81fb002a06e40f381e50d9e05ec5a982a30d8a00540eb81fb16a60a440fe81b9054611440ff85a90b62098c17285ac87270ccc28984eb13c5075e34886c0836306c40eb863f0caa0f2c1cd864e83af0e741d08643079619620d8c6510c8219741e583a70cad054e00a86d716a60a8c1f886c1028e1a4c362803101eb06a403c4015889e111c0fe81f30b96005407a83c50832105c20a81e9032a1a0c4f981630d8611f435d86dd0cfa1ab415683930db2296426c850708b60dc42ce40f58da603d42118b5281eb00542e580f503e607f40b1844f088e054c17d83810d4a19fc0abc3730b35054e0f981fd02c60bec22784470cfa0e04562859a81eb172c367401581ea005421186c0802b03d434b86df053e03d434b86df089e172c0fe80150726111c0f986c30dba10840a9847d07021ab41b985cd0b4a173c0eb83a30b3903d600a85cb07e229a402e8a9702ae065436e86d90b9203d40188078804f01e40138a0282af1b7c227844706fe055c0d886cf029616820d8c1bd03e607f40ae805d03f616442cd818f158a06c432386bc952f29a402e81bd089e172c0fe80150726111c0fd81f3082e107c584847d06fe055c0ae818f03622a5c2c9859d034a1af254bc0150d562a5c37086bd0b8e232a54bc14b0d4d29a615a8692946f273c54b835e9293008458946978832065436140f5832a079c0f1814702961ab401080f5026d168614f86ac8b3b16842ce839b0b3511ae31c86330c7612cc2354683832a1a0c20b86888cfb2d2c0fe81fb03e607fc342814b0cf904ee012813a8b97104c20e86df053e107436345c983ce07940d1817b0d2e069435d45c7834a252451a44b18b8e172425885ca8ceb10cc59f4623885e0f4a1d2cacb074905a631181690c3918f600f8adc875b224c196895c87572a2c4b043a58eaa254c13a8960873f0e7c1d2839d07560e9c31e43a5875a0e841d28638875b18d41d6867487ef0f0449383f712350f0620683f912c901de00c82cb00ed0c7623d83c085bf03a418e8a36806f0b7c1c480368cd7039c534866b0b7d0e160738a928143028422682da86db0db41c2411d885604725a1c01b007d29ae53588bd16861c9a535ca6b128605243bb4a6b829605343a2445b8036116a4b6c96d14d61d521dac0d907692dc610081f502b52dbe0d289eb94a205fc4f54a3785c228dc512455f8306157a291c42713b90b1e16380b2876b06842914143876a050a256c02f04ea12b24edc01b0292276a5a5c1491687053c4654a6d81ca29b2545cb431695269620689a4938310344e04407881a101a50ac01914290cce0bf8332885b01b454541e184760782167c42d059d1b7e0ca86de8acf02f42b34b6d811a2a0a5b5c561035229ea5b4c4d309bd2d9e03580bd158128fe13c8a3e96cb09dc25c456b834a15aa5b1c08d16b929b62b6832d017202345364043803605240214ac782922b1a5b0c185025d1a761fe869c86c30a44218836095a32b444214b5f858a2bd203cc07900c5072e0d281cb14a116fe19485be950702fc5414b5d81ce27fa5adc279005e28fc514ca29143127260748a25139227b2570c32f093e162c57085ca81930b5c1a780c90611170607285c1141615b25acc27114592d5e2488ad6938f0304028416f938e05ba5aac1a115b9119e0d0849308cd14fe00f866e8943095425044818a7e0aea0f0c48103c1288624884668b3f203c165896e800700a40718a21000627fa085c337021516561a883828387167c2ca81c30b252d4e0ca86c696a3126c11949eb938e15aa4ecc0d3149d19fe0a6814b0cfd1b6e0698a948d7f0a044f5469d93b2069c286c50d03991a4634e81a703521a42355c6db02961aaa0e5ca9703951a7634e81a50d7d2b560148a5082af007c227844703ce078c0ce813d026e055c1bf4949938e25222e0c0b90b8129de0f381e502f11b2e13a8a548c8f06942c941e983ce07940c98178832b07a456a4153832a054a00ac01f002907a614e8a770d95054e0a98646802b079c0f480148a9f03642a74b4f8342014a5a6c06b144129de06f8499034229da50bc27f142d2d2e3a7827d0ea9))) (q (q (ReplayFast.packedGroup 6 0xc5620f84d913ce135c13a831511360b94199879710fe064c15988950656075444e431584ea14b431489cd0562225418a8547056a1e5a180c89d14420f3c0be819306e22a6c43f42ff93e621e2111c30101060bfa0e7c1a7029205fc0e7408388c6284a03dc0db154e01b6036802314e602bc21680f70106088c03d4423923a247c16587fa88430c440738ae0870f0fe45b54247848e0ac41c3441f84ea276a20bc14b0e41101e3c2814b0e550fde14e897887d7063c0bc43df81be16521e4c29d11ed0f0e199887e877b0a744b943b9853a247a030c2e100c10ea614e894e86df0a7c3ab4359853a25d20b8c1710369018601880608627229c046882085fb032c5a740f181e229c2169c2a10f050b4614e88d2858b0b1449a89a513450b164e08407128d096620183f71249093612681a9034e1e92126c7ab035623a2120c14116e206e211ec0d706b108ce0cc83128427090425d40738a1201ca107c46d0785081605c8a0c84032b9c40741fb910a210c05c87fa83f30a7446341b7849a06da076c0ed03f200840d588e683f31e8c0d387a883930e2c2a5415d83de1d2c3a782710e9905464e6852d1521050e08d8149095904ce0fc84f4826306ac5664115951603e63a6828312b503b649380210f75030e12783f10392070a050c4630141025e01780910089022615282a312a1021e0738a9880970a8448f4021834a06a447e4015851e025c1ae838300160b0c00a8021041e07ec50d8aba80430d7414782c3012e002c154808904260bfc11e83bd0986119408b82a50042012c0ae8201018603e2025c089040a0a3c04b800b06ba084c16182ff077a08f42328021054a130c08b82a3083e050c25f82fd08ba12f400a804b07060aa40a8811501da121c043836f08a60b4416980b704b1021e147835d012e0b0c00a800b0112084c17f83bd047a1194010838302a2045426184bf026604c41194021840e0084043420586ba0a3c16180970016022411e842b005502260448205088a2bd2010c02102b9096612c82a1109d096612c82a1129d09661508973123e20244bc87b3048b01ac23a4205812e0d74122828f0586081426180d3022d0816147835d0112025c102424581120d7414782c3012e002c4fb820596be0c020fdc35d058608040fd82050406096411e8af5088a0b144fb8300847b0bf44fc82fe822b08f41228114870711cc594435986b20e0a1d3c41307a50e8e21382c28743127c2d1431f86160c24168831e873728a426a43918932125421b438188320f4a10ac1f903ea03da109c213042a0bfa1bfc18f15b90d1606f82ef831e01620f1c17f03c50b960a4801b02e508fe11f80f684bf066c029407780d601da12bc43313b908ee0c2820b8292058a095c0c70255082607480ad15c907fe55f8ae483fb2b94074806b1519075e0eb899083e700c42b341e787fa053c12941e58716078e0d3853083c3064c0ba416b8716069c0b541d789c6018a0eac4251485073e28683328363064c58441738052264427189e082d3068c0bd416387f2094a0a9c41914f904f61f583d28277037c09cc499061504de06f8a948257008c2dc412980d629ba093c19b07a1009e24f8318802b049c3608027002a05f40958a77032a04a40bf86bd084e1aea094c12b032a04a401388cb084e1ab2095c129002a04ac0c286a68257009c093801502fa112c22381fb03e607940f186df0dc210c402c80df01a6126c12f8232825327cc094812b002a05f40f381e3026e0ee4012813c826f00540be81e703c6009409b412b824e00540be81fd03e6058c09c4129802a05f458440278732009c0948015024e05f40fe81f31612058c09c86a68253009c0958129002a05f453b89f30d4504ae09389f30d4904a60138129073207cc223842b08fa07ec2258417094e049c00a817d14ee07f40d981e51612058c4f986b70d7219f40d381690c36127c23b84b30d661abc1a28612825306540a94027824e00540be8a77032a009c361817f0d75009e09d86db073207cc09d842b03f6112c20b84a7024e00540be8a7703fa06cc177812302ba07940f1825f04660f2401382a903ad009e0f18027025204ac307413b8056049c00a81850d8104e6227844703c60dfc09c412793e21a9c0d88b53086a10bc219801502fa112c22381e703ca078c0c181270d7a05cc55881d516a1049e5a98433002a05f44f881b1027610bc223844f070207f40f98b0902c210d423e81fb0896108c25382ef03c60e7c16081cf029a049c34686650cc212cc33141cf802a06c40c18b53086605f44f8813b085e111c227838103fa07cc5848161086a11f40fd844b0846129c17781bd03ca078c31c86210c3e18d431d8633041611ac0f0823b07be12cc29086150a52075412b862483632d4c217802a804f07cc223847d0c2a192c32c865b0cae12d41d186e4802b009c0cb8b09032a009c00a84330d8d00560138015089e111c0fe81f305de1b1c367842f086a27c41bf86d308fa058435381970c19054e4f986ac804f2d4c154802682772b1436740278d8207f40fd801503722d4c225844703e607fc17281cf07321a4c1c880270276082421584a708fa0e6c375413b804e00545a9815305ca073c09d82a30d260e440fe81fb03721b141cc844703e60e2c30b8641029606c421583cb08fa195c1d4865c8363) (ReplayFast.packedGroup 6 0x25dc19d83d505622ad44b98b491012105e046801916b90f56018891f05620f544b943dd90562ab41ee43b9828603041dc8a4d0aa10ee620b814301820ee422885510b72003c0f081a3139e139c4fd8ac703f1114614e88c70a4a23da20bc143138e2d220a1c29f02850ce600f83008287050c55884848287050c492841708a2129c19d81430ff61cf454083390562249a253c451094e098407d89f10085129e22880fb04c2010c0a189f31249114613082ff0286121455886db12490cf60c98ae282870a7c0a141e5873206f414a815f0679050e242843b03ca050c01d82b9037a0984021814f0732107e0af845083cb07943838855082f007c5aa848483cb12140a181e508761234130804307320bfc05c81bd05722d5406f801f052a057c20b85ec83cb107c0a181e5067627cc40741e586761bf400f878f03ca275440741e5961205f41308043081e0cec3f982b50fce0794408441f8286098417f89ef01c6139427c825104c2050c17f8485083e116e21d8042883f00c419d84b907aa2044158880a82870a7c0a186db10a9050e2428103083e01ac24284e10db613f400b8757119a050c1a288fa883f121406a833b083e293c407441f8676203c242845b15c6138419d8193056a1f9c3f986fd083e13644f383331021116e19d878f094e0cec407848501aa138419d85b90326003c0ba81a308b6273a253c48509c20cec3f98a3508b7139c4fd845a8937290426f4485853e0a7419d8809109e098424282ff09361d4400f866f12ed126e5368a6112e60acc3d94487853e007c2358976890b0a7c14e847d8db625da23cc72106e61d5a236c01f08d7034c5a7445d803a2a7a22dc7e7083e1bf2228c2950b2d0f764148ab50e0508be195822e87ab297419689cd0a6e2bea12fc0db0046097c39e43cf81b6008c2dc873086770b6419d437b8182291a19ec597029e105a19dc3b50aa10c560518ace85f30a743d94271853e1ee212cc29f1249091e2018411131d054622e8706824b01bc02140b184b61c3a037c9f30aa1015e0c883d480870494021829f0562054417f805704b2065417c8b5912fa25fc23e841316b21b34138801b012604fc4ff84d701c2038c18a8851019a02c40578247090a01bc1bd83ce85f300c44b5896f05f2139c4fd833b08f21d3a19dc41f0d962474403819b154d09664628b591191015e158815105fe015c19e83dd08a20cec12c43dd856a1ed219ec2b50f61054614f815086731fec4218a6d1241054617f815105b204dc4078031056225fc17c84e509ce13e44fd856d0d962154582875682a3054419c833b856a11e4378415182a2054c19c415180ae0b640a88339856a1ee20a8c02f04ea0bfc15882b50f6a1e3c3d4832d14da08bc3ca87bd019a2d5a02bc2b50f3d010e14f812505fe010c19c898b00ae2ac44668151124a100c4f184e5139a279c29b833308d624243b98293831e18f20a8c01b052625ba02bc031119a05443ab801f067a249457e833b00ad0cf64f184e513ce0ccc15dc37f11f50546018827505ca006c49283dd101e298452a808d09b2135c4fd89ff09b6054429d80e1057603fc42a833d16ba25fa19ec0cd067a2bdc51580ae87bb008c06d8aa70b7a0cee0be8a8911f50ce609b8124852709d452b8a9d08b5010e17f81370676121c02182598f7225bc3ab82d9160a0acc40788550b8225fa021c7b905fe0ae412c817d131613ec0c7801b005e09d41498339142e010c26c84d713f60f744774293921211b449f425984ea00ec17f82b9154e026c27d898b12de00ac1498259012617a2243c13711990cee09b82b9119a0cec3dc84fb090e12362638756890f063c243433b826e233417f87b916121d5c13a802f091a06b44c5892500860cec1ef898c891b0ae427d84878572262c49288fb04b2073a23ec75308f3007c5aa4475834e0ccc28a8a1c8087010c2018af0845f08bc021446d8806073a09dc33d02750496092855088d709c4580446380622dba22ecadb0e61116e13a845c824b0a740928ab508b5117619c813f08a60aea22dc12505fe116c4638751003609d415a87b3076a2024158808d16ba25ca22dc2ff057213ec4bc87510f6609d422d86e9046625ea22dc02f0a6e14ec4e689fb151e27bc52a88f7109e04ac404445382a2135a228c01b0ac911060a484408897064c1e84125889604941ac422f953a2bba092c2ff08a20a7415a801f123e231c3d983b51012007420981a108ce2d3c1d3897b019608bc116841104aa213c322865f024a27a2228c29d0ea2247c46382750036052415882b512e62bfc3d9444b86b214fc225444f8a72279c4bc891f118e0ccc0d888f688970bfc14e891f118e25e43a8840304ea107c0e789fb11ee14ec0c986e912f6124c21283d2831306241e94447830a1332222c1ab0dcd0bfe5a384c705fd0b5656b848d05aa0c22216c14b0ad10bfe17f8714870327cc44c42ff853e0bfa180c19715b90bfe5a3842d11320c0417f888d03360e0444b8aad11350e0624c8380885b2d1c44c82ff07df066c214826a862b00bc4e6852d00c60fbc36a430185fe27c443c42ff8a5e221417f888d083e1364283814900362d1c18a83f108061044180889a862b22345a382ff083e27ec29d8149024609d401d82b905760c5414a815f112e18ac556889b0562105444a832b1139)) (q (ReplayFast.packedGroup 6 0x230c00d83df12b615942e140c385b2081c4478407100a139406184f901ed081e20680c3040d090e14f8242841723043d6820b12ad090e1ba823d12cd081e079822f0b1d056e263837481ef15b442540c3950e009454380cd001a016405980af042a03dc103815b068a088412180c281ef03dc11f8b710492030a1bac3750aa22d02207c0b9158110265b3883487ab10241ea44078e9a1ebc2cc888e87ff02443f143f782960dcc5b04205811a08120f2c1e500ed011e0a7849b008d0f960d28446824b1d7c3b5812513250f561b9863682db138c50c406993ce046c22e806902d90ef60478b1f0ec90ea610a8a70833306644bf40dd86a203720ccc29f12bd04e615b8139077a257a09cc13907aa0ea4032891b04aa259420084af093e174209cca7d0db612bc1b383d5075201940cc832f095e246c4b2840104aa127c09c419983321b6c257836707aa0cbc1d4806512ca257424f83b5027a201405f83190bf2032c42543d587521b6c44743a9856e1b6c257836707520cac2e243a980ca0ffc1fb43a780860ea2125c24b06650d4e0da85b2868306a40148b26827319cc23f866681af035c1a98138849714541f241778906092c0bb42f981d22acc24b806683872b940e0c497156506fe02189188187070c0df80c3038106fe2dd81bf0b650b461fe84a284eb2d2c203416b830205aa092c2750249020e2398082812f09e404b411d86b604720b5c3f902d509f60328a3c812f006404b410d821a002a0e0c1c10b4d08e614e894a80cb27cc032423785fe227a11ac451129508be11787b5112a038c428422f84c21e5c072879484370be4494406580ca09f2106c21b0471075e11b8235041a086a0a9c02903ad019616883d500c9020650080c480cb0ab404088c1055a0b440328081074a1d2c0a9846705620ad44a889190f5a08bc4ac4335811a00a454142d1855a113a117c029045d014e01180c700a509f604082ad1295071e01486be80cb0ad40324155881e09f458040878a06140427c89cd0951019615682d101021eb404088c1003e2d54043846d056201940c983a70826007c2dc8ab505fe020448c846706fa0d9c19a80f3045a0d0430385fb038e1802032c08108da0bfc55a891911e206940bf806505622542032c0e700ca13ac28e815508ce25621a0c0e301ce2172043c2d1010e020400f837f0751021e04382d18102252a043cab508da020417f8087003e2d5420c4087810e007c5aa841e810f021c00f8b5505a1021e00f8b55068210540bf82b112322544207814b034a021a228cabd12a5113e04083a8883f0a744cc4419853a1f0220ac29d12010d0614e892e80bf05fc02f4081856a010c3d78031010210641588ab5008629f41da833b068225721eec06b0411020609b83b501010f5620982b686fb007c17e406980d22a8a15bc1a104d501ce00d807284e3064c135426181ce1292092c27904f62682039c14914a2147c03984e68103010c4ae812500860adc48d826100860204158895f1392212a040c08104c20df4021827107aa2b6c47943d5803a00c40218a510a3e139c3a6814900e701cc01f42b7824a0204021837d003e275415b891a8687095419b810684e3010c461426180862012092c043056a1eba040c08100862572040c3b5010204940218261156a0e941388960868320143a6888f16da257a138c2710677034c5264271808609c4402874d111e230c00e814d15fe0ac44af42718062010c012827081030204021891a852b0a542f8408193e606f402182610102007c4f9812513aa010c15bc8f308c6230a138c46b04e2223a139c3a5083d09c61da82fd100a2d344254265834a05fc03c41e589e62892040c295074a02040a1c74d169624d40a688b8824b0ad402182a70f5d01be0c88a308087010c558806e80870494139806f04c2050c037843b024a09d4130827300860a7c36d87568287138422d412580de050c582827103ca01bc0a180cd067609841328a4f024a03ac17f80430ff61cf45408926824b04940f287a884e3079409282b50f51099612c81e580de050c582806f02860334234827100de050c06682b904c2079415b82ff00860e640af8343087a12445ab830b06820c6c57d853b13f60bf40068017015e283c07087590e9e09943a94343857209841cc8295081e18ac0a58b4b0e410ade03782b904c203ac1a182b683cb050c15c826107aa03ac0f2804284e30ad41ee812500de050c0668a4f04e10f760378143160a0ad4092833b05620f743c787b10f6a2d6c37843dd828601bc1ea82b1024a03345ab86f10f3e00bc3de822f0f690f560928270877329741968480824b01bc09b812485f30cac490412580de050c582812500de050c0668468824b0a7c4928757028623342928adb11f501be037826105f209d41398125053a121c3a842f985f20a741dc814305721ecc07584fa85f30a7448f814307720a7417c87b307ba03ac14f8977056a0acc13082ff089e0f544b943dd84c2050c1dc829d03f20be43d980eb05fe0e640af8a6b053e25dc48f82b90732098414a840f0c561d4452c8aad13f625e429d82b1082a0cd457d42f98772050c130812501d60be21eac32d15f50ee619d826107720bfc092829f053a25dc1ea8451156a231c1ee897915021d42228c91f097225e21eac2610772049414f82ff053a) (ReplayFast.packedGroup 6 0x18ac10dc3f307fa24da103c1bd03a904d6012813515be0d140da80ed0c2907f6012815f026a11e430a8345036907c60da824d0c2107b60ee81ed03b501164f88809118e1ecc4b4875112f60074141809100520fec23b804508f907be008895c810b057c1f887fb0f52248c39e891d116a00ac014809106e6053402286330bb60ba417686310c5e0a9404241d78022223a0eacab10397004448d41c3802225820e0c01111e506fe00884e10e9905562708ae301aa0d5c14b83cd058502d62178307058501160a68373008a2da41d8405f8022259a01bc94b0023004429f80368087038407189c5106d00de14e829f016a0a7c0df80110572114444c804312aa090c02f896f05560a24157897f0f7200dc103405f853e010c4aa81f1053a0a7c15c8011037e114444c88cd00862554121897700be261414582ad131600dc592405f853e06fc00882b908a2226402189550486007c0aa814b0a7a147402f82ba837f0a7414f8011124a007c18089768367141c1fb419592ae00c43dd416783ea06ca01bc32d00220e1407381a909d613a42ad854507c600dc18b413b829606fa06bc953078a23040af8314815b2ae43f04011853e0042040c3bf0bb1004602180110e96004402189550086004415c806512ae004405689f30102010c4a9814f057206f413940ad815a0044040804301ae27cc46040d78806010c15c8149039e23c40c98aa703aa200c4ac80d703de04ec4a88ae305fe29b4555884881af010c553880315c60bfc0468aeb0dd102b61d3801180221d5c1578011032a27cc04082b900ca1d64378872105561d4c06b8755029602b40df8730815b020439080d7037a0ae403287590352059c0c983cf04fa1bf406f849902a2075c52580e900d6086405640d781020ae40328759080606a40e0873102fe092c1f0849f01ce1d6c06b87148383020415c80650eb206a40b3819303aa1d6c19581c102a106fe08d817f0d3906560088b488107053c0414175889e06a40d2891282df05bc04980910fc905be411808d1151004600889f3053a02d621d897680af0ed43ed40118022020415c82af00ae23ec46687b90a4a06940bf81490052147c57981cb00f22a2405a824f082205bc4c583471319015e04081bd0572019407680570f3e233c01480630806139c4fd81751696232c07a8a0902fa2c84189417580ae0ae403288cf0102100c0de82ab03fa10941a940d781aa292202bc08100ae06f415c806501da1eec47e802913d5015e0408149037a0ae403280ed0806073c3d1802900c60b9412984e704fe05f44fd88f516422d0c3f9808d10fe035c1e440118022063c56d8b0315c60dfc44c885506a22c92008c195055e27cc09b801100ad020e00c817280af020415c8193164201940ba81be802327cc04081bd0572064c59080650022070c06f826b0932015c0eb83b3076e0de410f826d01060c320fec2470f3e232446781f991a2127c1a041c383262c841558adb0cde003c0bc8219053a25cc3d9880907ba213a0dfc31303f2052414e87b302e625e20bac28106b10446066811082df06f415c83f10822030a080c1010ae500e60d58a5b023605ba008c193002200e40bc8a5302e904260cb8b1081030204084873c8103042415c808100ca0962040c109037e0abc084829d123e06fc14f8925010227cc45a4081853e249404083f1056d020614f8925055624843d48029124e020447380ed13ca2c9c273849f13f60adc49486bf084a248a040c921003624943d480290326070c4918281029a0ee4511888501c22b4406a8080838724940c9892103aa24a410d81c31556210a084c10905720b3c0fe420d819a289a0fec109053a1d441068753053e1d5c12f86fd053e1d5c0cd81fd15561c1a0fec759053e1d5c0cd81fd0e2a0cb418c849f148a1d6a167c06506dd0836084804305561d2a0fecaa506dd076607183e082130ae4084806503b20a7c22341d9855a042209ccaa908b901a60c1806882130a740848ab1083d0426157829d0212110420f82b900860a7c4aa8459100604e41f783a482732a9417f808d0032010c53089ff109203840fe4109853a2ac414f82b90f6625dc014819b0db6224c22d83251012006404682ab12e60eb42cc80e716ba130427384e9050202dc4fd850512ea293c01f810908522b6c0a3824f027207644bd81bb09260834167445b8db6224c42782ab12e629b41da880883fb03340fe445980460c021ffc0e314ca29e2189c01b00321f9a124c2610a8d0876189809307fd07b64fa81ec83fb066c58e41c783062a2208fc0bd03f902d63dc81c7130901be0c8806f043a05e4009811f0372092405a441b895e106c16a40a781d201ac55984ff014d1146270843e889f1e9c0d387ce839306a401881c8887f007c3378551003e19bc28541c18382292a21ec43f00ca10f2223c04312a90d4e07683528883010c3d6441f8086253a20cc0d300a110563d580e91089104e29a84ed15990b5606182d5124910365058458880f0dfc47342d58186066614f891a818706641ba80c3131a258c06f823d11320b5442a805506a3008c00f880f14da1d5a16ac9630086255421d88cd07be25bc1218b0508821d5a121c403040f0ab44c540f7811a03da061c29f0185056e1a882d481ef024c40340c383320dd40ad82430186259c3a6888f0876)))) (q (q (q (ReplayFast.packedGroup 6 0x15ba08bc6fd011e15bc07380e30e19025e04b82d9019a03ec1ec809b0022045c5438059001a02cc0b88573068a093208bc0cd06022b6c00680af0166038410c80a10072070204bc2d9002209f40628097048613bc05c811585d60ffa008c2b70022097a089c093011e1be2087c339052602840e081cb030a171c1f0803701ce0aac14040f781ce086a01ac43b006901ee152807a812f09f41218a61018900d655880350f6e1ec4263815f0f3e1ea40a582d901f6026c2b880418126023c37640359562131c01a88cb00821dc449e8029029208ec00d8561135a139427389e713f60ccc01f8907011a064c553881e8083248c0208754806b00d404b88c5123a052c09d874f11ea00a400d85610326139c55389fb01ee00fa04bc8c5123a025c4b74035821a043c0898b65006a0a8c3a541138e7a024c00d8aad05062d7448c82ab1241043e45a8721006b024c5a58561050600d2086c15f02860a6c2cb80f5822a0eaa05ac0e7070a298c2df40ad86aa123a042c4950109025e0a583fd030a025c00080f4812f052c0d483fd030a06ca024c3f303061112020c0290ac2024c00d8149147100d602484e6802700d44498013006a07bc02087b305f625a446380970546247c4a7875104f20b9204bc0d100a20a8c4e380b7054a02b415289c705460d844b9894f0062247c427809712f502b649c881d132a269c1228862812f06a419382f88083004c01a81ef12d201043a880d110120a8c152894f16b625ca020c43300a20a440ac810d058500d60098041006a0a8c0eb405590f21c5411d8898806b00d402a8796810b10c42624055810a22440268054810b075c15282d900a22c1405b8835111a22143ed82451129015616c804f910a1f6c0928714806b075c15283d9009e002c01a404d911a09e438a4033833602d402c400b88660b0c0ef801f02b20134019800a809f0a941488035911a22440ef87db112a2d6c38a4033806a00cc10b820e8083010427080d5010a0d5c152805515c600345988225016608ac0274085821e09fc270815d154a02140e581a90ac213ac2ad80d514920aac02f82130501021606a8a4f154a1384056808514920aac0d48135012e0a2a087c4e115e609fc0df8ab10396027e11d804588760282020c4e1008a1b6c020404f8226027c08b404195c605f406a82a5054611a40688ab100821bc43d4879f0292043c3c987cd0f86013c3e4410f82920f643c787b504161ec4027c04f147d0106571817d01aa015400b846901a20d5c0f881a9049600a42b082e509ce27ec020808b021e045c070824f08aa0fe446d81250fdd092e0f881a901aa0a945718055001a0a8c1ab82b90e961d3c3a987070cda03a420941f181aa0a945588ae302fa015400682a308d20d5c39f88b503e2092c15cc0b3044a033a125c8e715a213420f8c18f15c50116068827f037e0354234804503a9027e59789fd013d01161728045024a055204bc401093e092c19e81f0809f14d402780968427100450e41b786ae2cc40db82130225004600883bc828700440a1424d8022093215bc011163d0a7e0088ac8853b004442f4299802224c214bc01111450a2e0088768851300444b142818022257a13fc0110f5d09f6008880484e700444ad426d80221b22135c0111031097e00886fe84b300443ef42538022205a123c01112c9090e008884a843f00443e9421b80222182103c01110b507f6008890483e30044399416d80221d720aac01111a9054e0088766826b00443b640f980221d92056c0110e81028600888c2810b00443914047802221ea022c0110fd1004e0238893008e25d4023801308321d4414189688027011c009841912ea0a8c0688045010a1d8440987c1010624ba042c08509721e443e380f90de90216400893901f21d12022c0d1052e119402240478026011c04284c7112e1c541418890810b0a8c263808511421e74452871901421f840ef888b05ca02b446540a196b60a9445740858142077c04240a1898e04d405089f110f222345568714826b1e643cd878d01f21bba050c0a10e2e1f740418886814312e4444871301f21f62042c885111a12e43cb404780260f641ab80d109c203542348ab102be011c13782c305460c24185815512da0284230843705b612fc226838f073d011e06a846909c2011c46580850f6e0b943aa40859562248a023cab1010a0ff406a846909c2057c571817d09fa003c06883d902a6079c0a787b10f1e011c0d180ed03c204d20a9c3d90de21c840d4814b027607f40c98730810b2ac427e801701aa11a427080d106ae0a8c0aa8297014602141614125805205b42b040f9805e0e6a009c01112ba075c068801109c2081c009893510361f144d0876b0ac200a427389fb07562862009c43b00221ebc00884e101f2004a062c0110e99004e00884e1040e050c06a812503e206fc009817305ca00643f4401380221ff449882ab0122006449989ff02a6038420a81a3049a031400981e083e30044270814302be0a6c10f41b381ea073400381b30a31049600883d9053204940f88a4f00b610e40da824d0ca6086c16241f18022057c0a181f104861bcc3df87c5155a1e82121c0110286057c12189350ed60b9446542438022087c12185b9002e143c0b9892a83e300441ec81f0848700443a084b90eb9087e00883d90872) (ReplayFast.packedGroup 6 0x12e02581a9021e03e4001800901220f6402e8129011e02d409f82a3161205f409289770276253c1fc829103b22b0c12a897a827f023c1ec81250ea102d604781a901f2000c004809107b2017409f8051016e049405a8972827f1d4408a8752825303e4100404b8006002439e8925098e0024025410f800603140878289003e04a45aa81ee8253043c14480f904fa023c00180c5066204a41be8242824b0b9c18182cb02ca16ac04e8576821f0a840f78003018a10ec0874115859602fc0478a830002023c335409d83ee06e410181f5013903e61da80f8821703cc2c340f9800603e406c875681f32ae4150800304261d4406cc0d900a103de16c81528127038c07b404f81b60142026c2a10e91000e01d8009012204fc0018093009a013a049c0930122000c038805681270244001805d05ce083c009400381f2042c2b0812509ce27ec52b801702e2045400183b5042d000e0498003076a0bf43e8411582e2045408541e5876a1f9a0b8c0f9021604940f281711572085e21d880882e3079407c810b024a04fc049803b01220b9c1988ab90136203c1fc817083cb088c085c00905ce0174085891f036710ec021410b81f2024c014803b0012024417383030006085c421810b00a608740cf88b48217026c21181e481f304fc13c810b01f2293c05b8a75011103e608580f9022b024c09a803b01220b9c10988c7066206cc41b80cb076a026c3f38165017e12aa085c22702162ae421d846904b6202405b8115109d042e11380f90ac213a42828093027e00ec04882e706060cc40d98ab901360594234825b016e1f4453a810b059621441a48858844f03e4111c093026a23341098556843b0f6402e8053025605f407689df11cd03e607c813e842f0024492821701260cc40d9825b1085085e004804b04270b9c02e8303008504fe048813f03ad083e150889884170b641ba41fd854207ba09fc0930076002404881cb026a028421d8ab9027d03e6004827901f10136151804c83b310c42384187854a1d4a0b9c2a512e504fe0f782e70136155413e413987320b9c13b823480ef0a9444a400993e205cc0cd81390012024c01d809105ce01dc0ef842f00b2026c189857b016e29d4044827908a604fa03bc1390012024c01d809105ce076418183310366090c192809b02ca09f416580bf0196175a004c173027200a4048805d05ce004c0c38a85001e27c40ef83130336016443c87db03fa21fc08d80cb106a002403b41fd885e06260c481f1844e05e20c3c09103ad05ce09c803b01220b9c4f881df013605cc10e81870606167c0f2c1650aed061e02e82e7008625da0b9c2a1027205cc17381df13e200a402e8043118e071c47b818700b202dc404811515b6213a0ecc05d05ce010c0f741b381760ffa0b8c57b0aea0b042bc413983be27c404882e702720c0c324809b02ca1c5437e82cb15d1002e151800a8273024402e82e7008607bc3a883d9156a0a8c57e894f11ee231c4bb804912ea002e148800a81231b6c048409780ba0b9c0094091812e03ec02e82e702e2034400981b30eae25fc40780910272215423780c1004a01644668135032e24920b9c05d05ce05ca0b8c1b303b2271c02e82e701f6004c0688097054625fc407885505be255204bc2a503ca05c40f883b513b2031413e8097014107c60f2833b0395079615281d9851206ce02e82e701f605ce150801282e30a94228415d956a05461508288818f12bc0a8406d818e01b20acc0650835030e0de80c282ab0e0c111415187b2108209dc97516ca253a09cc0e903c9045e3ab847907e619c2089c0e1138a098207fc451018903f6130829681f30a8c48c4097812204d2042cb4b02e501ee15380648023004c07d8043098e0044042807b1562231456d80970e9e158409a84e5011a03e204bc0cd0ffe1d0c4758029035603f2042c4c7006a025c0118aa702fa231405283b506fe021411d886503b22422042c70901c60212052c1df1239025e008809701be2ac405287010ffe08ec2b0882109ca109c13880f993ce0ccc3fa40a581fe03e40d4870900d602e456080a481ff1d0c423806b017213bc0ff82c9167a24ea07cc08d02690296152876e812f20e43f5872500d613bc05c81ff0592236406f8b3c8023029414e82d9019a03e40aa8011026a0a641808adb001a07f404b80ae814b03e40718a7909ca0b6427c825104a5025e07080388087004c07d84c7012e010c03d8097156203ec04d8113014a00a404981350ff62b6c1ec80cd11ce03b407ec03900c6038409c84e4814b025c55880fb0136044c1ec80ff15b606d40d480cd014a1bf40a8808f02fe00e42ee85d501c203f456c82210bc503fe06683d90df6023c56d872f035606d42ea803901ce03fc09d8746807303341f0803902fa0864591834c8227044c45a87e7024a09e415188c08227044c1ec871f15b606d408b413b867e179208bc1a90ae5010e01a84c7012e045c0118aa703be05f4021813b012604d40ac80e307c2101a0acc1df108504ee01a84c7012e045c0118043154e05f41bf808501c61c1a042c3e10e61010e553817d03be1c8445a81a90ac2010c27583b50a3a156c46683f906be14ac22a88d1093a093c0424117812e03ec04d8116826b006c0148149147504560498a61022a13ba08bc0fb054a03cc08b8093045e)) (q (ReplayFast.packedGroup 6 0x8065a6824280cf2c6403340c1854a03020b8c85710a6210c42489f104d220da060c0d104fa05bc10081cb01fe05c400c84e509f2279c0a889d901420ccc0e081930182090c03582030ab103060608a0106f5080e10c820313b20282101c9e7005205bc19981c103262a840bc4201867605420fbc2a502dd04e6004813883eb0f64042826f05860e4418541d980121d62013c32f004d06fe004889a8373000c44841b3851e2cda0c6c1a907fa063204ec09d14c629720d7c2ab043506364e7838b14f505c60b78561039505be004824682cb00244bc4157884e28ba0a9c00312dd050e004898a827f0024493413b831a28ba09cc00312e104a619080a6823f00243c340f9817e03e208cc0c5014200dc0a4802f1685045636d8150822302840e781c0811f039c0478598821f000c3ff893b1112105c3a1410d866e095407184f7144903f6065805081f302ec10f402d80062132004c2a7005a0022032c065051102be00a845081571c5413d8896805b00b4068807b054e02ac0168289015e02d60e5828900ea075c14080e7039607f4011837f01ba0704250805e81570a9c05540af942207f2055c02d051211640fe402d80f600b2047c323160d00b601682a7051100b6158802d016901a60518156805b01a401682a7050100b6153802d038603f405780290076023c0e58075029e02ac0e0810d03de2b6c07c410d8396070c5a9826d01aa016c050815f01460f5421e815b07d2048207ec0af005a0a9c00c80290502075c0e1808d0b320cd427284e703de13e44fd856d007e090c0a6814f014208340e5402d805a02d6153827c805b00b4034c003054e09ca016c069015e02d401681fc81f3047c121402d850200640148ab1039600b4121806b15ca082427280f90432132c0e0811907d500b60e580fd0a8e2b54070802d038103f60e580f101f313944f381810ad60112078cadb038101a605782a700520a040eb8599066a13940f784f90ada090c034828103960564061805e80d303340d78a27038201a405040c3811a039c2cc8a6314cd02be05782a7018902f605e8091106902d620e89dc815f0ab415380af006e0a2400f81fd03960a2405a85c7008902d61bf81c0815f023c144409d81ce2bb2049c09301f9025e15087568087000c3a7400984e6000e00486db0086000c004824701a220444c580970eb20a8c152895716b6260204bc0430006002427082a112f1010e03d82a700860a22048c0d305dd010e15382b1008501d61f8840b05a9010e04880750086023c0ac805d0502090c14f805f064e099c1568036812307f456d80750086023c0ac80290876072c0e080a100be05242058264811f2ac40fe407583fa0b9c021803b01ea0a6c558843b0146057c0a1862703860dcc050404383fa06fc004c0030012226c153804280c30bd441a404383ae002604880b50122002403a82a3000603e442b8957130227b424b8ad28043117c1b6400980420ed4048800305ce010c04d800900c2043c4084061812201d415280030122010c0108009011e018404b827912ad025e00180cd149e025a047c091054601d2021c091160a01d415182a50086023a048c07b0041023e001897880c3000c3ac40218a9e0082021c003130201844ab40218042030c048804300060434047882b10661f5c19880e30176021c082800916120a8c57c819d102a1fe42e387f0811f000c0488021011e043c010810d0122010c0de82e700ba026c078809d15f2000c1738165015e16242d580e3034a2102086c0c3054a0432087c2e702ca02bc2bb410d80420244021800305ce2b6c065825b00a2002404d810d10560a84419410d837a01740da8003021a02fc08a85d5034a243a086c77b121a237c0148072815f0b2c4bc402185b2030c152802105ce037c028809b00060244004805d01e603e42b7402181860a9406180ad01be010c0de805d004204cc11f8ad9015e08840068adc8043010c00180910186037c028800915b602b4173809b037a01740da80030042178c12a898e81f3038c07388708187000c1238091854e0dd416c8090815706040554091854e09f415880c3054e017414081ef01ce0242061c2a705120ac417380f90136023c02181bd00ba043c06180cd150e04441f68059001a0854140810d02b2017c059832906d2112411284b0821f017404980f30add030e061840b0af503e615382b1021e007c1568043037a0b9c140803702720ca417081c30aba0564121836901f1043e153810e824b00dc0e0805f034a28da087c2b1055a0a04516803681f303341a680cf15ee118411282c705b5010e001804301f2249a086c469021903e61538043039502d6152807480872ac4021409793021d641898b5c80eb000c123404380ea07bc001804280eb000c1508075051102461738363066209f40b2808f059617ac1d4860280870a9c4bc400985ce05bc04787048007010c04b810f06060b9c0b2809107b2002402e8003036a010c05a81a916161f6a001c003036203e2087c3b501f1000e021800301221c5207cc0430122083a05ac04300120244442406d80a60a94036404b836a15fa021c2e700ba012c05a830313e6010a05ac00301f2043c025812502520a9405a41298dfa0a8c5848803033e064c3f383930fe504960258003001214fc39e404b85ce017402583030365) (ReplayFast.packedGroup 6 0x134031805701ce06a4188800901f601740288af9036a032c085406380e6239c0028063161205f402e802d001201cc0da804d01ce0c8c02b81ab0b5e0d6c4948a050a8615244f384ed0a4d01ce57c80638a9e013439e83350ff5015e02b800900c61d6455a89b480c70014152805703be018a02bc13f00ae00241da89b480af015c023806280db002440840638012013440883351301015e0048759000a00b4031835b00ba00240de8057036a0134152828f161a10ac03681a50b5e0c8c039406d800a018c016828f161a10ac02b800905422452031c05d001206f402b81b5009a001403682a3054a014405b808500c6240a042c051009a2c241148009034a169c12a853f0542270a036c05d001206f402b81b5009a1e2c39d833704aa0a840d2811f07ce06841da870f01621c14065872b017e05fc2f740638062245c04e890e80af015c150804d00122be408f878b076a2b6c382870f017e043202bc2a1000a2be4049811e805b04e402b86490542018c016804d00ae077c00188210b3e13bc3b940638606013407d8057000a0f6417d805d0a7e2a14526819b085e003c0c4842f04660f441e9822d03b607740dd814102c20eec15283650585015e026802d00060a8402b8063127e1d0c0148b4d076a1ffa031c003000a0bec026802d0176038c0438343152613944f384f904a2018c1da87eb104a0ccc04987f480c700b402680e31526139427c825113ce0a8417d800311b620841998b1b1211015e016804d01c60a8400180571526139427c82510a7e153c4104057961205f4026802d0542038c17d8003117624fc1f081b111d500b602b8003005a211c02680fb000a0174036802d00ae000c03180850e85018e02b800305f600b445d8063000a2c240d882a302fa23ac53f892c810b01340018057005a1ffc0028335054a24ea016c2f50059018e150815280af000c04280570542219202bc08500c62b6c02b408580c6000c042809711ea06f41ec815c812f1c240d8883c810b018c042804d037a0f640018135011a025c1da87d4812f000c02e83b500de1fd2042c2fb009a00140018839116604ac0d887eb054a1c9419a88d880c70bec00280030546253423188c480c306a41fc85fe80af000c1508908809b0a84026800312de1b6c0dc804d800a03e402b82a3009a018436d80630542255426a853509da1584084892480c71b6c0314073854226fa031c0091369018636d8096809b001402b80c101f20184026877f0a460a843c0404d8542013400280630a46277459683f10f120bec04887290e7211d408f40638db61e0a026c0630db60132031c00504ae1b6c169406180ae018436d82a1000a261412b892480c3015c1508061035206f4002835d0012017404880d3036a15fc18285ae80c300a400282a301a20304004806300c21b6c419807301222452031c0d1004a27cc2378833133e26fc4e4887480c3239429188ca80af0a8444c8063111a0214030888500ae06fc00282a5150a003c44b889509aa14d427680ab159a0bd413040ab834606ac0f0887e810b03e438a4061870221e402b81bf01f20014030826f05ca021438c406180c203e402b81bd02be06fc0d480ab0ac213944f38333017a22c444183b515b610243f040bd837e03e402b81bd02be0184055856109ca279c19981490036002400281e7165605f444c80bd00c6220205ec093062205dc1d0889c815706fc0d4805701f20024002805d0e361c6405583b501262b6c37b871d106a02f409440ab82960ff40de8711036a078c0bf86190c22182c1ce83cb0c29018607c80610e2902161fe826f050a072438b4061912a06fc02b801b010a03e405582ab1119015e1078005051a06fc07c82a5084e015c0ab81ab165a0b0c18d88850e2a2254014889d05f201820abc00510fe01de213819313ae0f4c0f8805880af06fc0ab805701f201dc27289e7078621e202bc057037a00240aec05d00dd01de0d48005139e1584151871680af06fc0d4883500ee2d9c02b407780ee00120abc20f000a04560cf815681f30a840028b09002a068444c40938856064415f406385460012023c2a5000b045402381d702da018c0ae800480c709f406283350501011e0a8800500462a12002c151076a0a840b781cb03520014031809304b220d40238b67052d024e03181cb018209f4140816f03522d9c1214063800a0a840e5806305122b6c4ec816f012613942b080fe8127279c0e0820d02dd018e5a28898800b0a840028b4505110016150804701f605bc0e581a90012017407c809301e62a4c27284f902f2203c10f826b158200142c38063036905e6150804701f6024c128824280972b6c065804a82db0a84023c2890406011a054c379167500ee01d827d0396023408c404782de27cc0e083b504fa064c1da8adb0152011c1888179006206bc071825104ba13a454982ab12322ad40b641af835e081a0bccadb0401011e060804704b220d4155801d03e608da054c0c103ae00a4031cadb0326275c0f081790346086403184e509f202a412142038182080c10482ab0472075c018801f05fa0ed41218b4d04f9083619980a0841303140b781ab0052018c4f984e513ce028419981ca840700241238ab5018a0ed406081d704fa06ac014806309ca279c10182fd04b6032c00680a10166046c58742038052))) (q (q (ReplayFast.packedGroup 6 0x1242ad89fb143e0e2402b8029003202345b1823b007e09bc0a3814f00da01dc039886304b6235a03bc8cb04b621a2036c86d04b6238202cc00502c9015e02b802b001600143a283850352139402489e70e16096c56d87270abe1cd202bc04b0056002c0028b0905462be407e819d00ae139427c89e70ada20ec2af883e80af039c0028385125e04c4476404b800a07bc001827300ae012c0b781d7039600841ef805e80af015c19c80c480af00ac014804b0016075c2cc84e509f205bc2b68243019a289c05081c701e1012e025804d83aa011a025c04702de03fc04f800a809301ac207402b809a00ac02687fb04fa012c02487e6809b0134025806d0876002c11d87e680a710ec008404d8096131c37e40498006201c1a7800b0012204433a82a3101a200c02482690fe62bf437e404b800a2022015c9f10ff5002e00581370055002e00580050ea214fc015400b8012015c029804d00b2001440480630016006c015804b149a10bc05b802c80c7001448f4057876a00aa029c04d00b2166427289e700a600ac025800b000a04d40108333011a0ed402b405980a60134015804b0016001402c8135011a0a941da882680b3012c152805300b20134015804b000a25040ef8a4d085e0b0c41380b7063602341ff82f510cd016602c804b001600141468285054a26c4556899680b30014001896880af1fdc049882c80a700144bc404d800a00ac36d88928057002c002804d001200ac4a289bb00a61de409a856109ca279c199890b00ae02444564057811a2c6c4144053800a00ac0a980091376012c0058b09054a00540be89b3115a039c1f08af9121500ae02582a3091a255402689250056021c0a1402b82a6012c1a7828d005501360058123000a000c02e804d1352002400889ae809b012c152810912fe077c002804d115a20a432487790b32139427c856d05ea21aa026c04b009a0a3c3ab81df009a09bc44c800b00362d8c407404d80960d3c015c02b05850086010838480970a2409b8047800a07ba005c2fb001500f6002805d006b00d4009403381b60e52010c4eb0ab610040d48a1c8017002c15280a08017028400588cd000a231c00488cf0012005c0108033007a21dc45f871f0546148c06a88b71196292458b8928807b00840198009002e0d3c16c82a3007a232c39083131656230201ec28d074500ce2708878804314fc46481e50012005c1a788b50e420e1406184e511a213e4248856d019e20da00bc0050006017446b801111b9002e002800300ba002c46b801100122372005c8cd000a002c55886db10f9002e46480fb0016293405b8a85002e10bc0cd8ab50012001402e80e7005a1cac393834f148a00cc06686230e5a04f414680f3024e00841978052805b00a45b1808d04de2cd4260400b885e077c0028a7d0fd9001601e81df13e2002c3f382a10016001401e89f1009a00b419a82a5119100b64f88721156a2332005c005054a0a84005804712fd002e023803d03be013400583350542203a005c04d0646011c002803d13e2015c016800b06b610d40d98b2d0146045c3aa400b80961d6c0268047007a015c00480fb000a0a8c0058afd131223fc4c6804912b1012e02680e7008e00f402b8a050a86279c150875716122bf40be834a808f001401e819b0c46011c002803d150a003c526819b001201740f8804a80a7181c30483db0c09012e2178a4d03362ad44f8822d03d9011e002802d007a10bc1518a4d03360a9402b8009009a03ec02e828d165a0b0c05483d30636011c07382f501e608b40ed83970096023c2c783db0b19012e01e8a4d016e2ad40ef80570e0e1d6c05386fc808f001401e82a5156a1d4c0268029000a00f415281df10162d3417a8850807b015c002804b00b2021402382a50a7e014c2b084e513ce00f408a8063066623e2031c005054a012c464403d808e0014016803d08f602141ad805900ae109c29f8053054a0a34025819303d2112c09d89d106f2122c0aa808b026a232201ec085000a011c03b805900ae0174002804d005a00240d48085008e109c29f80530ac213ac28e82a5051a012c0da83b500c61004329825501f6025c09981d1007a08442f34063810a013402b804b00b2001415283b50a7e014c2b084e513ce00a4488883106662d3403140978c9a10044c140538096061c0024047810a015c02c804b005a001404b89e309d6139c2ad84cf008e014c21580b10156135416880930e6d02ae023804b12f9014e023805900ae013404b89e309d214140d4804b015626f419b825508020f9c561886f02fa014c584882f0efe02fc07740ab80b2015c0c68097800a0a9404b804b000a0a8c4cd4097810a00b40028047012e047405540b1851e2c32055c04b12a1025e023805700b20ff40d4804d0096025c2b0814f09d614740e882551305025e023808500ae01640d4804d00960024002805d05461d8c4ce8b0900a206c412a8229036a169a042c005054a0212043c56109ce133c26a8984810b0a84025897e80e710c418e406390e6096c4714059808e2484025c04d01ce0c8c1888057005a002407d800500ba018c0d48a9309d21414039804b06b616bc2c581b515b603ca025c0fb0a9e0bec02581b50482063c56d805901e602dc2c28583038a041a025c0fb0b0e03cc10a844300962ccc08085a680e7) (ReplayFast.packedGroup 6 0xa0403280a102fe06140e0828915b6090c020813703dd0196012843b03de01041218adb05fa01940e04041864615b4072840c804701b40fe81d7007a019c03681cb008200c4062802300520dfc553843b038205f405081110292046c123807103a6095402f815901ba070c07a829b13a60abc06b40718062031405081490036146428d850713f604b40f5807d055a022c08c406d876a0a22033c023150a082a032c1810511018e01482af09f600da030c40b08020194123405d874a0a52020c3c500e9000e001804080b7000c34a405980061a4a02bc0030f29015600187a280a7000c3cf405180061f2a027c0030f1d013600187bc8097000c3dd404980061bc2023c0030f4d010e00187b6807b0acc0144039880211d2018c4c7087d00b64f9837480570ad4014c00304fd0086062828104fa2854121401f892606841eb401780061e5a00ac0030f69004600187b0801f000c3d6400d80061ee2005c0030f51002600187b2800b000c3d982a903dd000e0048003001a00140b94009808e000e00482a500220024001800f0016037c21d85950142061411d80c501fe007c15581d706fe0492008c1f70013002400680df00a21d4a004c00d0012260421d800f001a002c11d88c8801f003c008800d12410046152804c801f2ac4006800502e607ba001c005000625a402e800500a604e2006c009000600544b8800d00ba00540028052801b0054006800f0022002c0048005000626ac11d8ab911ad00560048005002a25e4008800f001608ec00a800d000a2ae44634015801a0054068800f002206f4038831100160024002800300ba036c55382d701920d3c089817d049203cc18784e50912154c00b83f9035208ec1c381e7078e0dac01081b50bfa0b3422b83770a810086006801501a2003c00880c9049213942a982d701b60d3c187848900162a9c0be801707f20f1c1b88387071208ec011807f037a016c09080210d52056a00bc00d002a034400780110192092427289e7154e05f401180090876233c2b5837f11f9005600682d9008d0046008800d002a00cc00681df00c5005600281ef0016066422c800c8023000c052800c801f003c00681df0022036c028873c802300340ef8063001f003406c8043001a001400780f7037a0034188800b078a02bc05a400f801a00cc00680110352002c1fc80d1001e09840028751161202540be814715310046004800512f2013c3ac400f864a00360258015001a02b4007805700a1003e0258015001e003400580090022005c571810305462cb40be870702e2002c0048b4b02c6215a00bc011106a005c3838015005600a400c8599011a139c4fd803f029210ec41b4017802200c442140118062004439e802b002a0034008823d002e06a40248714802f0764008c02b003201ac074804b002a003c018800d0a8e07fc27380b7017227ec00880b706aa2cb423481f5047a07ea008c009037e040c59689270052002413a8a070c59003e018804b002a00341aa831100160024002805d02720044009803d02060b74073843101e606d4161806104de0a44087400d802e003c0068015005a10ec010c8d110f2008445a4017801e003400a804b001227c400b834f11a221e406388ce801f00c400a8039098e003a01cc123001a002c1e2805700a200e411d805500421d6a01cc015001a00ac4948885004e039c421803915b6239a02bc0df002900b6006804b001201740078051054602dc44d8927032a02744c7400f801a00ac004889b124e1d64061898e801b0054025800b0012000c27e8ae302060354007817d005a00a400688cf12e2015c1f8805904ae249c0a483e5166201e447e822502d1016608180d50016002402b83c5156210da02bc003001600244b888cf131e0d5c1e282c313ba0c240518987036e0bcc1b984050cee19e42598670801b002c0168015020600341fc823b03f10036018804b00ba00b4014801509fa003c00680d515c60c4400580091252127c1fa8b31044a02cc5688067034605ec076403195620052016c01509c200b4558873c805b012c00a84e1020613f4571802d01f6015c00680d50eaa0a8c4ee83f11662089405981d903521d6c383874b093e03a4018806680af0024002800300ba004c3ba402d837a002c00483c5073210dc0af80a307aa1c8200ac06d00c60054004800512f20164005800507f208ec1a0849f05f6238200ac04b005a015c03b82a3002a0164036800b001200143bd877d0e8a1d8424f83f5035200c403380e101d208c4385405980da00b4025805901060bec039408380ae00240028b2d136d01ce02b800500e62cb40058005128608ec465407380e60054596877680e72cb4455405980da00b402b804b0056001417d807300b2020c4498005002a1d42041c00b000a08ec13482a3125d01de002802d112501ce02b8009000a22f446f887d002a0a8c39388d304f6020a036c02d000a0424449405780120014001805d002626aa016c04b000a000c02b806d005a25a400281b30ea100b602b804b00da10d40158019155e00b2036c04b00ae27c4015800500da00a400c808d0b32139c4fd803f155e00b42608433065e23840a689b880db015c0368009000a19243bd406d8c92015c01580050efa009c17a870a80af018c02c804b0056002c002800300420e140d484eb09ce)) (q (ReplayFast.packedGroup 5 0xe001807b0095000e00181df009e00a4001833b002e0bd402b819b054a188c00a8493004e0132001c1a1161201241da800b005227cc001814f0626143c015400393e6002c0d08b0900520f640028003084e0c4c02a805302fe0ccc0a485110a1228cc54d4003836a000a002c0290db60f640278017054a0054049806f009a009c02b400382be2d2c0ba8047119605fc30540018542002406f800108d2014a000c001004600140248399024600140af814d0732048c1e280688003008c0008009000a002c024804307f206140018017054a2cb400a804d0072024402a400382920d3c0e78055000e00cc027808d0005001e0e681a30579000e00d805900b6146428d850713f600fc003802f025e003c1b8838d01be0c7a000c023000a004c01080090092002c00883f90292061409180050002013412a81d30a3627ec00f84f080030fe400283550862007c00080030cd20ca4044401f8546007a011cab10011007e00f8048800b0a8426380048003008c000802b8546003a011c02300860a1c146800f0007014c1fc81490006073c02a402380920a4402140038002010c1fc81850022024458d8af9031e005c04d80030bbe02042f04021806a0142000c3f907b206f41c580010a96008416e80ec80430fe41c580010a9a14cc269842d00a500060b5838b07f200bc01080530002001c0a58373075e0fda010c05503162c24024401f84f2003a00ec01d014200b4022801d805200740d6801d0246008c16481d7031e2b6c121801f018a006c0158289076a09f4010808d0ac60b8c26e82ab007500ae00e818f003e2b6c01182c903ae00a40fe8aa70566008200fc53f0c7a0dd200ec03d04fa018c0e5801d0056007c018c0310189007e0e0824706661444284817f024605240888a9b07e201841e0837100be007c144403d85b20ed41ba402383ae00c4062802304fa00f4140805d03962ac40f780bf005206b40e081970082090c0658a27152a15f40508183051101760eb8031018a008c13e808d007a0a0401481bd00ca019c12180cb15b6070403681ef017e01cc02f807506c601c42e982f105ee17cc15785f1006e017413181590bee091c0d385ef162a05140b3809880eb075c011827d00da07bc05f803d05020c8c033824301961602039c1d7004609f403681ef017e00f4140832300ce090c065803100ca12bc1b385f500e306840a8406d83ae00f4140802304fa019c1218adb0062019406281bd14be1b4421d828900ea1254050811100be0524123825503a6146c4fd82ad0075019e01880c5011a15b407280b9040a01044e5825503de140402f80df092a2adc0824065818a) (q (ReplayFast.packedGroup 2 0x70405080070236003c00e8001048601ac0188019001600bc26485110666000c123400f807a09f2005c0090015001e0038036800303ac000400b8016072a006c0090511002e00082a902120072004c2a90001001e157800080070ad4000c00100060032000c02900020a9c0254005800a1b6c00e40058552) (ReplayFast.packedGroup 0 0x2400e800501220024006801d0002009427e81fc8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18209 : (runProg 6 (evenMask 217) (s18209,get4 s18209 0) p18209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h94 h98 h103
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z7232,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z1387 91),Z2868,Z5261⟩,⟨⟨Z511,Z7414,Z511,Z511⟩,Z1837,(R u57 Z3118 57),(R (R Z5990 u34 34) u98 98)⟩,⟨⟨Z789,Z7599,Z789,Z789⟩,Z2275,Z3469,Z6757⟩,⟨⟨Z1099,(R (R Z7761 u34 34) u98 98),Z1099,Z1099⟩,Z2589,(R (R Z4761 u8 8) u72 72),Z6875⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7275,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u94 Z1528 94),Z2894,Z5357⟩,⟨⟨Z616,Z7457,Z616,Z616⟩,(R u38 (R u37 Z1913 37) 38),Z3233,Z6294⟩,⟨⟨(R u65 Z875 65),(R (R Z7647 u34 34) u98 98),(R u65 Z875 65),(R u65 Z875 65)⟩,Z2438,Z3574,(R (R Z6796 u34 34) u98 98)⟩,⟨⟨(R u94 (R u70 Z1141 70) 94),Z7799,(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,Z2655,(R (R Z4796 u8 8) u72 72),Z7087⟩⟩,⟨⟨⟨(R Z163 u8 8),Z7330,(R Z163 u8 8),(R Z163 u8 8)⟩,(R u91 Z1586 91),(R u57 Z2917 57),Z5426⟩,⟨⟨(R u70 Z699 70),(R (R Z7522 u34 34) u98 98),(R u70 Z699 70),(R u70 Z699 70)⟩,Z2054,Z3305,(R (R Z6454 u34 34) u98 98)⟩,⟨⟨(R u91 Z967 91),Z7673,(R u91 Z967 91),(R u91 Z967 91)⟩,Z2464,Z3712,Z6821⟩,⟨⟨Z1208,Z7849,Z1208,Z1208⟩,Z2698,(R (R Z4865 u8 8) u72 72),Z7139⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z7372,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,Z1765,(R u121 Z2978 121),Z5632⟩,⟨⟨Z724,Z7556,Z724,Z724⟩,Z2175,Z3359,Z6690⟩,⟨⟨Z1039,(R (R Z7744 u34 34) u98 98),Z1039,Z1039⟩,Z2481,Z3854,Z6850⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z2827 u39 39) u53 53),Z4962,Z7198⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R Z7251 u34 34) u98 98),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u91 Z1393 91),Z2872,Z5297⟩,⟨⟨(R u91 Z557 91),Z7427,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1853,Z3158,Z6018⟩,⟨⟨(R Z802 u8 8),Z7615,(R Z802 u8 8),(R Z802 u8 8)⟩,(R (R Z2377 u102 102) u109 109),Z3491,Z6772⟩,⟨⟨Z1125,(R (R Z7765 u34 34) u98 98),Z1125,Z1125⟩,Z2594,(R (R Z4775 u8 8) u72 72),Z6882⟩⟩,⟨⟨⟨(R u1 Z89 1),Z7280,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u94 Z1540 94),Z2898,Z5377⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z7472,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,(R u103 (R u101 Z1988 101) 103),Z3260,(R (R Z6364 u34 34) u98 98)⟩,⟨⟨Z896,(R (R Z7651 u34 34) u98 98),Z896,Z896⟩,Z2442,Z3615,Z6803⟩,⟨⟨Z1158,Z7820,Z1158,Z1158⟩,Z2662,(R (R Z4816 u8 8) u72 72),(R (R Z7108 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z7353 u34 34) u98 98),(R Z167 u8 8),(R Z167 u8 8)⟩,(R u91 Z1596 91),(R u121 Z2938 121),Z5496⟩,⟨⟨Z704,(R (R Z7526 u34 34) u98 98),Z704,Z704⟩,Z2117,Z3317,(R (R Z6540 u34 34) u98 98)⟩,⟨⟨Z1001,Z7683,Z1001,Z1001⟩,Z2469,Z3757,Z6826⟩,⟨Z1219,Z2790,(R (R Z4887 u8 8) u72 72),Z7155⟩⟩,⟨⟨⟨Z406,Z7384,Z406,Z406⟩,(R (R Z1788 u33 33) u39 39),(R u57 (R u27 Z3003 27) 57),Z5770⟩,⟨⟨Z739,Z7570,Z739,Z739⟩,Z2229,Z3386,Z6704⟩,⟨⟨Z1044,(R (R Z7748 u34 34) u98 98),Z1044,Z1044⟩,Z2486,Z3875,Z6858⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u103 Z2838 103),Z5017,Z7207⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7255 u34 34) u98 98),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z1426 91),Z2879,Z5330⟩,⟨⟨Z580,(R (R Z7446 u34 34) u98 98),Z580,Z580⟩,Z1863,Z3198,Z6118⟩,⟨⟨Z826,Z7626,Z826,Z826⟩,Z2382,Z3521,Z6780⟩,⟨⟨(R u94 Z1130 94),Z7769,(R u94 Z1130 94),(R u94 Z1130 94)⟩,Z2642,(R (R Z4784 u8 8) u72 72),Z7047⟩⟩,⟨⟨⟨(R u1 Z101 1),Z7286,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u94 Z1547 94),Z2902,Z5391⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z7483,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R u103 (R u101 Z1998 101) 103),Z3265,Z6378⟩,⟨⟨Z922,Z7660,Z922,Z922⟩,Z2448,Z3647,(R (R Z6808 u34 34) u98 98)⟩,⟨⟨Z1195,Z7833,Z1195,Z1195⟩,Z2673,(R (R Z4821 u8 8) u72 72),(R (R Z7130 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z7357 u34 34) u98 98),(R Z193 u72 72),(R Z193 u72 72)⟩,Z1614,(R u121 Z2944 121),Z5546⟩,⟨⟨(R u70 Z708 70),(R (R Z7530 u34 34) u98 98),(R u70 Z708 70),(R u70 Z708 70)⟩,Z2144,Z3323,(R (R Z6557 u34 34) u98 98)⟩,⟨⟨Z1018,(R (R Z7736 u34 34) u98 98),Z1018,Z1018⟩,Z2473,Z3800,(R (R Z6842 u34 34) u98 98)⟩,⟨(R Z1226 u8 8),(R (R Z2802 u102 102) u117 117),(R (R Z4900 u8 8) u72 72),(R (R Z7178 u34 34) u98 98)⟩⟩,⟨⟨⟨Z459,Z7390,Z459,Z459⟩,Z1823,(R u121 (R u91 Z3040 91) 121),Z5839⟩,⟨⟨Z771,(R (R Z7588 u34 34) u98 98),Z771,Z771⟩,Z2256,Z3413,(R (R Z6738 u34 34) u98 98)⟩,⟨⟨Z1070,(R (R Z7752 u34 34) u98 98),Z1070,Z1070⟩,Z2541,(R (R Z4735 u8 8) u72 72),Z6865⟩,⟨(R u27 Z1377 27),Z2859,Z5092,Z7213⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7267,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1447,Z2889,Z5336⟩,⟨⟨Z612,(R (R Z7450 u34 34) u98 98),Z612,Z612⟩,Z1869,(R u94 Z3204 94),Z6154⟩,⟨⟨Z830,(R (R Z7643 u34 34) u98 98),Z830,Z830⟩,(R (R Z2406 u39 39) u45 45),Z3546,Z6789⟩,⟨⟨(R u94 Z1136 94),Z7783,(R u94 Z1136 94),(R u94 Z1136 94)⟩,Z2647,(R (R Z4792 u8 8) u72 72),Z7073⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7313,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u94 Z1552 94),Z2908,Z5405⟩,⟨⟨Z672,Z7504,Z672,Z672⟩,Z2011,Z3290,Z6398⟩,⟨⟨Z931,Z7667,Z931,Z931⟩,Z2453,Z3690,Z6815⟩,⟨⟨Z1199,Z7839,Z1199,Z1199⟩,Z2686,(R (R Z4828 u8 8) u72 72),(R (R Z7134 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),(R (R Z7361 u34 34) u98 98),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102)⟩,Z1642,(R u57 Z2955 57),Z5574⟩,⟨⟨(R u94 (R u70 Z714 70) 94),Z7547,(R u94 (R u70 Z714 70) 94),(R u94 (R u70 Z714 70) 94)⟩,(R Z2165 u98 98),Z3352,Z6570⟩,⟨⟨Z1034,(R (R Z7740 u34 34) u98 98),Z1034,Z1034⟩,Z2477,Z3823,(R (R Z6846 u34 34) u98 98)⟩,⟨Z1249,Z2806,Z4937,Z7190⟩⟩,⟨⟨⟨Z501,(R (R Z7401 u34 34) u98 98),Z501,Z501⟩,Z1827,Z3076,Z5859⟩,⟨⟨Z776,(R (R Z7592 u34 34) u98 98),Z776,Z776⟩,Z2268,Z3443,Z6750⟩,⟨⟨(R (R Z1093 u69 69) u117 117),(R (R Z7757 u34 34) u98 98),(R (R Z1093 u69 69) u117 117),(R (R Z1093 u69 69) u117 117)⟩,Z2568,(R (R Z4744 u8 8) u72 72),Z6871⟩,⟨(R u91 Z1381 91),Z2863,Z5177,Z7225⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7248 u34 34) u98 98),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u91 Z1388 91),Z2869,Z5278⟩,⟨⟨(R u91 Z544 91),Z7419,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1838,(R u121 Z3132 121),Z5998⟩,⟨⟨(R Z798 u8 8),Z7603,(R Z798 u8 8),(R Z798 u8 8)⟩,Z2329,Z3470,Z6758⟩,⟨⟨Z1102,(R (R Z7762 u34 34) u98 98),Z1102,Z1102⟩,(R Z2590 u98 98),(R (R Z4768 u8 8) u72 72),Z6878⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z7276,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u94 Z1531 94),Z2895,Z5362⟩,⟨⟨Z617,Z7463,Z617,Z617⟩,(R u103 (R u101 Z1985 101) 103),Z3245,Z6350⟩,⟨⟨Z883,(R (R Z7648 u34 34) u98 98),Z883,Z883⟩,Z2439,Z3591,Z6798⟩,⟨⟨Z1148,Z7812,Z1148,Z1148⟩,Z2656,(R (R Z4798 u8 8) u72 72),(R (R Z7097 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z7333 u34 34) u98 98),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u91 Z1590 91),(R u121 Z2932 121),Z5428⟩,⟨⟨(R u94 Z700 94),(R (R Z7523 u34 34) u98 98),(R u94 Z700 94),(R u94 Z700 94)⟩,(R (R Z2063 u72 72) u102 102),Z3308,Z6462⟩,⟨⟨(R u91 Z971 91),Z7674,(R u91 Z971 91),(R u91 Z971 91)⟩,Z2465,Z3752,Z6822⟩,⟨⟨Z1210,Z7852,Z1210,Z1210⟩,Z2699,(R (R Z4884 u8 8) u72 72),Z7142⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z7377,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,Z1773,(R u121 Z2980 121),Z5640⟩,⟨⟨Z726,Z7560,Z726,Z726⟩,Z2219,Z3382,Z6694⟩,⟨⟨Z1040,(R (R Z7745 u34 34) u98 98),Z1040,Z1040⟩,Z2483,Z3859,Z6851⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z2829 u39 39) u53 53),Z4968,Z7199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7252 u34 34) u98 98),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z1398 27),Z2874,Z5313⟩,⟨⟨Z565,Z7430,Z565,Z565⟩,Z1854,Z3186,Z6022⟩,⟨⟨(R Z803 u8 8),Z7620,(R Z803 u8 8),(R Z803 u8 8)⟩,(R (R Z2379 u102 102) u109 109),Z3496,Z6773⟩,⟨⟨(R u70 Z1127 70),(R (R Z7766 u34 34) u98 98),(R u70 Z1127 70),(R u70 Z1127 70)⟩,Z2600,(R (R Z4777 u8 8) u72 72),Z6883⟩⟩,⟨⟨⟨(R u1 Z90 1),Z7281,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u94 Z1541 94),Z2899,Z5378⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z7475,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,(R u103 (R u101 Z1995 101) 103),Z3262,Z6366⟩,⟨⟨Z901,Z7652,Z901,Z901⟩,Z2443,Z3620,Z6804⟩,⟨⟨Z1164,Z7821,Z1164,Z1164⟩,Z2663,(R (R Z4817 u8 8) u72 72),Z7110⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z7354 u34 34) u98 98),(R Z189 u72 72),(R Z189 u72 72)⟩,(R u91 Z1597 91),(R u121 Z2941 121),Z5536⟩,⟨⟨(R u94 (R u70 Z705 70) 94),(R (R Z7527 u34 34) u98 98),(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,Z2130,Z3319,(R (R Z6546 u34 34) u98 98)⟩,⟨⟨Z1002,(R (R Z7733 u34 34) u98 98),Z1002,Z1002⟩,Z2470,Z3776,(R (R Z6839 u34 34) u98 98)⟩,⟨(R Z1222 u8 8),Z2792,(R (R Z4888 u8 8) u72 72),Z7159⟩⟩,⟨⟨⟨(R u1 Z411 1),Z7385,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1791 u33 33) u39 39),(R u57 (R u27 Z3012 27) 57),Z5774⟩,⟨⟨Z752,Z7571,Z752,Z752⟩,Z2234,Z3388,Z6710⟩,⟨⟨(R (R Z1065 u5 5) u53 53),(R (R Z7749 u34 34) u98 98),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,(R u57 Z2490 57),Z3886,Z6859⟩,⟨Z1307,Z2839,Z5022,Z7208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7259,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1428 91),Z2886,Z5333⟩,⟨⟨Z583,(R (R Z7447 u34 34) u98 98),Z583,Z583⟩,(R Z1866 u98 98),(R u94 Z3199 94),(R (R Z6130 u34 34) u98 98)⟩,⟨⟨(R Z827 u72 72),Z7628,(R Z827 u72 72),(R Z827 u72 72)⟩,Z2388,Z3524,Z6781⟩,⟨⟨(R u70 Z1131 70),Z7772,(R u70 Z1131 70),(R u70 Z1131 70)⟩,Z2644,(R (R Z4785 u8 8) u72 72),Z7050⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7290,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u94 Z1548 94),Z2904,Z5397⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z7494,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R u103 (R u101 Z1999 101) 103),Z3270,Z6382⟩,⟨⟨Z924,Z7662,Z924,Z924⟩,Z2449,Z3649,Z6810⟩,⟨⟨Z1196,Z7834,Z1196,Z1196⟩,Z2674,(R (R Z4822 u8 8) u72 72),(R (R Z7131 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R Z7358 u34 34) u98 98),(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,Z1623,(R u121 Z2945 121),Z5547⟩,⟨⟨(R u94 (R u70 Z711 70) 94),Z7533,(R u94 (R u70 Z711 70) 94),(R u94 (R u70 Z711 70) 94)⟩,Z2147,Z3326,(R (R Z6558 u34 34) u98 98)⟩,⟨⟨Z1027,(R (R Z7737 u34 34) u98 98),Z1027,Z1027⟩,Z2474,Z3811,(R (R Z6843 u34 34) u98 98)⟩,⟨(R Z1227 u8 8),(R (R Z2803 u102 102) u117 117),Z4906,Z7180⟩⟩,⟨⟨⟨Z462,Z7391,Z462,Z462⟩,Z1824,(R u121 (R u91 Z3041 91) 121),Z5849⟩,⟨⟨Z772,(R (R Z7589 u34 34) u98 98),Z772,Z772⟩,Z2263,Z3415,Z6740⟩,⟨⟨(R Z1089 u69 69),(R (R Z7754 u34 34) u98 98),(R Z1089 u69 69),(R Z1089 u69 69)⟩,Z2554,(R (R Z4737 u8 8) u72 72),Z6866⟩,⟨(R u91 Z1378 91),Z2860,Z5094,(R (R Z7217 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z7268,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1469 u30 30),Z2890,Z5337⟩,⟨⟨Z613,(R (R Z7451 u34 34) u98 98),Z613,Z613⟩,(R Z1870 u98 98),Z3205,Z6158⟩,⟨⟨(R u1 Z836 1),(R (R Z7644 u34 34) u98 98),(R u1 Z836 1),(R u1 Z836 1)⟩,Z2435,Z3547,Z6790⟩,⟨⟨(R u70 Z1137 70),Z7787,(R u70 Z1137 70),(R u70 Z1137 70)⟩,Z2649,(R (R Z4793 u8 8) u72 72),Z7075⟩⟩,⟨⟨⟨Z141,Z7314,Z141,Z141⟩,(R u27 Z1566 27),Z2909,Z5407⟩,⟨⟨Z675,Z7505,Z675,Z675⟩,(R (R Z2036 u8 8) u39 39),Z3294,Z6418⟩,⟨⟨Z933,Z7668,Z933,Z933⟩,Z2455,Z3691,Z6816⟩,⟨⟨Z1200,Z7840,Z1200,Z1200⟩,Z2689,(R (R Z4855 u8 8) u72 72),(R (R Z7135 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z7362,(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,(R u94 Z1648 94),(R u121 Z2973 121),Z5576⟩,⟨⟨(R u70 Z715 70),Z7549,(R u70 Z715 70),(R u70 Z715 70)⟩,(R Z2167 u98 98),Z3353,Z6586⟩,⟨⟨Z1036,(R (R Z7741 u34 34) u98 98),Z1036,Z1036⟩,Z2478,Z3824,(R (R Z6847 u34 34) u98 98)⟩,⟨(R Z1251 u72 72),Z2811,Z4946,(R (R Z7192 u34 34) u98 98)⟩⟩,⟨⟨⟨Z506,Z7403,Z506,Z506⟩,Z1828,Z3095,Z5958⟩,⟨⟨Z777,(R (R Z7594 u34 34) u98 98),Z777,Z777⟩,Z2270,Z3445,Z6752⟩,⟨⟨(R (R Z1094 u69 69) u117 117),(R (R Z7758 u34 34) u98 98),(R (R Z1094 u69 69) u117 117),(R (R Z1094 u69 69) u117 117)⟩,Z2578,(R (R Z4747 u8 8) u72 72),Z6872⟩,⟨(R u91 Z1383 91),Z2864,Z5215,(R (R Z7228 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7249 u34 34) u98 98),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z1389 91),Z2870,Z5293⟩,⟨⟨(R u91 Z548 91),(R (R Z7424 u34 34) u98 98),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1849,(R u121 Z3144 121),Z6014⟩,⟨⟨(R Z799 u8 8),Z7605,(R Z799 u8 8),(R Z799 u8 8)⟩,(R u38 Z2344 38),Z3472,Z6762⟩,⟨⟨Z1108,(R (R Z7763 u34 34) u98 98),Z1108,Z1108⟩,(R Z2591 u98 98),(R (R Z4769 u8 8) u72 72),Z6879⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z7277,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u94 Z1535 94),Z2896,Z5367⟩,⟨⟨Z618,Z7470,Z618,Z618⟩,(R u103 (R u101 Z1986 101) 103),Z3258,Z6354⟩,⟨⟨Z888,(R (R Z7649 u34 34) u98 98),Z888,Z888⟩,Z2440,Z3596,Z6799⟩,⟨⟨Z1151,Z7813,Z1151,Z1151⟩,Z2657,(R (R Z4807 u8 8) u72 72),Z7099⟩⟩,⟨⟨⟨Z165,Z7335,Z165,Z165⟩,(R u91 Z1591 91),(R u121 Z2933 121),Z5460⟩,⟨⟨Z701,(R (R Z7524 u34 34) u98 98),Z701,Z701⟩,(R u121 Z2093 121),Z3314,(R (R Z6534 u34 34) u98 98)⟩,⟨⟨(R u91 Z980 91),Z7675,(R u91 Z980 91),(R u91 Z980 91)⟩,Z2466,Z3754,Z6823⟩,⟨Z1212,Z2753,(R (R Z4885 u8 8) u72 72),Z7148⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z7380,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,(R (R Z1786 u33 33) u39 39),(R u121 Z2981 121),Z5642⟩,⟨⟨Z728,Z7564,Z728,Z728⟩,Z2222,Z3384,Z6698⟩,⟨⟨Z1041,(R (R Z7746 u34 34) u98 98),Z1041,Z1041⟩,Z2484,Z3866,Z6856⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z2830 u39 39) u53 53),Z4972,Z7200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7253 u34 34) u98 98),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1421 91),Z2875,Z5321⟩,⟨⟨Z576,(R (R Z7444 u34 34) u98 98),Z576,Z576⟩,Z1861,Z3187,Z6026⟩,⟨⟨Z816,Z7621,Z816,Z816⟩,(R (R Z2380 u102 102) u109 109),Z3517,Z6774⟩,⟨⟨Z1128,(R (R Z7767 u34 34) u98 98),Z1128,Z1128⟩,Z2623,(R (R Z4779 u8 8) u72 72),Z7038⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7282,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u94 Z1542 94),Z2900,Z5379⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z7476,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,(R u103 (R u101 Z1996 101) 103),Z3263,Z6370⟩,⟨⟨Z904,Z7653,Z904,Z904⟩,Z2444,Z3642,Z6805⟩,⟨⟨Z1177,Z7827,Z1177,Z1177⟩,Z2667,(R (R Z4818 u8 8) u72 72),(R (R Z7128 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z7355 u34 34) u98 98),(R Z190 u72 72),(R Z190 u72 72)⟩,(R u91 Z1598 91),(R u121 Z2942 121),Z5538⟩,⟨⟨(R u70 Z706 70),(R (R Z7528 u34 34) u98 98),(R u70 Z706 70),(R u70 Z706 70)⟩,(R Z2139 u34 34),Z3320,(R (R Z6552 u34 34) u98 98)⟩,⟨⟨Z1005,(R (R Z7734 u34 34) u98 98),Z1005,Z1005⟩,Z2471,Z3780,(R (R Z6840 u34 34) u98 98)⟩,⟨(R Z1224 u8 8),Z2794,(R (R Z4889 u8 8) u72 72),Z7164⟩⟩,⟨⟨⟨(R u65 Z437 65),Z7387,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1815 u97 97),(R u121 (R u91 Z3029 91) 121),Z5776⟩,⟨⟨Z753,Z7572,Z753,Z753⟩,Z2235,Z3390,Z6731⟩,⟨⟨(R (R Z1067 u5 5) u53 53),(R (R Z7750 u34 34) u98 98),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,(R u121 Z2516 121),Z3891,Z6862⟩,⟨(R Z1330 u30 30),(R u103 Z2840 103),Z5078,Z7209⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z7263,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u91 Z1429 91),Z2887,Z5334⟩,⟨⟨Z606,(R (R Z7448 u34 34) u98 98),Z606,Z606⟩,(R Z1867 u98 98),(R u94 Z3200 94),(R (R Z6132 u34 34) u98 98)⟩,⟨⟨(R Z828 u72 72),Z7630,(R Z828 u72 72),(R Z828 u72 72)⟩,Z2389,Z3525,(R (R Z6783 u34 34) u98 98)⟩,⟨⟨(R u70 Z1133 70),Z7776,(R u70 Z1133 70),(R u70 Z1133 70)⟩,Z2645,(R (R Z4788 u8 8) u72 72),(R (R Z7058 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7297 u34 34) u98 98),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u94 Z1550 94),Z2905,Z5403⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z7502 u34 34) u98 98),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R u103 (R u101 Z2000 101) 103),Z3271,Z6390⟩,⟨⟨Z928,Z7663,Z928,Z928⟩,Z2450,Z3651,Z6812⟩,⟨⟨Z1197,Z7836,Z1197,Z1197⟩,Z2680,(R (R Z4823 u8 8) u72 72),(R (R Z7132 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),(R (R Z7359 u34 34) u98 98),(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102)⟩,Z1626,(R u57 Z2948 57),Z5548⟩,⟨⟨(R u70 Z712 70),Z7539,(R u70 Z712 70),(R u70 Z712 70)⟩,Z2155,Z3331,(R (R Z6559 u34 34) u98 98)⟩,⟨⟨Z1029,(R (R Z7738 u34 34) u98 98),Z1029,Z1029⟩,Z2475,Z3820,(R (R Z6844 u34 34) u98 98)⟩,⟨Z1236,(R (R Z2804 u102 102) u117 117),Z4907,Z7181⟩⟩,⟨⟨⟨Z480,Z7395,Z480,Z480⟩,Z1825,Z3052,Z5854⟩,⟨⟨Z774,(R (R Z7590 u34 34) u98 98),Z774,Z774⟩,Z2264,Z3417,Z6742⟩,⟨⟨(R (R Z1091 u69 69) u117 117),(R (R Z7755 u34 34) u98 98),(R (R Z1091 u69 69) u117 117),(R (R Z1091 u69 69) u117 117)⟩,(R Z2562 u34 34),(R (R Z4741 u8 8) u72 72),Z6867⟩,⟨(R u91 Z1379 91),Z2861,Z5095,Z7220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z7272,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u94 Z1481 94),Z2891,Z5339⟩,⟨⟨Z614,(R (R Z7452 u34 34) u98 98),Z614,Z614⟩,(R u38 (R u37 Z1907 37) 38),Z3211,Z6162⟩,⟨⟨(R u65 Z862 65),(R (R Z7645 u34 34) u98 98),(R u65 Z862 65),(R u65 Z862 65)⟩,Z2436,Z3550,Z6792⟩,⟨⟨(R u94 (R u70 Z1138 70) 94),Z7790,(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,Z2650,(R (R Z4794 u8 8) u72 72),Z7078⟩⟩,⟨⟨⟨Z161,Z7325,Z161,Z161⟩,(R u91 Z1580 91),Z2910,Z5409⟩,⟨⟨Z678,Z7506,Z678,Z678⟩,(R u103 Z2043 103),Z3295,Z6434⟩,⟨⟨Z934,Z7669,Z934,Z934⟩,Z2462,Z3694,(R (R Z6819 u34 34) u98 98)⟩,⟨⟨Z1201,Z7845,Z1201,Z1201⟩,Z2691,(R (R Z4862 u8 8) u72 72),(R (R Z7136 u34 34) u98 98)⟩⟩,⟨⟨⟨Z300,Z7365,Z300,Z300⟩,Z1651,(R u121 Z2975 121),Z5578⟩,⟨⟨(R u94 Z716 94),Z7550,(R u94 Z716 94),(R u94 Z716 94)⟩,(R Z2169 u98 98),Z3355,Z6614⟩,⟨⟨Z1037,(R (R Z7742 u34 34) u98 98),Z1037,Z1037⟩,Z2479,Z3825,Z6848⟩,⟨(R Z1253 u72 72),Z2813,Z4952,Z7193⟩⟩,⟨⟨⟨Z508,Z7405,Z508,Z508⟩,Z1835,Z3100,Z5974⟩,⟨⟨Z780,(R (R Z7595 u34 34) u98 98),Z780,Z780⟩,Z2271,Z3446,(R (R Z6754 u34 34) u98 98)⟩,⟨⟨Z1095,(R (R Z7759 u34 34) u98 98),Z1095,Z1095⟩,Z2580,(R (R Z4753 u8 8) u72 72),Z6873⟩,⟨(R u91 Z1384 91),Z2866,Z5226,Z7230⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z7250 u34 34) u98 98),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u91 Z1390 91),Z2871,Z5294⟩,⟨⟨(R u91 Z555 91),Z7425,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1850,(R (R Z3155 u109 109) u117 117),Z6016⟩,⟨⟨(R Z801 u8 8),Z7614,(R Z801 u8 8),(R Z801 u8 8)⟩,Z2371,Z3489,(R (R Z6769 u34 34) u98 98)⟩,⟨⟨(R u70 Z1124 70),(R (R Z7764 u34 34) u98 98),(R u70 Z1124 70),(R u70 Z1124 70)⟩,(R Z2593 u98 98),(R (R Z4770 u8 8) u72 72),Z6881⟩⟩,⟨⟨⟨Z88,Z7278,Z88,Z88⟩,(R u94 Z1536 94),Z2897,Z5376⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z7471,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,(R u103 (R u101 Z1987 101) 103),Z3259,(R (R Z6362 u34 34) u98 98)⟩,⟨⟨Z894,(R (R Z7650 u34 34) u98 98),Z894,Z894⟩,Z2441,Z3613,Z6800⟩,⟨⟨Z1152,Z7818,Z1152,Z1152⟩,Z2661,(R (R Z4815 u8 8) u72 72),Z7103⟩⟩,⟨⟨⟨(R Z166 u8 8),Z7336,(R Z166 u8 8),(R Z166 u8 8)⟩,(R u91 Z1592 91),(R u121 Z2934 121),Z5494⟩,⟨⟨(R u70 Z702 70),(R (R Z7525 u34 34) u98 98),(R u70 Z702 70),(R u70 Z702 70)⟩,(R u121 Z2100 121),Z3315,(R (R Z6538 u34 34) u98 98)⟩,⟨⟨Z989,Z7682,Z989,Z989⟩,Z2467,Z3756,Z6824⟩,⟨Z1216,(R Z2775 u53 53),(R (R Z4886 u8 8) u72 72),Z7152⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z7383,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,(R (R Z1787 u33 33) u39 39),(R u121 Z2982 121),Z5734⟩,⟨⟨Z733,(R (R Z7568 u34 34) u98 98),Z733,Z733⟩,Z2223,Z3385,Z6702⟩,⟨⟨Z1042,(R (R Z7747 u34 34) u98 98),Z1042,Z1042⟩,Z2485,Z3868,Z6857⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z2831 u39 39),Z4975,(R (R Z7205 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7254 u34 34) u98 98),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z1425 91),Z2878,Z5327⟩,⟨⟨Z578,(R (R Z7445 u34 34) u98 98),Z578,Z578⟩,Z1862,(R u94 Z3194 94),Z6114⟩,⟨⟨(R Z825 u72 72),Z7625,(R Z825 u72 72),(R Z825 u72 72)⟩,(R Z2381 u102 102),Z3519,Z6777⟩,⟨⟨(R u94 (R u70 Z1129 70) 94),(R (R Z7768 u34 34) u98 98),(R u94 (R u70 Z1129 70) 94),(R u94 (R u70 Z1129 70) 94)⟩,Z2641,(R (R Z4780 u8 8) u72 72),(R (R Z7043 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7283,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u94 Z1545 94),Z2901,Z5384⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z7479,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R u103 (R u101 Z1997 101) 103),Z3264,Z6374⟩,⟨⟨Z906,Z7654,Z906,Z906⟩,Z2445,Z3645,Z6806⟩,⟨⟨Z1178,Z7830,Z1178,Z1178⟩,Z2670,(R (R Z4819 u8 8) u72 72),(R (R Z7129 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z7356 u34 34) u98 98),(R Z192 u72 72),(R Z192 u72 72)⟩,Z1606,(R u121 Z2943 121),Z5545⟩,⟨⟨(R u94 Z707 94),(R (R Z7529 u34 34) u98 98),(R u94 Z707 94),(R u94 Z707 94)⟩,(R Z2143 u34 34),Z3321,(R (R Z6554 u34 34) u98 98)⟩,⟨⟨Z1008,(R (R Z7735 u34 34) u98 98),Z1008,Z1008⟩,Z2472,Z3799,(R (R Z6841 u34 34) u98 98)⟩,⟨(R Z1225 u8 8),(R (R Z2800 u102 102) u117 117),(R (R Z4891 u8 8) u72 72),Z7168⟩⟩,⟨⟨⟨(R u65 Z450 65),Z7388,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1818,(R u121 (R u91 Z3038 91) 121),Z5780⟩,⟨⟨Z754,Z7575,Z754,Z754⟩,Z2253,Z3412,Z6733⟩,⟨⟨(R (R Z1068 u5 5) u53 53),(R (R Z7751 u34 34) u98 98),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,(R (R Z2537 u97 97) u117 117),(R (R Z4734 u8 8) u72 72),Z6864⟩,⟨Z1357,(R Z2854 u117 117),Z5088,Z7212⟩⟩⟩,⟨⟨⟨⟨Z35,Z7265,Z35,Z35⟩,(R u91 Z1430 91),Z2888,Z5335⟩,⟨⟨Z609,(R (R Z7449 u34 34) u98 98),Z609,Z609⟩,(R Z1868 u98 98),(R u94 Z3203 94),Z6138⟩,⟨⟨(R Z829 u72 72),Z7632,(R Z829 u72 72),(R Z829 u72 72)⟩,(R (R Z2404 u39 39) u45 45),Z3545,Z6784⟩,⟨⟨(R u94 (R u70 Z1135 70) 94),Z7782,(R u94 (R u70 Z1135 70) 94),(R u94 (R u70 Z1135 70) 94)⟩,Z2646,(R (R Z4789 u8 8) u72 72),(R (R Z7072 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7310 u34 34) u98 98),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u94 Z1551 94),Z2907,Z5404⟩,⟨⟨Z671,Z7503,Z671,Z671⟩,(R u103 Z2009 103),Z3274,Z6394⟩,⟨⟨Z930,Z7664,Z930,Z930⟩,Z2451,Z3689,Z6813⟩,⟨⟨Z1198,Z7838,Z1198,Z1198⟩,Z2685,(R (R Z4825 u8 8) u72 72),(R (R Z7133 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),(R (R Z7360 u34 34) u98 98),(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102)⟩,(R Z1628 u30 30),(R u57 Z2954 57),Z5572⟩,⟨⟨(R u94 Z713 94),Z7546,(R u94 Z713 94),(R u94 Z713 94)⟩,Z2156,Z3351,(R (R Z6562 u34 34) u98 98)⟩,⟨⟨Z1031,(R (R Z7739 u34 34) u98 98),Z1031,Z1031⟩,Z2476,Z3821,(R (R Z6845 u34 34) u98 98)⟩,⟨Z1240,(R Z2805 u102 102),Z4912,Z7186⟩⟩,⟨⟨⟨Z481,Z7399,Z481,Z481⟩,Z1826,Z3069,Z5857⟩,⟨⟨Z775,(R (R Z7591 u34 34) u98 98),Z775,Z775⟩,Z2267,Z3441,Z6749⟩,⟨⟨(R (R Z1092 u69 69) u117 117),(R (R Z7756 u34 34) u98 98),(R (R Z1092 u69 69) u117 117),(R (R Z1092 u69 69) u117 117)⟩,(R Z2565 u34 34),(R (R Z4742 u8 8) u72 72),Z6870⟩,⟨(R u91 Z1380 91),Z2862,Z5097,Z7221⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z7274,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u94 Z1482 94),Z2893,Z5346⟩,⟨⟨Z615,Z7453,Z615,Z615⟩,(R u38 (R u37 Z1908 37) 38),Z3219,Z6166⟩,⟨⟨(R u65 Z868 65),(R (R Z7646 u34 34) u98 98),(R u65 Z868 65),(R u65 Z868 65)⟩,Z2437,Z3564,Z6794⟩,⟨⟨(R u70 Z1140 70),Z7794,(R u70 Z1140 70),(R u70 Z1140 70)⟩,Z2651,(R (R Z4795 u8 8) u72 72),(R (R Z7085 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z7326,(R Z162 u8 8),(R Z162 u8 8)⟩,(R u91 Z1585 91),Z2911,Z5421⟩,⟨⟨Z684,Z7507,Z684,Z684⟩,(R u103 Z2045 103),Z3301,Z6442⟩,⟨⟨Z935,Z7670,Z935,Z935⟩,Z2463,Z3696,Z6820⟩,⟨⟨Z1206,Z7846,Z1206,Z1206⟩,Z2692,(R (R Z4863 u8 8) u72 72),Z7137⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z7370,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,Z1657,(R u121 Z2977 121),Z5604⟩,⟨⟨(R u94 (R u70 Z717 70) 94),Z7555,(R u94 (R u70 Z717 70) 94),(R u94 (R u70 Z717 70) 94)⟩,Z2170,Z3357,Z6618⟩,⟨⟨Z1038,(R (R Z7743 u34 34) u98 98),Z1038,Z1038⟩,Z2480,Z3830,Z6849⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2824,Z4956,Z7194⟩⟩,⟨⟨⟨Z510,(R (R Z7413 u34 34) u98 98),Z510,Z510⟩,Z1836,Z3101,Z5982⟩,⟨⟨Z781,(R (R Z7596 u34 34) u98 98),Z781,Z781⟩,Z2274,Z3449,Z6756⟩,⟨⟨Z1096,(R (R Z7760 u34 34) u98 98),Z1096,Z1096⟩,(R Z2588 u98 98),(R (R Z4754 u8 8) u72 72),Z6874⟩,⟨(R u91 Z1385 91),Z2867,Z5231,Z7231⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18209 ok18209)
