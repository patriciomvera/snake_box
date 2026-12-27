import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s32329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195229) (lf 999902477678215228) (lf 57349)) (node (lf 130303739125925) (lf 9297942731852075089960) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526426882133) (lf 999902483382517820) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303419363565) (lf 846761398247063578) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 117108525670547) (lf 6198817661073102192664) (lf 1044956066809086040) (lf 117108525670547)) (node (lf 93696104730989123072213014) (lf 8855247897879028072492) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202699612375) (lf 93461307195400) (lf 140202699612375) (lf 140202699612375)) (node (lf 1153058410315284664) (lf 1062952873400696864) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572230805) (lf 9371810764144247308312) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311925) (lf 8855446071655795523656) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676901) (lf 130849266335752) (lf 15906676901) (lf 15906676901)) (node (lf 70927023808609) (lf 8560181053094384680996) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 125905692565667) (lf 7896071240443822080028) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 98416626106394) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234498218) (lf 8191201126827155750932) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3440927) (lf 8707908131370195288106) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3539303) (lf 8781713131959281877052) (lf 4764803079)) (node (lf 11745452199) (lf 8855274917277769089064) (lf 11745452199) (lf 11745452199)) (node (lf 66526426767385) (lf 135804450734160) (lf 66526426767385) (lf 66526426767385)) (node (lf 2007219) (lf 1071941381092147226) (lf 2007219) (lf 2007219))) (node (node (lf 14429659287) (lf 8486258962213521129496) (lf 8707908158857985982556) (lf 14429659287)) (node (lf 1515577) (lf 8855446056262632734764) (lf 1515577) (lf 1515577)) (node (lf 70925010329681) (lf 90165322481672) (lf 70925010329681) (lf 70925010329681)) (node (lf 2072701) (lf 130849266335776) (lf 2072701) (lf 2072701))) (node (node (lf 12819095707) (lf 8855446045267516456984) (lf 12819095707) (lf 12819095707)) (node (lf 106115557138605) (lf 9372081019704308629600) (lf 106115557138605) (lf 106115557138605)) (node (lf 9076870068535266394278) (lf 1062977062656868360) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304359002353) (lf 8191345250811324891172) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 11745419427) (lf 9150620974244193681436) (lf 11745419427) (lf 11745419427)) (node (lf 48933166964745) (lf 135805524607008) (lf 48933166964745) (lf 48933166964745)) (node (lf 1135039063399416036) (lf 1153002877057892372) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260715) (lf 999907975236206640) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1433735) (lf 3408249) (lf 8707854103567829532742) (lf 1433735)) (node (lf 91882494649641645491191848) (lf 7896161319033439420456) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 53332555767837) (lf 1112516666074136668) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389566549) (lf 90165322481696) (lf 8389566549) (lf 8389566549))) (node (node (lf 12349284500) (lf 9297933715856727310360) (lf 12349284500) (lf 12349284500)) (node (lf 12416524441) (lf 7896071253637961613364) (lf 12416524441) (lf 12416524441)) (node (lf 140752589668572) (lf 103358119936008) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224653501) (lf 1071984262045827104) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10625612834976808796184) (lf 6862900449926877265948) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523358271) (lf 16576282632) (lf 8523358271) (lf 8523358271)) (node (lf 108807456308923179341512744) (lf 1062930883167911956) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 9482770506747171569856) (lf 93464394334250) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 127555698237604) (lf 9150395795362336374814) (lf 127555698237604) (lf 127555698237604)) (node (lf 14430150867) (lf 1062939679999754276) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735727) (lf 765696601867157530) (lf 140203907735727) (lf 140203907735727)) (node (lf 3522869) (lf 130849266401328) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1220629) (lf 3473791) (lf 999920069864292432) (lf 1220629)) (node (lf 33538661720085) (lf 9150611973642008690728) (lf 33538661720085) (lf 33538661720085)) (node (lf 1135028616763703452) (lf 990873288056143880) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 974935) (lf 1153014971685486624) (lf 974935) (lf 974935))) (node (node (lf 981886983952629915) (lf 9297969744653746339864) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9224227824150620029098) (lf 8855337980866691924032) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13134568226422340206628) (lf 1062952873400696840) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 115457138711701987074490430) (lf 999889283538354212) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8338730055520019054755) (lf 8486258964412544385052) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 70922862567473) (lf 98416223191060) (lf 70922862567473) (lf 70922862567473)) (node (lf 128108474212521) (lf 8117333085738890510356) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293449) (lf 93464394596394) (lf 3293449) (lf 3293449))) (node (node (lf 1053944579064422562) (lf 7084324435803647606824) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 134705007206549) (lf 135804450734128) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856913489) (lf 8707601877799440515098) (lf 62129856913489) (lf 62129856913489)) (node (lf 3260743) (lf 891816085681651772) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286727) (lf 3244383) (lf 1153024867290513468) (lf 286727)) (node (lf 12684992677) (lf 7379508369780556333096) (lf 12684992677) (lf 12684992677)) (node (lf 53332287348761) (lf 1153024870713393212) (lf 53332287348761) (lf 53332287348761)) (node (lf 140753663541484) (lf 8781496940485470027802) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 117110136348821) (lf 7895918115857467949080) (lf 1044957166320730200) (lf 117110136348821)) (node (lf 1515671) (lf 8264979109117012951084) (lf 1515671) (lf 1515671)) (node (lf 1008928926708973726) (lf 5368971272) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 8523849851) (lf 108857557303328) (lf 8523849851) (lf 8523849851))) (node (node (lf 12684861589) (lf 9150485864056349065240) (lf 12684861589) (lf 12684861589)) (node (lf 68723570810925) (lf 9150548947436481200212) (lf 68723570810925) (lf 68723570810925)) (node (lf 61029942616135) (lf 129749620555784) (lf 61029942616135) (lf 61029942616135)) (node (lf 70927023611969) (lf 90165859713060) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 125906229469349) (lf 9298023790048298139676) (lf 125906229469349) (lf 125906229469349)) (node (lf 118210990497927) (lf 135800692178976) (lf 118210990497927) (lf 118210990497927)) (node (lf 68726792429613) (lf 891794095449096212) (lf 68726792429613) (lf 68726792429613)) (node (lf 3277089) (lf 891816085010481200) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3244397) (lf 990900775847329862) (lf 1630343)) (node (lf 16040583343) (lf 7379562412976084877352) (lf 16040583343) (lf 16040583343)) (node (lf 14967087323) (lf 135805256138832) (lf 14967087323) (lf 14967087323)) (node (lf 2056419) (lf 8560280126788628873242) (lf 2056419) (lf 2056419))) (node (node (lf 14429708439) (lf 9371702677753190219800) (lf 9445795936206219739228) (lf 14429708439)) (node (lf 8120639541) (lf 8264979110216524578862) (lf 8120639541) (lf 8120639541)) (node (lf 70925010313305) (lf 1044925280483049480) (lf 70925010313305) (lf 70925010313305)) (node (lf 68726792364093) (lf 129749620555808) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14966841503) (lf 8486529178191163850776) (lf 14966841503) (lf 14966841503)) (node (lf 139101174472861) (lf 9150666050922397696102) (lf 139101174472861) (lf 139101174472861)) (node (lf 62129454243941) (lf 1153051255569743880) (lf 62129454243941) (lf 62129454243941)) (node (lf 141304358904033) (lf 9445723847825856102436) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1384489) (lf 6641584558137745408030) (lf 1384489) (lf 1384489)) (node (lf 57729796874249) (lf 1112492473059868708) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135039063399366828) (lf 1071938082557329428) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3522861) (lf 1153030364848504880) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1812111379) (lf 3506553) (lf 8707863110767084290118) (lf 1812111379)) (node (lf 11216124835161333661736) (lf 9298113868637915480104) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123709890978005) (lf 1112516666208354398) (lf 123709890978005) (lf 123709890978005)) (node (lf 16712114405) (lf 1044925280483049504) (lf 16712114405) (lf 16712114405))) (node (node (lf 32437673615379) (lf 8264925054926368129048) (lf 32437673615379) (lf 32437673615379)) (node (lf 1531963) (lf 8265042163909842763828) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 120952453464072) (lf 15504023779) (lf 15504023779)) (node (lf 139104664395965) (lf 1153052355081388064) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10625756967207516209176) (lf 8412426952121298173980) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341871) (lf 16576544776) (lf 8523341871) (lf 8523341871)) (node (lf 128108608659657) (lf 6936714443421567451156) (lf 128108608659657) (lf 128108608659657)) (node (lf 3162371) (lf 7305757423382114566186) (lf 3162371) (lf 3162371))) (node (node (lf 1342097980676988962) (lf 9150422816960100646942) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 14430134419) (lf 135801095192618) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 84667764310042) (lf 140203773452463) (lf 140203773452463)) (node (lf 3522871) (lf 1062970465587003440) (lf 3522871) (lf 3522871)))) (node (node (node (lf 46732801155093) (lf 6420169582758764707864) (lf 1153042459476590672) (lf 46732801155093)) (node (lf 93091568007182266614972436) (lf 9298239969427482083368) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332690001951) (lf 84664543035400) (lf 53332690001951) (lf 53332690001951)) (node (lf 2023639) (lf 5905973280) (lf 2023639) (lf 2023639))) (node (node (lf 18143888236565) (lf 8486340027006813945880) (lf 18143888236565) (lf 18143888236565)) (node (lf 1548349) (lf 9150593972437638709312) (lf 1548349) (lf 1548349)) (node (lf 15638241507) (lf 108857557303304) (lf 15638241507) (lf 15638241507)) (node (lf 141304358756543) (lf 1153011673150652452) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 29140078370853) (lf 9371702679952213475356) (lf 29140078370853) (lf 29140078370853)) (node (lf 96718788228421268288241696) (lf 135799618797588) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835670185) (lf 81369229557780) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195157) (lf 1062942977796210730) (lf 3195157) (lf 3195157))) (node (node (lf 59926672416811) (lf 8486276985408123666472) (lf 59926672416811) (lf 59926672416811)) (node (lf 52232775721031) (lf 135805524607024) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129856716849) (lf 8117333089037425393690) (lf 62129856716849) (lf 62129856716849)) (node (lf 3211601) (lf 8560181066288524214332) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 8781641074365243818044) (lf 1335431)) (node (lf 1062952877763674276) (lf 9150395800859894513704) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53332287332425) (lf 1112510067527876678) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007715) (lf 8191246166121964421146) (lf 1007715) (lf 1007715))) (node (node (lf 954862087519248530) (lf 6420223625954293252120) (lf 1071984262045827160) (lf 954862087519248530)) (node (lf 1466519) (lf 9298023798844391161900) (lf 1466519) (lf 1466519)) (node (lf 1843297) (lf 127550328406024) (lf 1843297) (lf 1843297)) (node (lf 16980599019) (lf 1062958370958917664) (lf 16980599019) (lf 16980599019))) (node (node (lf 990895282651873428) (lf 9150539907251877609496) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115557187757) (lf 9150593984532266614870) (lf 106115557187757) (lf 106115557187757)) (node (lf 108203214782563847118798886) (lf 1044956066809085960) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70926889525345) (lf 1062939679261327396) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1026919682362613922) (lf 8412724189696705167388) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 117661167575174) (lf 135802974158880) (lf 117661167575174) (lf 117661167575174)) (node (lf 132507057873069) (lf 8707754996888236507156) (lf 132507057873069) (lf 132507057873069)) (node (lf 3195173) (lf 999902477677985840) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205143286557491204) (lf 3285391) (lf 1071965570347958342) (lf 9740205143286557491204)) (node (lf 62125695688749) (lf 9150449844055423057960) (lf 62125695688749) (lf 62125695688749)) (node (lf 14967070931) (lf 135805658841168) (lf 14967070931) (lf 14967070931)) (node (lf 1859763) (lf 8560289133987883630618) (lf 1859763) (lf 1859763))) (node (node (lf 48930482233365) (lf 7084324427007554584600) (lf 8781713150650979549278) (lf 48930482233365)) (node (lf 8120639513) (lf 8486511175887282241582) (lf 8120639513) (lf 8120639513)) (node (lf 70925010313249) (lf 891806189405683720) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224768221) (lf 1044956066809085984) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 53328528793629) (lf 9150620972045170425880) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401697964) (lf 9372081032898448162936) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 62129454243881) (lf 693635711844433940) (lf 62129454243881) (lf 62129454243881)) (node (lf 141304224686305) (lf 9445732855025110859812) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 57727649128457) (lf 8855193846986918133790) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925339) (lf 98417297260580) (lf 1925339) (lf 1925339)) (node (lf 1648386740367253606) (lf 8781641052375011262484) (lf 1648386740367253606) (lf 1648386740367253606)) (node (lf 3211569) (lf 127550328799280) (lf 3211569) (lf 3211569)))) (node (node (node (lf 82814444134824463330082835) (lf 3375485) (lf 8781713137456840015942) (lf 82814444134824463330082835)) (node (lf 417811) (lf 8412724196293774934056) (lf 417811) (lf 417811)) (node (lf 139103053766813) (lf 693635708220506120) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549845) (lf 93461709930528) (lf 16980549845) (lf 16980549845))) (node (node (lf 1270046982634954770) (lf 7084360455804573614104) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 94905178124558541550665770) (lf 9298167918430513791028) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15504007331) (lf 130849266073608) (lf 15504007331) (lf 15504007331)) (node (lf 9445872513900345000124) (lf 8117333094534983532580) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6644080675) (lf 6641584557038233780252) (lf 6644080675) (lf 6644080675)) (node (lf 17114341567) (lf 135804584968200) (lf 17114341567) (lf 17114341567)) (node (lf 132506789404841) (lf 8117306064141126238228) (lf 132506789404841) (lf 132506789404841)) (node (lf 3318163) (lf 8707709972986590625834) (lf 3318163) (lf 3318163))) (node (node (lf 129204361732267) (lf 8486511167091189219358) (lf 129204361732267) (lf 129204361732267)) (node (lf 51133264076821) (lf 135802302988336) (lf 51133264076821) (lf 51133264076821)) (node (lf 1144046262788341934) (lf 1044919782924877850) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3195197) (lf 1062971565098647600) (lf 3195197) (lf 3195197)))) (node (node (node (lf 83418980840616371656237074) (lf 7379400274593406222360) (lf 1153043558988234832) (lf 83418980840616371656237074)) (node (lf 103915996881045) (lf 9372080988917983051816) (lf 103915996881045) (lf 103915996881045)) (node (lf 1576312652513853470) (lf 891797393312530440) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 113643749955258445950943288) (lf 129749620228128) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129237069845) (lf 7822284261949826400280) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723839311931) (lf 9298239982621621616704) (lf 68723839311931) (lf 68723839311931)) (node (lf 15369789605) (lf 1062958370958917640) (lf 15369789605) (lf 15369789605)) (node (lf 9445881521099733975230) (lf 8117414159328276348964) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88253503491431971867082756) (lf 7379508363183486566428) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140750441922748) (lf 98416625713178) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906726115) (lf 1044916484390125588) (lf 15906726115) (lf 15906726115)) (node (lf 3408153) (lf 1062942977796276266) (lf 3408153) (lf 3408153))) (node (node (lf 33538393350181) (lf 9371720700947792756776) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609976631495) (lf 103359462211635) (lf 122609976631495) (lf 122609976631495)) (node (lf 70926084186193) (lf 84667764441114) (lf 70926084186193) (lf 70926084186193)) (node (lf 3342673) (lf 103359999246396) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 2483101701) (lf 3539301) (lf 9445732868219250393148) (lf 2483101701)) (node (lf 61026184060971) (lf 7379535391378320605224) (lf 61026184060971) (lf 61026184060971)) (node (lf 66526426865689) (lf 1112519963132674118) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023669) (lf 990876586591518746) (lf 2023669) (lf 2023669))) (node (node (lf 5838725143) (lf 7379454317788934766616) (lf 8560289170271767347292) (lf 5838725143)) (node (lf 1368215) (lf 8265096202707324796972) (lf 1368215) (lf 1368215)) (node (lf 53332690051105) (lf 765702099425329160) (lf 53332690051105) (lf 53332690051105)) (node (lf 17114816731) (lf 120952453726240) (lf 17114816731) (lf 17114816731))) (node (node (lf 52229017165851) (lf 9150548914451132366872) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100906021045) (lf 9298240000213807661152) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108608413863) (lf 1044957166320730120) (lf 128108608413863) (lf 128108608413863)) (node (lf 70926621089857) (lf 1044925280483475492) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 6912548903) (lf 9298167905236374257692) (lf 6912548903) (lf 6912548903)) (node (lf 48933703852103) (lf 135804450734112) (lf 48933703852103) (lf 48933703852103)) (node (lf 139104396091621) (lf 999880487445594132) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457321) (lf 1153024867290284080) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9740205152083657170948) (lf 3391859) (lf 1062958370959065158) (lf 9740205152083657170948)) (node (lf 35737416605737) (lf 8265042157312772997160) (lf 35737416605737) (lf 35737416605737)) (node (lf 16846119067) (lf 120954265763928) (lf 16846119067) (lf 16846119067)) (node (lf 8389599349) (lf 8781713113267584204826) (lf 8389599349) (lf 8389599349))) (node (node (lf 101165338640532) (lf 8264916047727113371672) (lf 9445795942803289505896) (lf 101165338640532)) (node (lf 16711622837) (lf 8486340042399976734772) (lf 16711622837) (lf 16711622837)) (node (lf 70925010214945) (lf 999892582073188360) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224719085) (lf 1044957166320730144) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 35736342732825) (lf 9298275989428408090648) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298023808193998979228) (lf 16576151560) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 62129454227497) (lf 81367081943060) (lf 62129454227497) (lf 62129454227497)) (node (lf 141303956250817) (lf 8781713118765142343716) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 101166412513444) (lf 6862999530218191224862) (lf 101166412513444) (lf 101166412513444)) (node (lf 893021) (lf 1112511164757819428) (lf 893021) (lf 893021)) (node (lf 140203907735787) (lf 8707908119275567382548) (lf 140203907735787) (lf 140203907735787)) (node (lf 3375413) (lf 120952453791792) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10403111059) (lf 3359103) (lf 127550328864848) (lf 10403111059)) (node (lf 1466515) (lf 9298167911833444024360) (lf 1466515) (lf 1466515)) (node (lf 139103053717661) (lf 81367081844744) (lf 139103053717661) (lf 139103053717661)) (node (lf 16443416757) (lf 93464394285088) (lf 16443416757) (lf 16443416757))) (node (node (lf 120409073901723) (lf 8264952076524132401176) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001394393259) (lf 9298167921729048674362) (lf 138001394393259) (lf 138001394393259)) (node (lf 59930162520101) (lf 103359999082504) (lf 59930162520101) (lf 59930162520101)) (node (lf 2089087) (lf 891802890870849572) (lf 2089087) (lf 2089087))) (node (node (lf 15235063971) (lf 7822176177757792567324) (lf 15235063971) (lf 15235063971)) (node (lf 17114325167) (lf 135805524606984) (lf 17114325167) (lf 17114325167)) (node (lf 132506789388489) (lf 8781388850795878055956) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178761) (lf 8191246174918057443370) (lf 3178761) (lf 3178761))) (node (node (lf 837765199746654370) (lf 9150611968144450551838) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 121510330785941) (lf 16576544816) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926084202605) (lf 7305649328194964455450) (lf 70926084202605) (lf 70926084202605)) (node (lf 3547567) (lf 1153049056546455600) (lf 3547567) (lf 3547567)))) (node (node (node (lf 86321931657363) (lf 8412417942723020161048) (lf 1071986461069115472) (lf 86321931657363)) (node (lf 9002857885867424759972) (lf 7084360466799689891884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123710025195679) (lf 1044919782924828680) (lf 123710025195679) (lf 123710025195679)) (node (lf 136905641238713) (lf 103359462211616) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51131384602653) (lf 8486367048604578218008) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860077) (lf 9372081002112122585152) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443580645) (lf 120952453726216) (lf 16443580645) (lf 16443580645)) (node (lf 70927023841393) (lf 891802891542118436) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 88255274414894044227608580) (lf 8486340029205837201436) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15302557896) (lf 98416625844250) (lf 15302557896) (lf 15302557896)) (node (lf 16846282987) (lf 7305757411287486660628) (lf 16846282987) (lf 16846282987)) (node (lf 3244315) (lf 8707854088174666743850) (lf 3244315) (lf 3244315))) (node (node (lf 90673421238059478307651620) (lf 8264925063722461151272) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1108007568553951382) (lf 103366106218556) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926084153393) (lf 1062934181702926362) (lf 70926084153393) (lf 70926084153393)) (node (lf 3211609) (lf 1062952873400860732) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 155653) (lf 3277149) (lf 1044938474623008828) (lf 155653)) (node (lf 12684992683) (lf 9371729708147047514152) (lf 12684992683) (lf 12684992683)) (node (lf 48934106603545) (lf 1112511166368432188) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303419363561) (lf 8117414153830718210074) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 117110136283283) (lf 6641539518842936737816) (lf 1062970465587003480) (lf 117110136283283)) (node (lf 1515699) (lf 9297969755648862617644) (lf 1515699) (lf 1515699)) (node (lf 122610245099679) (lf 3221487624) (lf 122610245099679) (lf 122610245099679)) (node (lf 1121531563521933496) (lf 1071960072789655584) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12684861595) (lf 7896107267041817853976) (lf 12684861595) (lf 12684861595)) (node (lf 35738221912093) (lf 9150593976835685220424) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443547813) (lf 140746078945288) (lf 16443547813) (lf 16443547813)) (node (lf 70927023808577) (lf 8707755005684329529380) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 125906229436579) (lf 8265006121918684200988) (lf 125906229436579) (lf 125906229436579)) (node (lf 1468220762355195910) (lf 135800021450778) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1941613) (lf 8707709960891962720276) (lf 1941613) (lf 1941613)) (node (lf 3178785) (lf 9445777894319919530026) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4764917767) (lf 3228009) (lf 9445795918614033694780) (lf 4764917767)) (node (lf 12819226795) (lf 9150422822457658785832) (lf 12819226795) (lf 12819226795)) (node (lf 103971162662587912732344344) (lf 122057803939920) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056439) (lf 1153006175592775706) (lf 2056439) (lf 2056439))) (node (node (lf 10671546515) (lf 8855193843688383250456) (lf 8781695135152958406748) (lf 10671546515)) (node (lf 4362543157) (lf 9150593961442522431532) (lf 4362543157) (lf 4362543157)) (node (lf 53332689952801) (lf 90165859352584) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926889492573) (lf 140746078945312) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14966579355) (lf 9150593950447406153752) (lf 14966579355) (lf 14966579355)) (node (lf 106115557138589) (lf 8855473108646722584676) (lf 106115557138589) (lf 106115557138589)) (node (lf 9076843046387410583718) (lf 1071984262045827080) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304359002337) (lf 8560280132286187012132) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15503515811) (lf 9298275991627431346204) (lf 15503515811) (lf 15503515811)) (node (lf 57729259986953) (lf 135805658841120) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080994218402152620) (lf 990873288056700948) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3309867) (lf 1044943972181000240) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1433759) (lf 3424633) (lf 8781641079862801956934) (lf 1433759)) (node (lf 11216124826914795126824) (lf 8265096200508301541416) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 68725987057693) (lf 1062970470351863900) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389566517) (lf 90165859352608) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269787) (lf 9371720692151699734552) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 8265006135112823734324) (lf 16711622825) (lf 16711622825)) (node (lf 17181712606) (lf 108856349163528) (lf 17181712606) (lf 17181712606)) (node (lf 141304224522429) (lf 1153049056546455584) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10625756950164884652056) (lf 7084261378811794538524) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228341791) (lf 103366105989128) (lf 4228341791) (lf 4228341791)) (node (lf 108807751488355205353373736) (lf 1071938082556870676) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 9482770506746634698944) (lf 990885382684278826) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1400875) (lf 7084387480700872769566) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 1112518861339328548) (lf 14698586323) (lf 14698586323)) (node (lf 140203773485287) (lf 84665616826394) (lf 140203773485287) (lf 140203773485287)) (node (lf 3359031) (lf 140746079010864) (lf 3359031) (lf 3359031)))) (node (node (node (lf 29139004465171) (lf 3539327) (lf 1044956066809086032) (lf 29139004465171)) (node (lf 64325524299797) (lf 8855473075661373751336) (lf 64325524299797) (lf 64325524299797)) (node (lf 1135030266232471708) (lf 1044916484389896200) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2040055) (lf 103358119936032) (lf 2040055) (lf 2040055))) (node (node (lf 981886983818403986) (lf 9371756720948718764056) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9224227824150620029082) (lf 8265105220901695832128) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13134604255219359170596) (lf 1071960072789655560) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 115457101795695841518534718) (lf 1044925280483147812) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351717) (lf 8855193845887406506012) (lf 1351717) (lf 1351717)) (node (lf 70922862567457) (lf 846775146168942612) (lf 70922862567457) (lf 70922862567457)) (node (lf 136905372803273) (lf 8707628896098669903892) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326217) (lf 990885382684540970) (lf 3326217) (lf 3326217))) (node (node (lf 1417261) (lf 7379472340983537303592) (lf 1417261) (lf 1417261)) (node (lf 16443416725) (lf 122057803939888) (lf 16443416725) (lf 16443416725)) (node (lf 62129856913457) (lf 8781388854094412939290) (lf 62129856913457) (lf 62129856913457)) (node (lf 3293511) (lf 891816086218522684) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286739) (lf 3277151) (lf 8191345264005464424508) (lf 286739)) (node (lf 130304812884133) (lf 8264952085320225423400) (lf 130304812884133) (lf 130304812884133)) (node (lf 66526426882121) (lf 1153057306910392380) (lf 66526426882121) (lf 66526426882121)) (node (lf 140753663541480) (lf 9445579727140221845530) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 810733705035423890) (lf 8264852997332330070040) (lf 1062971565098647640) (lf 810733705035423890)) (node (lf 2023609) (lf 9297996777246626889772) (lf 2023609) (lf 2023609)) (node (lf 1144037465621479582) (lf 5905842184) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 8389615675) (lf 990900775847247904) (lf 8389615675) (lf 8389615675))) (node (node (lf 14832345237) (lf 7896161310237346398232) (lf 14832345237) (lf 14832345237)) (node (lf 68723570810909) (lf 8855446078252865290324) (lf 68723570810909) (lf 68723570810909)) (node (lf 57731273252903) (lf 130849266401288) (lf 57731273252903) (lf 57731273252903)) (node (lf 70926889590897) (lf 990882084149657636) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 125906229502117) (lf 8855337961075482624028) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007083520135) (lf 12012879904) (lf 127007083520135) (lf 127007083520135)) (node (lf 13429788193594314358828) (lf 8117459186528457113620) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3293473) (lf 103359462211632) (lf 3293473) (lf 3293473)))) (node (node (node (lf 13355901063) (lf 3309933) (lf 999907975236288582) (lf 13355901063)) (node (lf 1071961176664260774) (lf 7822284270745919422504) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832853203) (lf 129754385449040) (lf 14832853203) (lf 14832853203)) (node (lf 2056403) (lf 8707854079378573721626) (lf 2056403) (lf 2056403))) (node (node (lf 14429642887) (lf 6420241640352802766872) (lf 8707908159957497610334) (lf 14429642887)) (node (lf 4362543129) (lf 8486340039101441851438) (lf 4362543129) (lf 4362543129)) (node (lf 53332555800609) (lf 1062939679260966920) (lf 53332555800609) (lf 53332555800609)) (node (lf 114852675792889672658419772) (lf 130849266401312) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 999903581552459926) (lf 8855464059666025971736) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100905971885) (lf 9298276037806919712880) (lf 139100905971885) (lf 139100905971885)) (node (lf 66527500755045) (lf 1153052355081388040) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304358904001) (lf 8560289139485441769508) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 26940786647049) (lf 6862945487022662680606) (lf 26940786647049) (lf 26940786647049)) (node (lf 57730333745161) (lf 1112497970618089508) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 8191345242015231868948) (lf 1957999) (lf 1957999)) (node (lf 3457327) (lf 5906235440) (lf 3457327) (lf 3457327)))) (node (node (node (lf 5570207763) (lf 3539321) (lf 8781650087062056714310) (lf 5570207763)) (node (lf 434227) (lf 8265105207707556298792) (lf 434227) (lf 434227)) (node (lf 139103322218715) (lf 1112518865231642718) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712114389) (lf 1062939679260966944) (lf 16712114389) (lf 16712114389))) (node (node (lf 10404224882845128286226) (lf 8855220865286147522584) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33539064422427) (lf 8486403092794760036404) (lf 33539064422427) (lf 33539064422427)) (node (lf 15772459235) (lf 122052099309576) (lf 15772459235) (lf 15772459235)) (node (lf 139104127525053) (lf 765702099828031524) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1335331) (lf 9150296715071022415900) (lf 1335331) (lf 1335331)) (node (lf 12953575611) (lf 12013207560) (lf 12953575611) (lf 12953575611)) (node (lf 128108608659625) (lf 7305649324896429572116) (lf 128108608659625) (lf 128108608659625)) (node (lf 3195139) (lf 846770193803214890) (lf 3195139) (lf 3195139))) (node (node (lf 1342104577880981547) (lf 9297996769550045495326) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14698569875) (lf 990890335721455658) (lf 14698569875) (lf 14698569875)) (node (lf 1144046262788374758) (lf 84668301180954) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3359035) (lf 1071977664975962160) (lf 3359035) (lf 3359035)))) (node (node (node (lf 46732801187861) (lf 6641530511643681980440) (lf 1044957166320730192) (lf 46732801187861)) (node (lf 103916265447589) (lf 9372026945722454507560) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825498701855) (lf 738675003700232200) (lf 69825498701855) (lf 69825498701855)) (node (lf 2039929) (lf 120952453464096) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477275) (lf 8855274908481676066840) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738222026805) (lf 9298167925027583557696) (lf 35738222026805) (lf 35738222026805)) (node (lf 128108474425509) (lf 990900775847247880) (lf 128108474425509) (lf 128108474425509)) (node (lf 140203773386943) (lf 7305757420083579682852) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 55528357437477) (lf 6862972507520915324956) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197728441) (lf 990890334245060628) (lf 141300197728441) (lf 141300197728441)) (node (lf 9150666052579048063144) (lf 81369766428692) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227925) (lf 1071950177185169450) (lf 3227925) (lf 3227925))) (node (node (lf 33538124898341) (lf 8855211866882985787432) (lf 33538124898341) (lf 33538124898341)) (node (lf 48934106488855) (lf 140749501890608) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926084186217) (lf 8707628899397204787226) (lf 70926084186217) (lf 70926084186217)) (node (lf 3244369) (lf 8707755018878469062716) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335443) (lf 3375461) (lf 9445723861019995635772) (lf 1335443)) (node (lf 1433647) (lf 9297969753449839362088) (lf 1433647) (lf 1433647)) (node (lf 66526963769429) (lf 1112511167039520838) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007699) (lf 8560181047596826542106) (lf 1007699) (lf 1007699))) (node (node (lf 954862087519273109) (lf 6641584554839210524696) (lf 1153049056546455640) (lf 954862087519273109)) (node (lf 1564839) (lf 8486403088396713525292) (lf 1564839) (lf 1564839)) (node (lf 53332690051161) (lf 129749620097032) (lf 53332690051161) (lf 53332690051161)) (node (lf 16980599003) (lf 1071965570347876384) (lf 16980599003) (lf 16980599003))) (node (node (lf 1302559) (lf 8265105198911463276568) (lf 1302559) (lf 1302559)) (node (lf 106115557187741) (lf 9150612004428334268512) (lf 106115557187741) (lf 106115557187741)) (node (lf 131407277777123) (lf 1062970465587003400) (lf 131407277777123) (lf 131407277777123)) (node (lf 70926889525313) (lf 1071946878650286116) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1026919682631049378) (lf 8486511165991677591580) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 126457260597382) (lf 12013142048) (lf 126457260597382) (lf 126457260597382)) (node (lf 139104127639781) (lf 8781541973183208931348) (lf 139104127639781) (lf 139104127639781)) (node (lf 3227941) (lf 1044938474622779440) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205152082650513412) (lf 3309935) (lf 1153030364848586822) (lf 9740205152082650513412)) (node (lf 35737416622121) (lf 9298023796645367906344) (lf 35737416622121) (lf 35737416622121)) (node (lf 16846151899) (lf 140749501890640) (lf 16846151899) (lf 16846151899)) (node (lf 1728691) (lf 8707863086577828479002) (lf 1728691) (lf 1728691))) (node (node (lf 48929945329673) (lf 7379472332187444281368) (lf 9445795937305731367006) (lf 48929945329673)) (node (lf 12953526453) (lf 8855446057362144362542) (lf 12953526453) (lf 12953526453)) (node (lf 70925010280529) (lf 93463857414152) (lf 70925010280529) (lf 70925010280529)) (node (lf 141304224768189) (lf 1062970465587003424) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 35736342749209) (lf 9150666008041444212760) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401697948) (lf 98416222961672) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 66527500754985) (lf 8117261028144852451348) (lf 66527500754985) (lf 66527500754985)) (node (lf 141304224686273) (lf 8707908128071660404772) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 89464347826477860678582308) (lf 9150341752166807830558) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1917146) (lf 135800692604964) (lf 1917146) (lf 1917146)) (node (lf 1648379043718676526) (lf 9445723839029763080212) (lf 1648379043718676526) (lf 1648379043718676526)) (node (lf 3244337) (lf 129749620490288) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134659219) (lf 3391869) (lf 9445795924111591833670) (lf 10134659219)) (node (lf 1482931) (lf 8486511172588747358248) (lf 1482931) (lf 1482931)) (node (lf 139103322218709) (lf 81366008102920) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549813) (lf 846770192460890144) (lf 16980549813) (lf 16980549813))) (node (node (lf 87421711769747) (lf 7379508360984463310872) (lf 87421711769747) (lf 87421711769747)) (node (lf 94905178124558541550665754) (lf 8265006138411358617658) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15772442787) (lf 140746078683144) (lf 15772442787) (lf 15772442787)) (node (lf 9445872513899808129212) (lf 8560054952304818077732) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2886000675) (lf 6862945485923151052828) (lf 2886000675) (lf 2886000675)) (node (lf 12819325103) (lf 127555362160648) (lf 12819325103) (lf 12819325103)) (node (lf 136904835915977) (lf 8191093040436098662420) (lf 136904835915977) (lf 136904835915977)) (node (lf 3514795) (lf 891806190077001770) (lf 3514795) (lf 3514795))) (node (node (lf 102815948431523) (lf 9150593953745941037086) (lf 102815948431523) (lf 102815948431523)) (node (lf 64327403610133) (lf 108863664209968) (lf 64327403610133) (lf 64327403610133)) (node (lf 1144045712696983726) (lf 1062934181702795290) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3309885) (lf 1153043558988234800) (lf 3309885) (lf 3309885)))) (node (node (node (lf 83418980840614172431630340) (lf 7822122132363240767512) (lf 1062977062656868432) (lf 83418980840614172431630340)) (node (lf 134702859460773) (lf 8264925065921484406828) (lf 134702859460773) (lf 134702859460773)) (node (lf 1576329145255452702) (lf 84667764260872) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 113643749955258445950812216) (lf 130849266073632) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51131384569883) (lf 7896071238244798824472) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504365) (lf 9372026958916594040896) (lf 33539064504365) (lf 33539064504365)) (node (lf 134706081112293) (lf 1071965570347876360) (lf 134706081112293) (lf 134706081112293)) (node (lf 9445881518900173848766) (lf 8560136017098110894116) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88255274414894044227608610) (lf 8264952078723155656732) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140750441922744) (lf 135800021057562) (lf 140750441922744) (lf 140750441922744)) (node (lf 16846266603) (lf 1062930883168043028) (lf 16846266603) (lf 16846266603)) (node (lf 3490073) (lf 1153014971685863466) (lf 3490073) (lf 3490073))) (node (node (lf 59926672416805) (lf 6641611585233067819048) (lf 59926672416805) (lf 59926672416805)) (node (lf 122609976631447) (lf 103366106153020) (lf 122609976631447) (lf 122609976631447)) (node (lf 70926084186161) (lf 84668301312026) (lf 70926084186161) (lf 70926084186161)) (node (lf 3490133) (lf 990895278289190972) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 2483200005) (lf 3359079) (lf 8707908141265799938108) (lf 2483200005)) (node (lf 91277957943850287122169894) (lf 8264979106917989695528) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 66526963769417) (lf 12013207632) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056437) (lf 999883785980477466) (lf 2056437) (lf 2056437))) (node (node (lf 10268893331) (lf 7822176175558769311768) (lf 8707863122861712195676) (lf 10268893331)) (node (lf 2023591) (lf 9150539918246993887276) (lf 2023591) (lf 2023591)) (node (lf 53332690018385) (lf 90163174998024) (lf 53332690018385) (lf 53332690018385)) (node (lf 17114816699) (lf 122052099571744) (lf 17114816699) (lf 17114816699))) (node (node (lf 86441664369572614550798358) (lf 9298122867041077215256) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 103916399599773) (lf 9372026976508780085344) (lf 103916399599773) (lf 103916399599773)) (node (lf 131407143526599) (lf 1062971565098647560) (lf 131407143526599) (lf 131407143526599)) (node (lf 70926620958785) (lf 1062939679261392932) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 6912598055) (lf 9371954881531346681884) (lf 6912598055) (lf 6912598055)) (node (lf 57729796874311) (lf 135805256138784) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057823917) (lf 1044916484390387732) (lf 132507057823917) (lf 132507057823917)) (node (lf 3162411) (lf 108857020432432) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1417373) (lf 3473779) (lf 1071965570348023878) (lf 1417373)) (node (lf 62126769446957) (lf 8486403086197690269736) (lf 62126769446957) (lf 62126769446957)) (node (lf 9224371956933029675162) (lf 135804450734168) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121131109) (lf 90163174998048) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268885140) (lf 8412490000317058220056) (lf 9445804950002544263272) (lf 10268885140)) (node (lf 12953526441) (lf 9150422829054728552500) (lf 12953526441) (lf 12953526441)) (node (lf 141302345490653) (lf 1044928579017981960) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224719069) (lf 1062971565098647584) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 53328528777241) (lf 9372062965723380514840) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592315) (lf 98417296834568) (lf 4362592315) (lf 4362592315)) (node (lf 66527500738601) (lf 846758097832902676) (lf 66527500738601) (lf 66527500738601)) (node (lf 141303419248833) (lf 9445795905419894161444) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1044936279962468516) (lf 7084360459103108497438) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1513271053890756680) (lf 1044933530847346724) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507192090799) (lf 8781713109969049321492) (lf 132507192090799) (lf 132507192090799)) (node (lf 3391797) (lf 122052099637296) (lf 3391797) (lf 3391797)))) (node (node (node (lf 14161207443) (lf 3383707) (lf 129749620555856) (lf 14161207443)) (node (lf 1482805) (lf 9371954888128416448552) (lf 1482805) (lf 1482805)) (node (lf 1135030266232520916) (lf 846758097832804360) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 991351) (lf 990885382684229664) (lf 991351) (lf 991351))) (node (node (lf 120409073868947) (lf 8412526029114077249560) (lf 120409073868947) (lf 120409073868947)) (node (lf 138001394393243) (lf 9150620990736868098106) (lf 138001394393243) (lf 138001394393243)) (node (lf 59930430971941) (lf 990895278289027080) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023726687) (lf 90165322580004) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 11476983971) (lf 7895963154052764991516) (lf 11476983971) (lf 11476983971)) (node (lf 17114325151) (lf 140754065293320) (lf 17114325151) (lf 17114325151)) (node (lf 132506789388457) (lf 9445471637450629873684) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211529) (lf 8560181056392919564330) (lf 3211529) (lf 3211529))) (node (node (lf 1053937981860438178) (lf 6420241649148895789096) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14295916693) (lf 12013207600) (lf 14295916693) (lf 14295916693)) (node (lf 62129856946257) (lf 738675006653104154) (lf 62129856946257) (lf 62129856946257)) (node (lf 3162439) (lf 1071986461069115440) (lf 3162439) (lf 3162439)))) (node (node (node (lf 99516071190675) (lf 8855139800492854706200) (lf 1153051255569743952) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 7379508371979579588652) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 140202833862871) (lf 1062934181702746120) (lf 140202833862871) (lf 140202833862871)) (node (lf 141303956185273) (lf 103359999082528) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51131384569877) (lf 8855301930079440338968) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860061) (lf 8265105225299742343240) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241445) (lf 122052099571720) (lf 15638241445) (lf 15638241445)) (node (lf 70927023841377) (lf 891802892078989348) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 95119098552483) (lf 9150422815860589019164) (lf 95119098552483) (lf 95119098552483)) (node (lf 1736904) (lf 135800021188634) (lf 1736904) (lf 1736904)) (node (lf 16040943787) (lf 846758099175309332) (lf 16040943787) (lf 16040943787)) (node (lf 3277083) (lf 8781641064469639168042) (lf 3277083) (lf 3277083))) (node (node (lf 11068532865973856059428) (lf 8412499016312405999656) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1108003719927611542) (lf 135802303217724) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 62129454063665) (lf 1071941381091885082) (lf 62129454063665) (lf 62129454063665)) (node (lf 3227993) (lf 1071960072789819452) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 286725) (lf 3162463) (lf 1062952873400926268) (lf 286725)) (node (lf 130304812884139) (lf 6862999535715749363752) (lf 130304812884139) (lf 130304812884139)) (node (lf 53332287348809) (lf 1062952878165819452) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303419347177) (lf 8560136011600552755226) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 117108525703317) (lf 6862900447727854010392) (lf 1071977664975962200) (lf 117108525703317)) (node (lf 1564857) (lf 7084387488397454164012) (lf 1564857) (lf 1564857)) (node (lf 140202699612319) (lf 103358119804936) (lf 140202699612319) (lf 140202699612319)) (node (lf 1153058410315186360) (lf 1153024867290284064) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14832345243) (lf 8265042148516679974936) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311917) (lf 9298239987019668127816) (lf 68723839311917) (lf 68723839311917)) (node (lf 9003074085041039229092) (lf 120952453791752) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70927023743073) (lf 8781541981979301953572) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 99517413531813) (lf 8855301932278463594524) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468229558448218118) (lf 1062947928685772826) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 68727060930661) (lf 8781496937186935144468) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211553) (lf 9445795908718429044778) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1237127) (lf 3309929) (lf 9445804925813288452156) (lf 1237127)) (node (lf 16040452267) (lf 9297996775047603634216) (lf 16040452267) (lf 16040452267)) (node (lf 103972048137830297584074776) (lf 135804584968272) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023635) (lf 990876586591584282) (lf 2023635) (lf 2023635))) (node (node (lf 14429642899) (lf 9150341748868272947224) (lf 9445777921807710224476) (lf 14429642899)) (node (lf 3825639465) (lf 9298167914032467279916) (lf 3825639465) (lf 3825639465)) (node (lf 70925010329633) (lf 990882084149297160) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889492541) (lf 120952453791776) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 122608365592731) (lf 9298167903037351002136) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557073053) (lf 9150621013826612281444) (lf 106115557073053) (lf 106115557073053)) (node (lf 9076870068535266164902) (lf 1153049056546455560) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304359002305) (lf 8707854084876131860516) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11745419399) (lf 9372062967922403770396) (lf 11745419399) (lf 11745419399)) (node (lf 57730333810761) (lf 806237802793877540) (lf 57730333810761) (lf 57730333810761)) (node (lf 1135039063399415980) (lf 1044916484390453268) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3326251) (lf 1062958370958917680) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11678236806) (lf 3449251) (lf 9445723866517553774662) (lf 11678236806)) (node (lf 11216124835161333678124) (lf 8855392010868080934952) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 68725718556701) (lf 1112518865097424988) (lf 68725718556701) (lf 68725718556701)) (node (lf 7852564533) (lf 990882084149297184) (lf 7852564533) (lf 7852564533))) (node (node (lf 32437673631771) (lf 6862972505321892069400) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622809) (lf 9298023803242437673012) (lf 16711622809) (lf 16711622809)) (node (lf 17181712604) (lf 5369102344) (lf 17181712604) (lf 17181712604)) (node (lf 139104664527069) (lf 1071986461069115424) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10625756967207516225564) (lf 7895918118056491204636) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341883) (lf 135802974158856) (lf 8523341883) (lf 8523341883)) (node (lf 132506789404901) (lf 6272631656766815633428) (lf 132506789404901) (lf 132506789404901)) (node (lf 9482770504547611443392) (lf 1044928579018031146) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 32438613270563) (lf 8264979101420431556638) (lf 32438613270563) (lf 32438613270563)) (node (lf 14295916691) (lf 1112497971020742698) (lf 14295916691) (lf 14295916691)) (node (lf 131407411994799) (lf 846761396367786010) (lf 131407411994799) (lf 131407411994799)) (node (lf 3408183) (lf 999920069864292400) (lf 3408183) (lf 3408183)))) (node (node (node (lf 29139004497941) (lf 5829873772398985314328) (lf 1062970465587003472) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 9150620980841263448104) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1826911) (lf 1062930883167813640) (lf 1826911) (lf 1826911)) (node (lf 2089207) (lf 108856349163552) (lf 2089207) (lf 2089207))) (node (node (lf 981886983952621714) (lf 7084387477402337886232) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9224218816401005428890) (lf 8412724209487914467392) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13134604257418583777316) (lf 1153024867290284040) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 141304358887647) (lf 1062939679261065252) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 29139809902627) (lf 9150341751067296202780) (lf 29139809902627) (lf 29139809902627)) (node (lf 35737953509409) (lf 98416223453204) (lf 35737953509409) (lf 35737953509409)) (node (lf 136905372803241) (lf 846758097833033748) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391763) (lf 999892582073499690) (lf 3391763) (lf 3391763))) (node (node (lf 26941055131685) (lf 8264916056523206393896) (lf 26941055131685) (lf 26941055131685)) (node (lf 1098999269653364884) (lf 135804584968240) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926084202577) (lf 9445471640749164757018) (lf 70926084202577) (lf 70926084202577)) (node (lf 3342663) (lf 8117459208518689669180) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1161947396767268868) (lf 3318163) (lf 8560280145480326545468) (lf 1161947396767268868)) (node (lf 15906218149) (lf 8412526037910170271784) (lf 15906218149) (lf 15906218149)) (node (lf 48934106505241) (lf 108863664291910) (lf 48934106505241) (lf 48934106505241)) (node (lf 140753663525096) (lf 891797393983979546) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 954848893111279762) (lf 8412426949922274918424) (lf 1153043558988234840) (lf 954848893111279762)) (node (lf 1564851) (lf 8265006130714777223212) (lf 1564851) (lf 1564851)) (node (lf 1144037465621446814) (lf 120952453333000) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 8523833403) (lf 999907975236206624) (lf 8523833403) (lf 8523833403))) (node (node (lf 121508719730837) (lf 8265096191712208519192) (lf 121508719730837) (lf 121508719730837)) (node (lf 95507501207548606221221916) (lf 9150593983432754987092) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 61029808365639) (lf 140746079010824) (lf 61029808365639) (lf 61029808365639)) (node (lf 70926889590881) (lf 999889283538616356) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 810742502202319010) (lf 8265105201110486532124) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 127008023044231) (lf 16576282656) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057873125) (lf 8191246162823429537812) (lf 132507057873125) (lf 132507057873125)) (node (lf 3326241) (lf 103359999082544) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13356032135) (lf 3162479) (lf 1044943972181082182) (lf 13356032135)) (node (lf 26941189365801) (lf 8265006128515753967656) (lf 26941189365801) (lf 26941189365801)) (node (lf 16846135515) (lf 135805524607056) (lf 16846135515) (lf 16846135515)) (node (lf 2056371) (lf 8781641055673546145818) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 6641602569237720039448) (lf 8781695136252470034526) (lf 1253401)) (node (lf 8120705081) (lf 9150422825756193669166) (lf 8120705081) (lf 8120705081)) (node (lf 70925010313297) (lf 1153011673150554120) (lf 70925010313297) (lf 70925010313297)) (node (lf 114852675792889672658288700) (lf 140746079010848) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 18144022470681) (lf 9150611964845915668504) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100905971869) (lf 9372063014101892137072) (lf 139100905971869) (lf 139100905971869)) (node (lf 57731273498665) (lf 693635708623208468) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304358772929) (lf 8707863092075386617892) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 57727649128485) (lf 7084306415907579953182) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638012103) (lf 98417297195044) (lf 15638012103) (lf 15638012103)) (node (lf 62129856897071) (lf 8560280123490093989908) (lf 62129856897071) (lf 62129856897071)) (node (lf 3522863) (lf 120952453726256) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1812127763) (lf 3187075) (lf 8707908146763358076998) (lf 1812127763)) (node (lf 483379) (lf 8855401018067335692328) (lf 483379) (lf 483379)) (node (lf 139103053766869) (lf 1112518865902731368) (lf 139103053766869) (lf 139103053766869)) (node (lf 16712114357) (lf 1071946878649925664) (lf 16712114357) (lf 16712114357))) (node (node (lf 1270031589472165906) (lf 9150368770466037219352) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 34638576050203) (lf 8855337974269622157364) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 127550328537096) (lf 15369789603) (lf 15369789603)) (node (lf 9445872513900345131228) (lf 7305676355290286866468) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2617548835) (lf 9371657643955939688476) (lf 2617548835) (lf 2617548835)) (node (lf 12953575599) (lf 120958292295688) (lf 12953575599) (lf 12953575599)) (node (lf 136905372803303) (lf 738671708118220820) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227907) (lf 846770194340085802) (lf 3227907) (lf 3227907))) (node (node (lf 1342104577746755618) (lf 8265006123018195828766) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 981902380739747986) (lf 1112510065648828458) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1080995317913796782) (lf 990876586591125530) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3522875) (lf 1153042459476590640) (lf 3522875) (lf 3522875)))) (node (node (node (lf 83417800140907063963435012) (lf 6862891440528599253016) (lf 1062971565098647632) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 9298275998224501112872) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825364418591) (lf 84665616777224) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926621024345) (lf 122052099309600) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 51129505521691) (lf 9150422813661565763608) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738222026797) (lf 9371954901322555981888) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906676963) (lf 999907975236206600) (lf 15906676963) (lf 15906676963)) (node (lf 9445881521099734106334) (lf 846766895268331556) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528894308389) (lf 6862999529118679597084) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115624304824) (lf 1062947928283119636) (lf 106115624304824) (lf 106115624304824)) (node (lf 9150634525732254580904) (lf 990873288056373268) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3277077) (lf 1153014971685797930) (lf 3277077) (lf 3277077))) (node (node (lf 59926403964965) (lf 9150359772062875484200) (lf 59926403964965) (lf 59926403964965)) (node (lf 52232641372183) (lf 140754065293360) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129722695761) (lf 846761396367917082) (lf 62129722695761) (lf 62129722695761)) (node (lf 3260753) (lf 8781541995173441486908) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 10872832134) (lf 3391845) (lf 8560289152679581302844) (lf 10872832134)) (node (lf 26941189349415) (lf 9371756729744811786280) (lf 26941189349415) (lf 26941189349415)) (node (lf 53332287332377) (lf 1112516664597741638) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007667) (lf 8707755000186771390490) (lf 1007667) (lf 1007667))) (node (node (lf 2080579607) (lf 6862945483724127797272) (lf 1071986461069115480) (lf 2080579607)) (node (lf 1564823) (lf 8855337969871575646252) (lf 1564823) (lf 1564823)) (node (lf 53332690051153) (lf 130849265942536) (lf 53332690051153) (lf 53332690051153)) (node (lf 16980598971) (lf 1153030364848504864) (lf 16980598971) (lf 16980598971))) (node (node (lf 18144022454295) (lf 8412679151501408124952) (lf 18144022454295) (lf 18144022454295)) (node (lf 139101174472891) (lf 9150621011627589025888) (lf 139101174472891) (lf 139101174472891)) (node (lf 128108608643271) (lf 1071977664975962120) (lf 128108608643271) (lf 128108608643271)) (node (lf 70926889394241) (lf 1153011673150914596) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1026919682631073957) (lf 8855446047466539712540) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 126458200121478) (lf 16576544800) (lf 126458200121478) (lf 126458200121478)) (node (lf 130307900350637) (lf 81369766690836) (lf 130307900350637) (lf 130307900350637)) (node (lf 3260709) (lf 1062952873400696880) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760605869319544422404) (lf 3342703) (lf 990900775847395398) (lf 79791760605869319544422404)) (node (lf 62125695688745) (lf 9371810772940340330536) (lf 62125695688745) (lf 62125695688745)) (node (lf 14967070875) (lf 140754065293392) (lf 14967070875) (lf 14967070875)) (node (lf 9224480056518695862450) (lf 8707908122574102265882) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 48930482233353) (lf 7822194189957278826520) (lf 9445804944504986124382) (lf 48930482233353)) (node (lf 12416622761) (lf 7084387492795500675124) (lf 12416622761) (lf 12416622761)) (node (lf 53332287299617) (lf 93464394285064) (lf 53332287299617) (lf 53332287299617)) (node (lf 139105067180221) (lf 1071977664975962144) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 53328528793625) (lf 9298239960631389061144) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401632412) (lf 135799618306056) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 57731273269289) (lf 8707556838504631844884) (lf 57731273269289) (lf 57731273269289)) (node (lf 141304224555201) (lf 8781695104366632828964) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 128104447402149) (lf 7084324430306089467934) (lf 128104447402149) (lf 128104447402149)) (node (lf 761937) (lf 990890335318802468) (lf 761937) (lf 761937)) (node (lf 1648386740367253550) (lf 8560289130689348747284) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3260721) (lf 130849266335792) (lf 3260721) (lf 3260721)))) (node (node (node (lf 10403094675) (lf 3416479) (lf 120952453791824) (lf 10403094675)) (node (lf 1532083) (lf 8855446054063609479208) (lf 1532083) (lf 1532083)) (node (lf 123709890928797) (lf 738671705165299720) (lf 123709890928797) (lf 123709890928797)) (node (lf 16443547861) (lf 891806189405683744) (lf 16443547861) (lf 16443547861))) (node (node (lf 102815008792731) (lf 7822230218754297856024) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559979) (lf 8855301948771138011194) (lf 105016045559979) (lf 105016045559979)) (node (lf 1053968771944571042) (lf 891816085010481160) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 9335178535360133824700) (lf 9445498667844487168036) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11208532131) (lf 7084306414808068325404) (lf 11208532131) (lf 11208532131)) (node (lf 12819325087) (lf 135805256138760) (lf 12819325087) (lf 12819325087)) (node (lf 128108608430249) (lf 8560027921910960783380) (lf 128108608430249) (lf 128108608430249)) (node (lf 3547567) (lf 891806190613872682) (lf 3547567) (lf 3547567))) (node (node (lf 129205167038635) (lf 9298167906335885885470) (lf 129205167038635) (lf 129205167038635)) (node (lf 102762974726248130400632852) (lf 135802974158896) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 1071941381091754010) (lf 1974385) (lf 1974385)) (node (lf 3350935) (lf 1062977062656868400) (lf 3350935) (lf 3350935)))) (node (node (node (lf 83418980840616371454885892) (lf 7895909108658213191704) (lf 1071984262045827152) (lf 83418980840616371454885892)) (node (lf 134702859460757) (lf 8855220876281263800364) (lf 134702859460757) (lf 134702859460757)) (node (lf 123710025195735) (lf 990876586591076360) (lf 123710025195735) (lf 123710025195735)) (node (lf 113643491687329514818043960) (lf 140746078683168) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 33537319477269) (lf 8265006119719660945432) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064504349) (lf 9298276011418640646208) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906709733) (lf 1153030364848504840) (lf 15906709733) (lf 15906709733)) (node (lf 2105473) (lf 8707709969688055742500) (lf 2105473) (lf 2105473))) (node (node (lf 88255274378863047984037892) (lf 7084387479601361141788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441906360) (lf 1112479278249050138) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906726059) (lf 1071938082557001748) (lf 15906726059) (lf 15906726059)) (node (lf 3162395) (lf 8191345254109859774506) (lf 3162395) (lf 3162395))) (node (node (lf 59927477755949) (lf 6862972514117985091624) (lf 59927477755949) (lf 59927477755949)) (node (lf 122609976533143) (lf 103362079621180) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129722499121) (lf 990876586591256602) (lf 62129722499121) (lf 62129722499121)) (node (lf 3359063) (lf 999902477678149692) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1105927) (lf 3408231) (lf 8781695117560772362300) (lf 1105927)) (node (lf 11142328850567662002214) (lf 8412553059507934543912) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 53332287234073) (lf 16576610384) (lf 53332287234073) (lf 53332287234073)) (node (lf 2007267) (lf 1044919782925271066) (lf 2007267) (lf 2007267))) (node (node (lf 10671562903) (lf 8264898033328603856920) (lf 8781650099156684619868) (lf 10671562903)) (node (lf 2023575) (lf 9150548925446248644652) (lf 2023575) (lf 2023575)) (node (lf 70925010329689) (lf 846766893925957640) (lf 70925010329689) (lf 70925010329689)) (node (lf 16846250171) (lf 127550328799264) (lf 16846250171) (lf 16846250171))) (node (node (lf 10551960982613777399830) (lf 8412724187497681911832) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139100906021037) (lf 9298276029010826690656) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407143297191) (lf 1071978764487606280) (lf 131407143297191) (lf 131407143297191)) (node (lf 70926084087873) (lf 1071946878650351652) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 11745435815) (lf 8486529180390187106332) (lf 11745435815) (lf 11745435815)) (node (lf 44535120453641) (lf 129754385448992) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104396091565) (lf 1062930883168305172) (lf 139104396091565) (lf 139104396091565)) (node (lf 3195179) (lf 108857557303344) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409180) (lf 3252619) (lf 8191345269503022563398) (lf 1409180)) (node (lf 62126769446953) (lf 8855337967672552390696) (lf 62126769446953) (lf 62126769446953)) (node (lf 1810525) (lf 135805256138840) (lf 1810525) (lf 1810525)) (node (lf 8121131093) (lf 846766893925957664) (lf 8121131093) (lf 8121131093))) (node (node (lf 101165338640532) (lf 8855211858086892765208) (lf 9445804952201567518828) (lf 101165338640532)) (node (lf 12953526425) (lf 9297996781644673400884) (lf 12953526425) (lf 12953526425)) (node (lf 140752589668572) (lf 1062942977795899400) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224719037) (lf 1153043558988234784) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 53330676293661) (lf 9372080980121890029592) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592303) (lf 135800692178952) (lf 4362592303) (lf 4362592303)) (node (lf 66528037642281) (lf 81369229426708) (lf 66528037642281) (lf 66528037642281)) (node (lf 9482770506747171700960) (lf 891806189405732906) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 127554691580068) (lf 8264952079822667284510) (lf 127554691580068) (lf 127554691580068)) (node (lf 5839167571) (lf 1112516662316040228) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735783) (lf 9445804903823055896596) (lf 140203907735783) (lf 140203907735783)) (node (lf 3473717) (lf 127550328864816) (lf 3473717) (lf 3473717)))) (node (node (node (lf 14161240211) (lf 3408255) (lf 130849266401360) (lf 14161240211)) (node (lf 33538930286629) (lf 8486529186987256873000) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008927827197329564) (lf 891794094777597960) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1040503) (lf 1044928579017981984) (lf 1040503) (lf 1040503))) (node (node (lf 837756402579759250) (lf 8855247886883911794712) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 138001260044443) (lf 9298276008120105762874) (lf 138001260044443) (lf 138001260044443)) (node (lf 64328745918501) (lf 999902477677985800) (lf 64328745918501) (lf 64328745918501)) (node (lf 115457138711704186634747966) (lf 90165859450916) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15235080355) (lf 8264898035527627112476) (lf 15235080355) (lf 15235080355)) (node (lf 1581121) (lf 98416223059988) (lf 1581121) (lf 1581121)) (node (lf 136904835899593) (lf 765693303735009300) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227913) (lf 8707755008982864412714) (lf 3227913) (lf 3227913))) (node (node (lf 1053944579064430763) (lf 6641602578033813061672) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16443482325) (lf 16576610352) (lf 16443482325) (lf 16443482325)) (node (lf 62129856946225) (lf 8117306067439661121562) (lf 62129856946225) (lf 62129856946225)) (node (lf 3211591) (lf 1153051255569743920) (lf 3211591) (lf 3211591)))) (node (node (node (lf 117108257235091) (lf 9150287705672744402968) (lf 1153052355081388112) (lf 117108257235091)) (node (lf 9002839869819446395028) (lf 8264952087519248678956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123710025162911) (lf 1153006175592333320) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153058410315284712) (lf 999902477677985824) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537361557) (lf 9150449835259330035736) (lf 10537361557) (lf 10537361557)) (node (lf 35738221977645) (lf 8855401035659521736776) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443613413) (lf 127550328799240) (lf 16443613413) (lf 16443613413)) (node (lf 70927023841345) (lf 8117459195324550135844) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 125905424130211) (lf 9297996768450533867548) (lf 125905424130211) (lf 125905424130211)) (node (lf 1867976) (lf 846775146571595802) (lf 1867976) (lf 1867976)) (node (lf 15772442795) (lf 846758099712180244) (lf 15772442795) (lf 15772442795)) (node (lf 3293467) (lf 8560289142783976652842) (lf 3293467) (lf 3293467))) (node (node (lf 103915460059301) (lf 8486285992607378423848) (lf 103915460059301) (lf 103915460059301)) (node (lf 1108007568553853078) (lf 990895284127760444) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926083956785) (lf 1153006175592513562) (lf 70926083956785) (lf 70926083956785)) (node (lf 3277145) (lf 1153024867290447932) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155655) (lf 3211615) (lf 1071960072789884988) (lf 155655)) (node (lf 15906218155) (lf 7084360464600666636328) (lf 15906218155) (lf 15906218155)) (node (lf 66526963769431) (lf 1112518862949941308) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507124990184) (lf 8707709964190497603610) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117110136316053) (lf 7084261376612771282968) (lf 1153042459476590680) (lf 117110136316053)) (node (lf 1515687) (lf 7379535393577343860780) (lf 1515687) (lf 1515687)) (node (lf 1144037465621479638) (lf 108856349032456) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2056315) (lf 108857020432416) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730843) (lf 8855337958876459368472) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311901) (lf 8265105231896812109908) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 127550328864776) (lf 1892455) (lf 1892455)) (node (lf 70927023743041) (lf 9445624768634053771300) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 125905692598437) (lf 9150449837458353291292) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 98417296834592) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129722662957) (lf 9445579723841686962196) (lf 62129722662957) (lf 62129722662957)) (node (lf 3244321) (lf 9445804915917683802154) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3195245) (lf 108857557385286) (lf 1368199)) (node (lf 16040452263) (lf 9371783751342576058408) (lf 16040452263) (lf 16040452263)) (node (lf 103972048137830297449857048) (lf 127555362160720) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2023603) (lf 1062934181703254042) (lf 2023603) (lf 2023603))) (node (node (lf 10671546503) (lf 9297915701458217795608) (lf 8781713149551467921500) (lf 10671546503)) (node (lf 3825639449) (lf 6862999539014284247086) (lf 3825639449) (lf 3825639449)) (node (lf 53332555800657) (lf 999889283538255880) (lf 53332555800657) (lf 53332555800657)) (node (lf 70926889361469) (lf 122052099637280) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14966579351) (lf 9371954879332323426328) (lf 14966579351) (lf 14966579351)) (node (lf 139101174472877) (lf 9150666049822886068324) (lf 139101174472877) (lf 139101174472877)) (node (lf 1908841) (lf 1071986461069115400) (lf 1908841) (lf 1908841)) (node (lf 141304358969537) (lf 8781641061171104284708) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 15503581351) (lf 9372080982320913285148) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852041) (lf 846775147242684452) (lf 48933703852041) (lf 48933703852041)) (node (lf 1135037413930598572) (lf 1062930883168370708) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3457325) (lf 1071965570347876400) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204243) (lf 3473785) (lf 8560289158177139441734) (lf 1204243)) (node (lf 11216124835161333678120) (lf 9150539916047970631720) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12839492374438441811996) (lf 1112519964609069148) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980582645) (lf 999889283538255904) (lf 16980582645) (lf 16980582645))) (node (node (lf 32437539397651) (lf 7895990173451506008088) (lf 32437539397651) (lf 32437539397651)) (node (lf 9150449853405299277976) (lf 9371810779537410097204) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6913040483) (lf 5905973256) (lf 6913040483) (lf 6913040483)) (node (lf 139104664527037) (lf 1153051255569743904) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10625756967207516225560) (lf 8264852999531353325596) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4228243487) (lf 12013142024) (lf 4228243487) (lf 4228243487)) (node (lf 136904835916005) (lf 738671705970737172) (lf 136904835916005) (lf 136904835916005)) (node (lf 9482761497348356702400) (lf 1062942977795948586) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 32438747488291) (lf 8486340030305348829214) (lf 32438747488291) (lf 32438747488291)) (node (lf 14698602707) (lf 98417699848234) (lf 14698602707) (lf 14698602707)) (node (lf 140203773485231) (lf 891797393312579610) (lf 140203773485231) (lf 140203773485231)) (node (lf 3424567) (lf 1044956066809086000) (lf 3424567) (lf 3424567)))) (node (node (node (lf 46731190542357) (lf 6198808653873847435288) (lf 1071977664975962192) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 9150666016837537234984) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 69825498701911) (lf 1071938082556772360) (lf 69825498701911) (lf 69825498701911)) (node (lf 2023655) (lf 5369102368) (lf 2023655) (lf 2023655))) (node (node (lf 1286173) (lf 8264979098121896673304) (lf 1286173) (lf 1286173)) (node (lf 9224227823600260169882) (lf 8855446067257749012544) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 130307766132963) (lf 108857020432392) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358887615) (lf 1071946878650023972) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 29140078338083) (lf 9297915703657241051164) (lf 29140078338083) (lf 29140078338083)) (node (lf 70922862469153) (lf 81371847065620) (lf 70922862469153) (lf 70922862469153)) (node (lf 132506789159081) (lf 891794094777827348) (lf 132506789159081) (lf 132506789159081)) (node (lf 3178773) (lf 1044928579018293290) (lf 3178773) (lf 3178773))) (node (node (lf 33538393350187) (lf 8412490009113151242280) (lf 33538393350187) (lf 33538393350187)) (node (lf 1761367) (lf 129754385449008) (lf 1761367) (lf 1761367)) (node (lf 70926084202545) (lf 765696604417376282) (lf 70926084202545) (lf 70926084202545)) (node (lf 3178833) (lf 8191246184813662093372) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204359) (lf 3342687) (lf 8707854098070271393852) (lf 1204359)) (node (lf 15906349229) (lf 8855247895680004816936) (lf 15906349229) (lf 15906349229)) (node (lf 66526426882073) (lf 135802974240838) (lf 66526426882073) (lf 66526426882073)) (node (lf 958563) (lf 8117459189826991996954) (lf 958563) (lf 958563))) (node (node (lf 954862087250813074) (lf 6346436649659320827928) (lf 1062977062656868440) (lf 954862087250813074)) (node (lf 1466535) (lf 8855301941074556616748) (lf 1466535) (lf 1466535)) (node (lf 1144036915530088606) (lf 122052099178504) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 17114833147) (lf 1044943972181000224) (lf 17114833147) (lf 17114833147))) (node (node (lf 14832607389) (lf 8855392002071987912728) (lf 14832607389) (lf 14832607389)) (node (lf 95509714830349899919622172) (lf 8412724221582542372950) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 61029808136231) (lf 999920069864292360) (lf 61029808136231) (lf 61029808136231)) (node (lf 70926889590849) (lf 1044925280483409956) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1026915284316102818) (lf 9371909845535072895004) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 126458200129735) (lf 103366105989152) (lf 126458200129735) (lf 126458200129735)) (node (lf 139104396091627) (lf 8560181044298291658772) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178789) (lf 990895278289027120) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740061028098481635332) (lf 3244399) (lf 1062958370958999622) (lf 9740061028098481635332)) (node (lf 35737416622125) (lf 8855301938875533361192) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832853147) (lf 130853897093200) (lf 14832853147) (lf 14832853147)) (node (lf 1859795) (lf 9445723842328297963546) (lf 1859795) (lf 1859795))) (node (node (lf 18143619751945) (lf 6862963498122637312024) (lf 9445777922907221852254) (lf 18143619751945)) (node (lf 8120639529) (lf 8265006131814288850990) (lf 8120639529) (lf 8120639529)) (node (lf 53332555735073) (lf 846770192460890120) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224768237) (lf 999920069864292384) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 35736342749213) (lf 8855473066865280729112) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100905906333) (lf 9372081028500401651824) (lf 139100905906333) (lf 139100905906333)) (node (lf 66528037642343) (lf 693635709696950292) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304224751857) (lf 8781650068370359042084) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 57727112224777) (lf 8264898036627138740254) (lf 57727112224777) (lf 57727112224777)) (node (lf 15570903238) (lf 135800692539428) (lf 15570903238) (lf 15570903238)) (node (lf 69826438291503) (lf 8707854076080038838292) (lf 69826438291503) (lf 69826438291503)) (node (lf 3178801) (lf 122052099571760) (lf 3178801) (lf 3178801)))) (node (node (node (lf 5570256915) (lf 3219847) (lf 8781695123058330501190) (lf 5570256915)) (node (lf 417827) (lf 9150548923247225389096) (lf 417827) (lf 417827)) (node (lf 121510733455517) (lf 1153057310131617900) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980549861) (lf 1153011673150554144) (lf 16980549861) (lf 16980549861))) (node (node (lf 1270046982769180699) (lf 6862999526919656341528) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 67623924883483) (lf 8855446060660679245876) (lf 67623924883483) (lf 67623924883483)) (node (lf 15772475619) (lf 129749620228104) (lf 15772475619) (lf 15772475619)) (node (lf 9445872513900345131196) (lf 765702101975515172) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2885984291) (lf 6420223628153316507676) (lf 2885984291) (lf 2885984291)) (node (lf 12953575583) (lf 135804450734088) (lf 12953575583) (lf 12953575583)) (node (lf 132506789404873) (lf 738671708655091732) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293443) (lf 8117414162626811232298) (lf 3293443) (lf 3293443))) (node (node (lf 102816082665643) (lf 8412724190796216795166) (lf 102816082665643) (lf 102816082665643)) (node (lf 1744981) (lf 103366105989168) (lf 1744981) (lf 1744981)) (node (lf 1144046262788374702) (lf 999883785980084250) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3178813) (lf 1044957166320730160) (lf 3178813) (lf 3178813)))) (node (node (node (lf 83418980732527781374738436) (lf 7084252369413516525592) (lf 1071978764487606352) (lf 83418980732527781374738436)) (node (lf 101716973625493) (lf 9372062974519473537064) (lf 101716973625493) (lf 101716973625493)) (node (lf 1576329145255452758) (lf 846761396367736840) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 113643749955258445950943320) (lf 127550328537120) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 33537051025429) (lf 9297996766251510611992) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738222026781) (lf 9150666030031676768320) (lf 35738222026781) (lf 35738222026781)) (node (lf 130307497681061) (lf 1044943972181000200) (lf 130307497681061) (lf 130307497681061)) (node (lf 9445881521099734106302) (lf 846766895805202468) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 55528894341157) (lf 7084360458003596869660) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231151800) (lf 1112518860265586708) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040960235) (lf 999880487445331988) (lf 16040960235) (lf 16040960235)) (node (lf 3293461) (lf 990885382684606506) (lf 3293461) (lf 3293461))) (node (node (lf 59927477723179) (lf 9297933724652820332584) (lf 59927477723179) (lf 59927477723179)) (node (lf 103367511432038939215151126) (lf 1112497972228702268) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129722695729) (lf 891797393312710682) (lf 62129722695729) (lf 62129722695729)) (node (lf 3293521) (lf 9445624781828193304636) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1409359877) (lf 3457381) (lf 8707863105269526151228) (lf 1409359877)) (node (lf 34637904994347) (lf 7084387486198430908456) (lf 34637904994347) (lf 34637904994347)) (node (lf 66526426865737) (lf 1112518863621029958) (lf 66526426865737) (lf 66526426865737)) (node (lf 111830139851395718072385586) (lf 84668301574170) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838659603) (lf 7084306412609045069848) (lf 1153051255569743960) (lf 5838659603)) (node (lf 2023615) (lf 7896161321232462676012) (lf 2023615) (lf 2023615)) (node (lf 70925010329693) (lf 140746078552072) (lf 70925010329693) (lf 70925010329693)) (node (lf 17114816747) (lf 5906235424) (lf 17114816747) (lf 17114816747))) (node (node (lf 34636831121435) (lf 8855401009271242670104) (lf 34636831121435) (lf 34636831121435)) (node (lf 103916399665325) (lf 9150666047623862812768) (lf 103916399665325) (lf 103916399665325)) (node (lf 131407277777095) (lf 1153042459476590600) (lf 131407277777095) (lf 131407277777095)) (node (lf 70926621089889) (lf 990882084149723172) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 3154452519) (lf 9150593952646429409308) (lf 3154452519) (lf 3154452519)) (node (lf 1646665) (lf 120958292295712) (lf 1646665) (lf 1646665)) (node (lf 139104127639725) (lf 990873288056635412) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309861) (lf 1071960072789655600) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152083657170950) (lf 3482023) (lf 999907975236354118) (lf 9740205152083657170950)) (node (lf 62126769446959) (lf 7896107275837910876200) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569883) (lf 120952453791795) (lf 14698569883) (lf 14698569883)) (node (lf 2007157) (lf 9445777885523826507802) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107210772) (lf 7895981166252251250712) (lf 8781713156148537688168) (lf 84628054252200188107210772)) (node (lf 12416622745) (lf 8264979113515059462196) (lf 12416622745) (lf 12416622745)) (node (lf 70925010280481) (lf 990885382684229640) (lf 70925010280481) (lf 70925010280481)) (node (lf 139105067049149) (lf 1153042459476590624) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 53330676293663) (lf 9372026936926361485336) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298010295745849426076) (lf 12012748808) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 66528037642341) (lf 738671705165398036) (lf 66528037642341) (lf 66528037642341)) (node (lf 141303956250849) (lf 9445777891021384646692) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 128105521160357) (lf 8264916051025648255006) (lf 128105521160357) (lf 128105521160357)) (node (lf 893009) (lf 1112510065246175268) (lf 893009) (lf 893009)) (node (lf 132507192090855) (lf 8707863083279293595668) (lf 132507192090855) (lf 132507192090855)) (node (lf 3309873) (lf 140746078945328) (lf 3309873) (lf 3309873)))) (node (node (node (lf 14161191059) (lf 3539325) (lf 122052099637328) (lf 14161191059)) (node (lf 1466531) (lf 9150593959243499175976) (lf 1466531) (lf 1466531)) (node (lf 139103322218653) (lf 765693303332175880) (lf 139103322218653) (lf 139103322218653)) (node (lf 16443547829) (lf 93463857414176) (lf 16443547829) (lf 16443547829))) (node (node (lf 120409073885339) (lf 7896017195049270280216) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916399583387) (lf 9298023806540972556346) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 103359462211592) (lf 1876069) (lf 1876069)) (node (lf 9445872510601273245884) (lf 846766893926055972) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11476967587) (lf 7379454319987958022172) (lf 11476967587) (lf 11476967587)) (node (lf 17114325179) (lf 129754385448968) (lf 17114325179) (lf 17114325179)) (node (lf 136905372803301) (lf 8707601874500905631764) (lf 136905372803301) (lf 136905372803301)) (node (lf 3383707) (lf 8117459198623085019178) (lf 3383707) (lf 3383707))) (node (node (lf 102816082649251) (lf 9371954882630858309662) (lf 102816082649251) (lf 102816082649251)) (node (lf 14832804051) (lf 12013142064) (lf 14832804051) (lf 14832804051)) (node (lf 62129856946281) (lf 738675004505620506) (lf 62129856946281) (lf 62129856946281)) (node (lf 3522881) (lf 1071984262045827120) (lf 3522881) (lf 3522881)))) (node (node (node (lf 83418980840616371656237060) (lf 8264843990133075312664) (lf 1153049056546455632) (lf 83418980840616371656237060)) (node (lf 6936804533563976614036) (lf 6862999537914772619308) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 140202833862875) (lf 999883785980035080) (lf 140202833862875) (lf 140202833862875)) (node (lf 141303956283577) (lf 891816085010481184) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 51129505521685) (lf 8412580072309605793816) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570860085) (lf 9372062987713613070400) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307766132901) (lf 5906235400) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023841401) (lf 9445579732637779984420) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88255274414894044026257412) (lf 8264979100320919928860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15369674953) (lf 806237802122788890) (lf 15369674953) (lf 15369674953)) (node (lf 16040943843) (lf 1153002877057630228) (lf 16040943843) (lf 16040943843)) (node (lf 3195163) (lf 8560280135584721895466) (lf 3195163) (lf 3195163))) (node (node (lf 59927477723173) (lf 7084333443002902364200) (lf 59927477723173) (lf 59927477723173)) (node (lf 1108007568553951430) (lf 135802303152188) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926084153425) (lf 1044919782925008922) (lf 70926084153425) (lf 70926084153425)) (node (lf 3539287) (lf 1044938474622943292) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 2617319431) (lf 3457383) (lf 9445777904215524180028) (lf 2617319431)) (node (lf 11142328850567594852390) (lf 8486340035802906968104) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 66526963769369) (lf 120958292295760) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007251) (lf 1062934181703188506) (lf 2007251) (lf 2007251))) (node (node (lf 10268893319) (lf 8412471985918548705304) (lf 9445732885811436437596) (lf 10268893319)) (node (lf 9076653869361316282518) (lf 8412724198492798189612) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690018337) (lf 891802890870751240) (lf 53332690018337) (lf 53332690018337)) (node (lf 16846119099) (lf 129749620490272) (lf 16846119099) (lf 16846119099))) (node (node (lf 10671579287) (lf 8486511163792654336024) (lf 10671579287) (lf 10671579287)) (node (lf 139100906021021) (lf 9372063005305799114848) (lf 139100906021021) (lf 139100906021021)) (node (lf 9076870068535266394310) (lf 1153043558988234760) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304359002361) (lf 1153011673150980132) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 15503532199) (lf 9150611967044938924060) (lf 15503532199) (lf 15503532199)) (node (lf 57730333745223) (lf 129750358917152) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127590573) (lf 1071938082557263892) (lf 139104127590573) (lf 139104127590573)) (node (lf 3244331) (lf 990900775847247920) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1302663) (lf 3375481) (lf 8560280150977884684358) (lf 1302663)) (node (lf 11215908654132681343016) (lf 9298059825442386935848) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 68725987057749) (lf 135805524607064) (lf 68725987057749) (lf 68725987057749)) (node (lf 8121131061) (lf 891802890870751264) (lf 8121131061) (lf 8121131061))) (node (node (lf 12349284502) (lf 9150359763266782461976) (lf 12349284502) (lf 12349284502)) (node (lf 16711688377) (lf 7822284277342989189172) (lf 16711688377) (lf 16711688377)) (node (lf 15101313244) (lf 1071950177184858120) (lf 15101313244) (lf 15101313244)) (node (lf 141304224653533) (lf 1062977062656868384) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 53330676293657) (lf 6198817663272125448220) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592287) (lf 12012879880) (lf 4362592287) (lf 4362592287)) (node (lf 66527500509225) (lf 990873288056242196) (lf 66527500509225) (lf 66527500509225)) (node (lf 9482770506747171700928) (lf 93463857463338) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 127555698237606) (lf 8412526032412612132894) (lf 127555698237606) (lf 127555698237606)) (node (lf 5839151123) (lf 1062947929356861476) (lf 5839151123) (lf 5839151123)) (node (lf 132507192058031) (lf 738675003700281370) (lf 132507192058031) (lf 132507192058031)) (node (lf 3506485) (lf 129749620555824) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7748434236364146507923) (lf 3441023) (lf 140746079010896) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 8855464068462118993960) (lf 31339638464533) (lf 31339638464533)) (node (lf 1135030266232520860) (lf 81369229328392) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974951) (lf 1062942977795899424) (lf 974951) (lf 974951))) (node (node (lf 981871590655615122) (lf 9150395792063801491480) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 7010609527555859234970) (lf 8265042170506912530496) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 13134604257418583777378) (lf 1044938474622779400) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 115457138711704186634616894) (lf 990882084149395492) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15235113123) (lf 8412471988117571960860) (lf 15235113123) (lf 15235113123)) (node (lf 35738221944865) (lf 135799618404372) (lf 35738221944865) (lf 35738221944865)) (node (lf 136904835899561) (lf 765693305882492948) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260681) (lf 8781541985277836836906) (lf 3260681) (lf 3260681))) (node (node (lf 1053944578930204834) (lf 6862963506918730334248) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14832803989) (lf 120958292295728) (lf 14832803989) (lf 14832803989)) (node (lf 70926084202601) (lf 8560027925209495666714) (lf 70926084202601) (lf 70926084202601)) (node (lf 3227975) (lf 1153052355081388080) (lf 3227975) (lf 3227975)))) (node (node (node (lf 99516339626131) (lf 9297861658262689251352) (lf 999920069864292440) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 8486313016404165951532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 140202833862815) (lf 90162369658888) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445854497302812360888) (lf 1044938474622779424) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914386186389) (lf 9298023787849274884120) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738221977629) (lf 9150548940839411433544) (lf 35738221977629) (lf 35738221977629)) (node (lf 134706081079461) (lf 129749620490248) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023808625) (lf 8191246171619522560036) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 99517413499043) (lf 7822284264148849655836) (lf 99517413499043) (lf 99517413499043)) (node (lf 1867988) (lf 1112497969947000858) (lf 1867988) (lf 1867988)) (node (lf 16846250155) (lf 8117414150532183326740) (lf 16846250155) (lf 16846250155)) (node (lf 3326235) (lf 8707863095373921501226) (lf 3326235) (lf 3326235))) (node (node (lf 11611234469) (lf 9150368779262130241576) (lf 11611234469) (lf 11611234469)) (node (lf 53332287348821) (lf 1112510066856788028) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507192107241) (lf 846761397710192666) (lf 132507192107241) (lf 132507192107241)) (node (lf 3342681) (lf 990895278289256508) (lf 3342681) (lf 3342681)))))))
set_option maxRecDepth 524288 in
private def p32329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47f61e1843aa3f7047c14f51f9885618d28fbc42f0d761ac48fb80e322da0b828fbc05d232947d600291f3801200ba8f8c7a30ef91f2614087d90f911dde4278776a37708948e24789a3761e228f7c1ff22cd47b68f680f301f237228f6ce9901d638628f5c2bb06d9461e2be9186a3d306c400051e7830e06f28f2c0b5074200c2864c2552191478e34c82dea3c329b452c870114e1477e111829e8dcf1b9c11485cea3bb02bc45e91db857a46bc05c42e384aa0d5417151d9816a00c28ebc7b104911f5e33487d6a3ab095417151d38596397a8e8c4b115d50fee33483fa8eeb1dd4037884d0ecd473e2bf8634a39b13ec7fb51cb878218d28e4c4fb06fd471e0d890e2a2b321ec01d88bc931345644c451c58af6173a8e1c0fd00aa02428e0c011031d463e112857b231d26062078980a37f171c1d951bd81d603d469851bb90621d7a8dcc1b1236f02d400051b5893e02d40a151b387ce108a3b4c06f0ebb1d6c01cc84f0ed100de41e875d000300e40008036a3632ca415e91af852a0db28d6c24923571d7441e87b2a34f469c22d51a987ba0f5c8c951a787ba46961eb9194a24f19a489351a38e861cf415f836c8ed720f43b551a191a20bdc472519f8afa0eca8cec57f0afa18d28cdc14123331dd44268782a32f1fc43c6c7d50f1946561d991938af215dc31a519186be05128c7c1e1002201128c6c19104de0a7a8c5c04900d94626056808ca30f057c0f051858dd6122a8c1c6e50b9d46060ff803ca2ff1a54170517d83fe44128bdc49f016a05228bcc0af005d45de0ab818c861f0b2c18747d1909e1f428bac2bd06d945ce26d8174a2e3055c0ff818ca2df20c43c4479b8f3621343d74801909e20028b6c57b076545a621486e522d145ae21491698976122a8b3c2250af644128b2c6510d9d458e27d837ca2c3015436b515f8af607828aec05522b710d406f515980762a428abc24922ab1edc3f751538cd2199424751518cd21994243514f851e18c4290514d84b606423bdc8310ef51ace35986bd0c69452e0ab818ea293096412b8014a28f06c451e5145a28a129c25a8eaea28b41fc2578ea6a287145c1d683928f6f20343db509fa286451424d84a7213d45168a19069092641c28a1c49d096612a4830514187be0dea89fc575076544f60cc90be90572034415513b858202fa89cc3b109111f0e2dc83b28de302941fc43178cca0d5c3e142df8cca1bc213cc255062e09ec13c82df02fe44de02a8014a26b0f6c31a46818cc61a02899c08b07c921863318860a26300cc42cc83d0eb91a1633186848e4b1c941b8484990922162413c84f104d44be28d8392a25b0d443958372a257021405e42d3849a0b4a42dc85b10b144a614a837290c315a4430512781521f5e1e083fa8f971f5c3ec88568aa3216c3e5419f8aa2067c291512589ce18d2891d11704cd1dc6032877104cd19fe331855f0cfd44862fe85f30bce41e208dc24d0686031432d82b1012a046a88cc34f06e51fd632d82a92231159633182c30c8e159433f47c786b217322ccc64f0b311f061a8836e8c7b196c31e83bd0cea21243fa411b82361e0614087c70f011d563aa87c084cf092c133511f8cca1a3c376484990b620fa3ccc8370f3121162ce86d29087211442147538ea6212213fc25304fd44762ac860ca21f0954887511b84a60acc13d45998b321b3a69dc0651a75446633a8265222f1eec42051158c9e0dfa889c6530da144463aa87d6a21f0d2c16f481f906e207a3b8c0b70f761dc240dc4c90a451eee42a87ba8f871a6c37847578eae1f0c140477390b6206a13ec65704f91d4e3a98772a21b094c13c427d84a609f2885c68b05a30934168510982d606ca883c575220b055c0ed5103917e104c45a476d90621db236bc42f01bd09de12982768da71b5c30d86d2a203255450382f5142d43fe12a869505c9028633480a107820fe287ec8fb11ba0bfc43d50fb8cc6192448850f98c9e1b5487bc6290a0943d612a82dea1e723ec47b858511fd43c632886d4948f198c52343758cce068c26885208183186c31583e48177030414480ba86e30dd41428370a1df28d45168701146143b65768b1b0e322c7a875caef16561bf45964825858206fa3a8c751104943a615f86848f8f21143e3486185861a123d5c6690b720ecc1e384810d320fe414a86f0843b19741a486e1043a218441b87aa949f0b040e0c0a1017d06f60de8287038124461618682921b2434488891907fe248a523c2c50d0529065208a4f14ae0ffc5234a419482292c2008a429483101c2098a40921b242c48984011219242e20384131215439e0d384c90a414396324867ca1c70e8c86a50e1909a1e6a401c8311005437e2b790df02c2148c28085cb06fe168434c8651078618d286fc1a30342173286ec019035e00ca3d1c7510f45436e2b783b28f2f20343cb50d9886218d23cec84f0f39435e21a83b2a1ab008401950d384320722868c2bd06e520e642a88388fb721343ed50cf8f22213c3ad50cd815e050a865c7590f2721343ba43ef907a1e4a1dec3bd07dd01e603c8014a1930d5c34d82e282fb05f400a4b29857a02fa532d0c9165214e453250c98a5214b453350c7833e1482862c19f0aaa0e1c29150c38546092c0b782fd04c9430605083f8a17f131c288417b82f60052337c65b0cdd) (ReplayFast.packedGroup 6 0xdf41bd83cf07ba0f5c03787670f264b547fa84290766132c8c986350afe00a41c8839307ea017c00a8375034613ec0b052759af637fc0248cd7002e4b9405d8e791fe202c41cb83ad1fee00a47c581b100021d6c3b080390eee1d4403792d51fea10a49848eed037a219c01d888f03e6079493a8ff8a6130f3c1bf84d71af639e47f880b10a023fe42f785430a8219b420985071ffa0e5425d83f107ea227402f817ca39f473c108530388220ffc1c152e59fc235ec73c8cd7002e02bc9818dff020a10bc01e83b31fe247943af916f25ca4c1e36b80e1001e4c160ea869d25f20112981ccd71cf23e2c7f080211af602bc00b80491fe202ec8f283a10eb61d6401c87db00de0f3c1bd837f075e157427d85611dda06ac1c1840111494c0626b86a10b154bfe89e8ff0a5fb13ec0c852fb8c9e14128d9d1b307294be61a982e0a5ef052c86952f58026011c0c8825b00d94bce1ec92a0a3bf08848ef52f1824e04a414f52ef87920fea976c63525d710e41d952e984662792973c10100aa038a972ce790226048c0a1849f1fe944f68f2802107d244f2971c0e30d3a0b82959c08d256602421f9c3f307994b860898044a5bf015c96ec3f107994b6e21483b2a5b306542b385a2a5af39e40898123028612647fa41838306005296ac119019905960b28748a5a70dd41ca52d1804a009c14f51fb824247ea967c46101c604843ea52cd86ae1a6c17052cba332050a964c48f09124b1e37284c48fef1f243fb52c187a24b02962c02d053d4b0e024806ea58302c403746c58d8a0f8423052bf8ade435a95ec15f09a94aee9428634a573140441b52b7835e438a95ac3df011a024404e92b3856e02fa958c0af00614abe0ce822aa55b3fdc41cc4f506f90b3616682cf10714aae106803ca553193415c8680a54f0f5c94652a5a5420eca951c5070a814a862b9929f8ae218d294ec08b011a1964886529b8cae09fa94cc6bf0b494a5e28385cca52b10bc1d952938f6e090a948c3e9070549fe93f8170a51f00a41c9851509ea0de41eb83dd251b47e431a857307654a2e11281e0a513168c2d386bf0c154a1e21c82dd01c520b62b785ff10594a1602b83cca507004c0c752818a020df293fc25b012549f6216842f23a949ee27684fd06ee47e493cc46124ef164c1d95275a27e3d2a939c4370c6949c62d092558d8a495290bd217084549be30286d0a4db1404904526b90b200c2934c7a30edd499e1be837b076613b427e83c324cb10cc31a524b8402492a931c6bf0b41498615a827aa4bf1a842d0525d8a020dfa892c4f32249493e2ea924ea4b7132429052598e3e1b4292bc3a11fe149568fc83b2a4a7135c27a8175035e3fda928c3c107f1493e26b85a2a49b15bc2ff85a2a49714041bf857502ae48f40c9818f056a48e2924c15703bd491e1a991d4a48b11c4921c80b0fc1490606b84370872077c91fc15f0c6948f627e85a7247719441bf5239811209ea91bc6510da148d6214913ea4670f3c03752318fb61d62917c5a708b20dfa1e2c3c500bd48b63728486a457012407880cca4531a7c17140a78146029c00a522780920332912c14f0391488e28b838ea44300643a487590f1e00cc0ba8397243f135c1be521d8caa141290dc3d11fe1486600d817900ea135c90bc3cf06fd48560508390a427052c16481de81a3076c0ee814b05921d343bc80d0a2ff02348a7c65703160adc886513d8eb21f6c1c1510787723fca85fc3b10b9513ae0ac84ea811f0ddc047415582aa0052485c14b02e9215627885030c69214e324854709921412427c04901a121362848384907b16cc41987e29077015406f483787be0dfa418c3ad228120b628b85cc89d713ac28984d4904700a402248178052450a08dc12d02351fd631f87f48c7b100431e48118cbe44f23ecc41f12151b7e32f90be8a23197c28843bd8cc20ef2339c65b0ce519c632d86708ceb196c33a465d8cba1b7a370c65d0dc11b8e32e86e28dbb197436e426584960992134c24b04d11f5612a917e8f9b1f643e647ad8fb21eb23d4c7d90f511e963ea87a48eff1f543bf400d909e00323c8c84f0f211fce40887f2902b20dc40b47a7906e1e9a028c85500a1203642a8852900b215440a47d3901a1f4a3fec8310ff91d3641e874c8ff720f441147df907a1fea3e2c83d0fbd1d2642687488ecb2134416474b909a201230bc83b0c2d0a063e2828080a31d94028400d8e9600323a7c74f00191d363a6800c8e931d24006419f8cce067a378c3c90de119fe161867e9037199c40d50e58cc64392874c66321d124463318910a1cf199c87346ed8cca1bb2173c25505cd0b9612a82e48ddf199437742e184aa0b82341c6630d0519f6331867c8de71994379405f84b2017a13dc25304f5148e33385228a3f199c28f50c38c8a430a863c667218d148633385208a4b199c292416184ae0582862c6692189430633490c087ef19a41fb43f98cd20fe21fec66907f9189e313914e8acb1cbc2b250fb8402441a2afc55f21f5202e418880aa4230e5c1d591cda39a0df2907c3dd241b140c1bf51f9885a47e2419c80d1065482e27484f90c6948261d7837c8b6b1b6c2da416582ca01b2903c017016600c23b1c7d50ec5481634892038c9e1b3a900c0b5095605228f2c02123c920e6140861710721f128ffc1b7053d)) (q (ReplayFast.packedGroup 6 0x10bc1d992d70246047c7f08397075a2fd27f0c37b07220f5c1fc4bf59cf22fc47f880791af603a46ff80e701ee3fcc217803d07664b5c0918ff5093e04840218113017602d47c58ff725aa00043b0875f0f6e45bc0a383671ffa2fd40de8891046e228c2c882110af6181a5fac42f076601e4073803d03c62fcc5fb92ab2302483c7fc8f4b0bde090c10c8ffb232647dc1eb846097e301e40738e791fc200847f880b50742495c6bd8bf51fe603b42558dff17e245747fa913d07d200641c18eed0fc213ec3fe9216a2bb048c8ae4bf19cf201e45fa8ff301da37fc7f884ab24ae35ec7f083a1016a00840738bf317ee3fdc90492d522fe00041e783e30eb21d7c3ed87fd109a108c7fd83e917e23fd25fad2571af63f847f883a11cf22fcc5fb9141106e0ebc27d8eed003244f45fa52579fc23fc41d0807901ce00f473c80e901ee005c6ff8ff3227a10bc7fa8123260e0eca929c657262d441e2bd928a80f301e466b4a4f80a60a7a08ec009006501e67f88a4f1ff201e41cb83ab255901e603c8a4f1ff24aac776811d007a081c7a5814f1f1606ac00c91071fe2473473c80b503c600043ad875f0f221e748b787fd02ea494c869814906fa0dfc7fd8367075a0f3c7fe8ff7037a109c300853712c5293e8838ff1005201e47c592e11dda06ac527839707560df41c98ff70a8a145c2a58ffb0bba258a527c0791f164b8477681ab023a441c7f891cd1cf202d4014803d03c6495c7fb83ad0722255c5278870a5c304748838ff1239a39e405a802900f23e2c01e81e32422495c7fb925f875a458a92bc1b10bde00043b0875f0f6e45bc121814304264b828e6ce7917e62fdc255849f17ea3fca883c0791f16047401e81e31cf22fcc5fb8fe10042495c8838ff92556081c7768f4b0032053c0d580331fe21d6c89e87910f3a20047fa925321a648141bf92091ff63fcc1e785ff0ade12ac92f8446a20f473403c91811dda00647f0811d1cf22fcc5fb8ff1227a3fd49029106a39b160c7f08079007a0844995839707464732995c079023a00f42c18211265613ec41b9106a65701e401e858304223e2c7fb81b12412061c994c3af12ad4c9e170869d07652fd69028ff480f3335c73c811d1fe202d407e8dff00f23fd408c810b1fe612640a187850f0e1ddc42c8f8b019a000c0038031005e48445fa53258d2a4752933d0cf02e949961d0913ca443005403f819280f304740858ff317e62fdc1dc8ff9244200a401d80791e9615d499183b3247a10c498f863506fe057c040801480f348840148e7919ae2fdc5f9811d02163fcc1dc8ff91fe202d47c5926500f23bb2932c50106fe0f8c1ed80892542064c1d9815924c9488608e810b1fe639e45fb8bf307723fe47f884ab19ae02d407e8dff1fc200849938f4b24ce078c1068f8b1dda00640a79220a4cf335c7f08021023a042c7f98e791fe212ac05a80fd1bfe2fcc5fb93251dda3e2c00c814f03ca48860d591e524421d6c3af879d22de0734064814280f307940d5807907c60f6c04292a1111e499c1d681bc80f30dec1bf84d700f14c9e103857526460ecc933923d08624c7c1d786350b46057c2a784d4a64b4a0428083af25b30dfc485c3e307b6022495092d880f300641cb83ad000206f43ad888f0f22242c03c5323886615fc1d953218356223a98fc43308624c22425c7c910954c76266931b8342058298cc433076545fe02a91c322fe00f298bc18b22194c5637285caa40b45041ef88370852042c22e846124f60ecc25d9204a62707a40e453118af6435a987c00b03914c361548670a5cb4b94037530588be117432886910c694b960038030a5af00a498280e0a5ab06c47c552c980924b5293ac69b06ae1bba8e7c35501c51e06089814282f71ff43f0411d823a00a48e7817b06fa0dec1c8865507820f920bdc11d005239e46bd8cd7015e005c8e78ff3072e0eb47fb8ff101760f442558f8b02f606c408880010eb61d7c01c916f0ffa01bc96b9201084e108c023804506ba0d9c33583e7002a06847fe839509a214842df85c90b8a1d1486b84be8a1f1e240a1411d99ae3f8408e837d06f60f3c6bd91cf1fe62fcc5fb850f1ff61e041dc8ff90ade48ce1d9921b887210dc9844bf583563bb25f8c123086a435c8c983c125911e060108e791af602bc00b8dff009201bc3b68f8b0ebe00c401783a303563fdc27d8eec8a1f39e497f9274823b0e5c7f080211cf235ec0578017239e3fcc5f88bf525621d6c3ac875f00721f6c8b787fd24363fec9728383070a143c7f883d10956480421383eb00de050c19f82ad00921e0408e521b9cf20e5c6bd80171fc20084958875f22de1d6c40080af239e3fcc5f98bf724363e2c9198ff5093205241b38ffd07723fe42b78601076610e421b930906fe1684985c3cf0d42111a984c4ed09fa18d2919d0d70ade48ca90dce79072e35ec00b92b10eb600e405791cf1fe637fc024921b00dd4bfe01080170746213491892b0a5cb0e5c00b92ff1cf149d67fb84f524670ee47fc51cf9af639e49728ff101622fcc5fb8cd7017649d4082842f007a0ecc014817b06fa0dec438859509960f741eb9211239d05ee7c5803d19ae005c1cb83ad1fee06c400088670eb606f401c817b030e011c919837ea4eb35ec66b80171cf24b947f880b117e62fdc6ff804924ea) (ReplayFast.packedGroup 6 0xab431c82f10d160da43e586aaa7d744441b453e98c7e09929f3c65322190b4e2a882d2a58b18fc96253e58c8e19f29f1c3590de54f8637e93df8d1219729eec35305cd4f6e1a985cea7b314040c953d7a1c2072a9eac67327a71ab44068840a7a31a3432e53cf8a02168a9e6c68d08d619729e5c64d27950ae615c827aa7970ae434153c98572193488653c7865611829e2c171219e00ba3e0c2bf0e4e1f029e1c4b50bd20eea9e0c10f275d4efe082803ca77b053c86946c98d9218d28efc29f23be0b540ec53b581664ed29ddc02900294ee60a781cca76f07c49c353b5875600029d9d19325b54ec6090805517e54ebe104803ca75b03dc866483d8a12086441e42c1858206e29d5c6b10c69489e0749226a753042401e53a782c200529d2c2cb0399032e02480390eee1f4403680cb02660c329d1c01106ea0e4a95bc019256d20f641e937ea74316cc41ac7a51069147e264851ea73f00d43ae806ca73b48c401a539b80420e8c871923110994e663be87a303994e5e15a8276a72b03e48c8539384e206329c1c20b0aea4e0a27fc4ff09de18d23e4c24d06861f229c8c3270da544be014912ea71f17ec1dd42d785ae07729c6c4ff09de47e2924c20124914e2e2b792db23c60eca9c4c4f7041a4932139c18f032a05641398634a70f0d7c1245245874200841f4924507054e162c6859513d5054e0a986dea707055c16b81dea7030ec42c78460a6ff00841c2537d89ee16a29bdc54521cd4de632883e4a6bf12d41d380b526ce0eea7a5c42909763d2a1dec09907794b161548672805700ac9624abfa6be2afa9bbd37505322092971c10525c54dd616080b8a6e7048c072535f86c60d847384abf9d020d9c7ca48f1a6be23c40338abea6e3481c9b7cf8b07752afe0328abea6db17f41dd48f191e221ba9b5c0af26d3098443548f191a201ac47853679f1600029b2c02907214d8e14a8285017d4d86010929084d3445c134523b8ace06f2327c64f24754d7e437896f00d225fa9aec10d01252a46087803c80fb01f400a4a8b90aa0dfa541c51700520fe41ca4a7794ee2a4454182eb151529de53b8a8505ee29e253bc2f1060229da9adc7ad1041027e04f809b00294d665ab9357876e2d1a9aac25304b202429a9c3b716ad4d463618462a66713a428992bc8ef71dec3f64b11835a09840bc4b038c024cb257fc3ef0ef12bee27391f89233029400a490984ae057c8fc49038762180c28985cc90bb146c1ca441b8042481a206c3b10cce19942e9440b8d124ccc356880d10b91016202840b081a24142038908881b103c2048b028817101457d8903083e2bfa202c4050816244c20d89188817108420e8b10880b1014205840d12454d3e0d881ad195522ee46088bd0b0a22ea9a6c3b10c021682986c63f26194d2e1d893498cce19942e5534780560e4a674c3b716d92c361cc839d1a0d2c265848b0d073e0e8c67b4b0d9612409c1d58ce696130e6c1d483a519d1243648687d9160f2c1c204840316192c1e584841516211f6620c87d9081e2c1a527c093011a094c52753458aea077a9a1c021070515a62b48910a683069c29046dd886a03820d0c0152292068414f46938d221a4c1d9434986921b7299fc52b0dbd4cf60088192a67708640e553398c7e19d299bc68d05a54cd61a591d4a6671a2436e53318ca61a548ea90ff050a0d4c87d910c867f0cfc1b4532f81aa0b8a996c56f0b494cae34782de81a3012406853078a124c1a98bc4d70a814c1e2a092f98ea21f8a0a9c153033607228e7c7990f7920ee8e7883aa59f4b3c06f52ed88521222975c3b10b454b8e217845ca5c30ec422e513da27a330296bc4bb24594ac6085803ca42b005c958513d9cc60ebc1cb8079076a0edc7c4921522794b561f19134a27b2f3c5e88f8d1aca3e3c7ca801709ea44f41bf8f91255b0f741eb842925494a2e21a925781fa20ea90bc85923c948567c791731f2948461649205885e038a8fbc6630ad547362d485a30d224a7a8b9c4f5106d453627a924c9ff718bc2c04ff9879e47227fbc11322d101ce8a680729feb15cc2b883dd07ae18d27f9c14f00193fc61da8fe49fc30ed466d4f8b8ec61fc2140d0212046405c80786e50852121a028c05105013d2e35f845a9ddb053c0ba4e798f8a1faa6ffc3b700f135ee942919299af13241c94bf78976117a03cc07919ad2fd60c5809297e74b8c1d94bf18ade173a03cc07901ce39e45f98bf7007a3fc45fa8bf1072e48441d5837d06f645047fb84e909f213d41ed8ff3042218d4076857f25d637fa5f8cbf11fe201e40738bf5239a39e405a80291af63fcc0768dff22ba12fc77683ad06f648544824eed80f2039c01e8bf100522fd473c8d7b1fe603b46ff8055002a3f8402181130296457425f8ff1239a02d40f18ff725aa00043ad875f0f221e748b781471e9646041038eed1ff200648b94f4b9cf23e2c1b38ffd029601e4073803d03c62fcc5fb8f4b21a63fec7fa81bd042227e4300823714a93fd60c0815906fe0f8c1ed919325d93f8602a883b01ba011421c81d325f135ee5fa8e7917e23fc405a807901ce00a47c5803d03c62fcc5fb9141106e48141d684d724f63fdc7fc92d50bde00043b087b70ea2090c2a082130a0e01141ca86f125692fd65f8807901ce00a401e8e791af603a407b8dff1fe6))) (q (q (ReplayFast.packedGroup 6 0x46360d78eec9d7b5184008802523193ab675683e91d7951b630c86230cca51b2a6ec43b0765536e37a94db0bd641d2a6dc5d70bb241da5a9cb5516a60a7a015c02b07ea0e52a6cc6650ba1535e00980908e8b198c3328744a9ab192c52354d3885e041c22f527f801249faa68d0c9231d516624f9458a99b533423040738016052c03954cf85964f5aa10c4352841533636184c2a6a304349a854cb86a6073c115548b80a6522aa64c1b12735531e2ee85ef20e953161b38148a987056400a54c1844a0112a5fce8b09724112a5ec4b9077552ee2fe85fb217152e69a59152a96f02cc078806ea96b0b2c99d426f84de024aa59c5090a81462e07580af04c2462aa58c567229552be1b08ea2a9430464a50541381d6504c8cc9448a95b04249d754ab87723c2aa54c5dd28e1529e869879b28e152963c48148a313011c8c4519b8232466c80f54a381ea01baa50c0eb028147fe05a80af1b2909c6084827123fe004c045549f83ca3da2a1bc0b1286d52763508bf6a93745bc3da46bb8d764ecaa4cc4b5095e3ee2a4bc3b3292b1a7417254938bca241aa48c51d0729523e07594138596504a729c1f51ca55236077884ea9170154095548982161172a2fc21328bd521e10193a8838319fc048808d056e070208ec11d02e1521609f8248a90717d40fa9386a903056426a540da81a208aa3fc35f28e151f610c9430a8f7516c7b84975859603ac4ba4c8f892a323a5fbc42917ed51e608980cea8ef010c2e85475865602428a5c1ff229551ce0858460a8e308640f38244908f17241ca481f903e211aa37c773102551b636a873ea8d719943339469844a15ec2e95467852a0a641155465850e08aaa31c367222d518612982570321517e0f29224a80717f4a01545d852604aaa2dc1e7270d03fe07f80e2a8b30fa423849f9847208bc4fc544982325122a2bc1ed2449176e2f685db1fad51562f685f11fb1514e2f485fb216d51462519144a89f02a4928543183ce50c2a26c4b50775512e009818ca89303ac8c85447825251161148822a887175412454418dca46eaa1fc67f002950f63d187971dda08d491253c7821e080c01e4ef790b23bda811d1c301fa10bc95893c7204550cea19858a80eb002c03a543b801e041401f86d6a2fb07fc0ab804322fa07642bf932ea7270ed467551ff84124e4a0dac1b523fd50e6082842f08c150de07a81488eeb02bc80f80e900921dd28f8c1e701d60b2c99d91f1282511c608c8470a86750cc12454358406040c01e5433904e1ec2a18c35f059609149eb87aea85f015407e808c84d70824135542d820a10bc070542b820e03829f7c0fd27dd50a61b38248a84f0ee483154258d7647e2080c42f02014b9e21792e6a8473c2c9128f62a843048c022800f01c9507e3338669283b00a41ca53818b524e042d3541b8cce0e52a0ccd0b0bca3432a0bcc5f18e6407c67d541583520002a09c119019d50461298255066d503e12c825501c505161198144a81b084c1235273887249ca923c1df248e076a9d8c1932662169a080d16102024ec2a05c7a50fe109ae1358194a3ef199c8fb54098e921d62a03c49107752c4600d8b10a4830ec492043698e1e0da28bfd17f06fd445e1549116961b0e6c58647d9815a1f623fac24b0fe94f0e10293c2877b0ffc1de53e186824f829e8c34527a14cce2be9332a6630c64998533985524ce299bc345266d4af6078884e902314b440852498aea4922378c57d257913ae2bb84ea8cff19a437846498c9219faa02c7490eb200caa01c367048950062ee85b28f8f1f1c2e553ff8992152c86353fd815e01b29fdc3a7240d4586080916084a343840e6424f84a2093c3a453f7873a4dfa9fac42f020e11829e1c57505aa0772964c785007201ba961c49f07d211c2162c2c50d01495e25a8ce58162050a239c47319c9467e103803ca21b01ec00a444b88960eca212c3e7084940968cf8634a0474ac40858055085e495c8e180e3011a118432983550faa0adc0ff910ca03f03a496448d380d6234a80cc20d0b4d404e07e915ca01315ec0ee4fef81d24b0a239c4731bfe408a7ccc64b0cf93bde0178e85801205d2705c3ef0f65361e1eb8449232930261d6913c88e701e423993f68e9702240ca447388e64fd46048fef0042361c2398c091fde0f7c41b925d09ea3bdc95b901e88e730247f7807927ea1d643ed937f0a0e3a1442c87eb0eb21d2c1da90131f3240942b792951c160ed480992db2032128c08c83bb08e6175436c85ca9f3321643f5900927863e626c3cd87240e40229facc091fde0e848044c099812404c947c3b500f13ff634986d0981715d40ed4c09a7ea3ff46058c0927f6407c1d6928ea7f74fec0d88f98a7f7402403c83a7181630241ee92a107be361c1d9842d26124ed47c58429089a40642d0849b0baa0eea9fac37f1ffa302c60484fd245313b49464ffd9ffa0f5c92e8ef72452407c0d7842b0752436c1d990250bc20dfc2ca859308b6124474283bb0fd6216400080af27e948a61d684f506f1036606c9228a7f300048678170a7ef0ed480953f5a562361a9f9c3c107ed4fc61cd884ca7d30e8c426431d863a073c1a987d4a22f4fa488b930ca7df015406e4155805a05529f6c68b0d590ef623483bca79b0d149e6474f8f2e1d3a0d9c19703651f2e321826686d3) (ReplayFast.packedGroup 6 0x2d761058b6096af08145a6c25704aa4d125a5c25504b2037401f91488aa70d7c4ba4167851e0a0c12b825302ce154c1048193031a13ec0df48e381d2495a2a9c1671696083c47181671696083c5a68283051e06e49a9855305220a0c0b3955f0172083c5ae9149035633a400c801d04aa094c12c80af112a00bc449803b007e1d6c43380dd110203140318ff316ed2d361db8bbe96972d5c2a98167051e0a0c01e8a91169604240dc83b505220a0c05c8b9716d62d34057932096bb080c5f34b5782ce154c0f18a91169607cc0f283b518862cdc5e54b4b82ce2a441da8bb496870e7490a4b378aea2f4a599d55310dd059e0b383b5076e154c146828306da0a4412a825316662e746218b5706be2a245c58b8516da02e407580af11a22394437803b05e622c2599c167076a154c147828304a62f6c0dc8b6316662e5c59b8b8715122e2c0d58b7116ba0984077895100762772599c55302ce2f6c5b18283051e06e41da828d06da0d7c5a18bb103562d34141829104a62e2c05c8b3304c22d2c05888d096c7078c0f881e717ce2e925a1c25504a62f8c50382f3142d059e1da83b7229200742a9828f05060a441298b8f180a2ff45ed8a8917162e9c5be8b63003603a40248b43037202e45bc81ab1126219c017875b007600340b3888e826b44cc09a812d130544ce47a813110dd2f9e8a4825704aa01040ec4bb18aa60d7c5ed8621051e0a0c319829104aa094c12c81b916762f8c0d88bbb09ea0dfc05f8bb1096a02d48d088f5116223fc229803b22652f8e12a825313c200ec8804bdfa19e3bb25e9c25704aa2f4a5edc20d16c12f4e10381de97170f7c46a4b79968602bc5b14177803605da5b0c25704a64f6253dc26103d629ea59fc25704a64bf2471c3b71739154e59f88e316c2154c5f18b8b16f20e9c5ed4b79815e005c12b8259002a0074018875b0eee407c1da8b7928762f7a544c1052ab1238e8a4802917a62cfc2a98be3151212445c58255076a2f7c9738b79023249145ed48d582164d522a9d55505062a2425d8bdb17d60a341b9855317160a4459f80bf016a238c46a8bce91c7095412983632342239447f82f508ae21ba46aca8917b62e2c59f80b505060a4405f84bb17d60a341b9825504a6043ca08955f281e0ccc5f38b6116f2114c2f880e910f60dec88e837e8aa72a245c5862d0c420a34141829104a6154c1b98beb167e2f6c34084c3017e131405a88df0852234438187190766238c46e85b90ddd154e54495610aa62cfc5f18b8b051a0a44129956517b612fc05a956316f204ac08c88828aa72cfcab08b8b06f655945f18621050618cc148825317b60fe405a88d711aa0fa42008bd311be00a43418553072955961418291017d558e22a9558aac32a2425d9554a7db190c9f6555f85060a4412982590212557605f808aaab7083c01e540f886a040ca074a89951255561da8bde95132a24a089554aab310bca075411821e1b2c107941095132e2c54484b517b5555e01d88acaaab0edc5f35553807622c2544cbcf051a0a0c1b6825504a62a245618ad305ea0bcc4c1803b15192a2612a82532aa62adc17f82fd12ee00ec544555384a60bac17782ed14fa00ec4b9408d811a0adc0485551865a06529d3c02926ca0e4c33f8519274d553e06c8822aa9b13cc946554b874e4762aa4c0b52a9150fe014943eaa9310940005547835e0002a1fd365274650fa287c50f00010b6e1ef8837021a10a496f83b308c2132c36440ff80aa0b6c07f55458152208aaa1c6c300f11ba63a387430cf61ba414f4ffb8c563fea212c5070a6610941ca554181520fe2482c3a712094c3e987806eaa7f12dc490553d899e1482a9dc11305d60502a9cc6db118554de1db8c92aa6b0edca824afb89e62beaa99c375031d54c600c91e4aa5f07ac912552da3ca1d6c3ac88592a571e743ed87eb244a4fdc2d683baaa530ebc8a0552780ae0242a92c3e70799548e1d7837aa42f485c3cf5521a28220dc27d83aeaa3f0414a8ec3b51d65546e1da8d128e9b053c3a655198eee4af2a8bc1230089545621a81230911544e25d8920aa231afc2d453e980424fa20b7c8b9123a0cb40b788d8a4d749ac3cf53b9876a32329d2c4b90bca0eea237c3e926c21b6c3f0880b08dd1d3602482cb0e9a1e7c9dc409783d64e92028c09700a1037e21a812301bd543e00c939d835e4e6a426c3a3004206bc9ce884caa1b4a849c0550b8d864fd23bfc77f203d5426a849041876e0ed48205509a0520ee48175507a0da0ee4830550587723a62a81c3b920a954061db8f32a9ff0ee41db9028a9fb132c2c0861b0a09203e1da90a08eff11c43bf880ea7434e8491254b3873652ca036c01b01ea01b254fca7d13ca05b454f406d84c201b29ccc0ef0596053c0f59399109d05de1308176a9f71e443c24809893e06923e2c1ed1dd906961f4811908e203ac40388090eee1f140d280cca9f31db43ca54f78b2e0ecaa7ac4510b4d027604e812a8d931adc36445938b26116a05ec2bd017953ce1ec80570119407680e85e508e506960039290834306840d2829ea9e3165c22554ef8832105455154ed88e612e42508e7ca9d71e440b853a5829e4e92a74c3b108c1539e0ad81e0a9cb084c91254e386320242a70c6af0c694e0636585a6a30b1b2c9c04125824a4612a6fc3510b9d)) (q (ReplayFast.packedGroup 6 0xa1c14c80bea00b47e48d2500180420e74a024feb876a3ffa7f3c3a7016a143a7cac0190356435278ccf191f2306ac7a8c1b103953c6666f81ad1939300e08c8c028df306c495a46d98db21be2771c7031dc53bd617b93ec867f0aac19f4e818be2536a73ec5f5298d2c1e2fa94528bb717d42ed47758bea51521b4c0170ee90cee19d83688fb31f645834dff81fa45fa277c1e527790f1627783c49077015441d42d1868a0b426c1c43125bd36060548f18814b02949774b9382ce2e4a615c1671855059600d8164859b093416640cb81ea032a670c017273d337600b92e484e751841394c0987624c12603c697076530161d0936085030a0403c484d803221325dec3db24150a0667090051d020a040148bbd2042450c6038f95256a406a5dec3a71d0212d45de8c050775301e01491431f2a06c480d4bbd85023a041d380b50fd621640008f95035606c477a925f20350a067408dff05020f3c1bd9005096a3fac1cc83bb075e0ed48078281079e0dfc26b837b200a12d47f5839909f6338466e8ef5177a1d8400c8be3180e408496d857b1ea230246aac1e52879301e2f48c088503401425a83b5201e3fac1cc8ce1004236041dd8e7d20362ef46aa8d83240e1d643ed838307ce0a048108c058bd23e52140cbe3201e301c60285ab26a630242fe847309760a026aac3b5201e3fac8028399096a33845de8be3085236041dd8e7d2036042c41b83df28e6117427c84bb0d261b3a5decd55248a360c0898bbc9cfb33841da900f1fd640141cc8c07180a149c2f083af204245049a98d831aaa2f8a703c5f7077537fe3f588591bfe0f3c66ec37b06fe3fac802839919c20ebc01091d909f633726ffcce11b031fac3ef88590fce1f6c80284b5076a403c7f58399004202d48ec93f7240e109c00080191b0614cc77a883709f6406a66ec0191de92ef603c839d004245847038e8102322ef48024c03a03e128c07480af2595300600c81ab00652f8e03c900b25fa405466e937b1fce00849a38f911cfa37fc80b80791806300427a837f106e40047fa8d81096a4fec42c87eb077617542fe8be2a5fb3e4473e8cdd25fa01e29bdcf911cfa337403c937b202a4bf60d892fca777139caa6537b9bfe2df480b53479bfe405c66e8079073a0ea47f38b7d20290f160ac851b0789487e90f8eeca643434c00291e4a5fb400495ac5fb075202d49b3944ca0170ed480552518c5e1412921c20d0b452db62f18b6ca463172c3e391e2a36b0d9c23951338bf250a2811c62f0c3a0f9279ad0e51f320dfa795c5bf26f53c8e9a392509e3311f49284f0f8b823c061ac86ee9de72cbc87586ff965e3c0237cc6f921d62cbc77946f98dfe1c1c37c8af49e031c4c5984b2f8e321c0c5974ef38dfe1bdc5784b2f8e1e2cba771c6f70e022baa769c5210c52491a672c49f19c9072e0e58f0e9c930f7c8114ddf874235560109361195348c49034bbb8b8a069ca9e40ff887203fa0e5cf2303963cac78c8ca91bbe2eec6aa88e31c912eee0858bba977b4a4492192c291c704644719199203d2eee5de8bbb228220dc93d95009953072c7958f1909363cd465483a707761fac3f888590f1a3b4c0898e49236a039c77193fb1aaa015495a4ee383963cac78c8f35093632a41d383bb0fe21e3476981131c9246d407380b5028e1fac42c80010fd21e74004803d03c63b8c1af82331de607248994ed39e0210bc1d98f3503963cac78c849b19520e9c1dd87eb10b21fa43ce9161104635549fd8009020a00f4a1681e303a20b240e68ed2821b04349fa4f35aa0210bc86d8f350bd23b8a780cf1919520e9c0e58f2b1e020ebc9b080210fca1d8c9fd9320a4f349e41bf52c9a6120df2799c4cb0a09072e0e58f33076e3c3a899d4351da53cde164933a9e470ed479147eda266169a0e5d3bb03961fb40f18005298a081c5c78f0f1de63b4c7718f3521a617a487087af28e20d7c72447ed83964ac46aa80171951072e97e8f231e1e39245c78f35298a3bcc3f681e3040e3b4c771821906be17a4a1882451bbe1ec43ce81cb0592048ca1647eda98a3bcc5c78f35256200f46aa80e7020a377c02494e325923d2c1bd8f37072e4e943f684b922de525a964c3cf1e3212d405892c9286d538e1af8ee2a98b083c5485497829202bc6545127a562042c89354119fea0ecaa07c12309154f662b79132a7774bf4791535386f64d168d492daa64345046aa52fd876a3c3a92bc20f0d822c0a423c481108d468624285cea2674c7c1d946ab90ae1aaa893d4f708bd41fe172869f292d407601d896699d3040c9d7430d85964f5c3e7830c97fb068c2688522821b043402a94e325cd0cfe099833e8e0b2ff43828ae90e0e2c7a621c1f114ed1c16382871d15ed2ff638c87170dfe2bb224bc497210e125482f4497892e128482a4be7a13e423482b84ad20fd0f162b884d481a7028c069808107892f8e931847297a711cc2fb901c979710a4916912722d10b4634682d0977f11dc1d94bb58a02063a5d8c6bf16052e9e08c91b4974b12c4a6243c98792029402f46818c961a025cec02907252e5e12b825927752e3e2b792da970f0a3c14181bf04ae094c2808190970b0f941bf4b7d89ea0eb41be4b79875243725bbc26113b92db686982190f371e6c1214b6b84ae09548834b63a2aa0eea5b0c4f50b41) (ReplayFast.packedGroup 6 0x43842ce87af14021bf412046318baa2ccc318860102ce2d4c5ed8bd71866309c59d8bad172e303495b87610f6e09241b38b928c6318c4615495f86c227da318cb330c620edc6134631966617547148283051e06fc12b82530c6251840c684d7007608249ab9149003a06c44af83a90756306a4afc3b704a6096403c895f000200cc056801701162d924afc75b0ec2209c3db858b04920c0418389508c630a0c14781bf0c62188412a8253167614141be8397229200749ac83b7175a136c86e89e7141a28743ad87610076209c3db895f0b16092417a86a106ba0ccc03c4f898e1e11ca799c16717013b5e0b38bd696a7059c5a34b3b9f220a3c146828305222d4c0d68b3a966717fc61583b70bfe180c6158b331cc70ee460f4b33a2922d1c6198bd7051a0a0c148943b171602fc1b98b9317022d941b391ff01d22cca714c3b717ad38161a380950ead35de27e8d769bdb12048f1458d8b1a3cca0ddc55b06e60a4c0dd4be7869a0dca393c3510e4e0dca593c69921b1189631283e4954b1a8c2588aa494933ecca4f8f10934f1cec3064959876e3f22220c3b7199d10fe22089a7088610fc4ac4441949229642208966934f269c4ae499f885e10ac02f499d9bfa0dca4b0cd171a0a12cc67c453192c214c44cf4961933a257c2958960933b14cc29d899c8cdf104c380866e855f0abc87549a58e1a1bec4d2466f8cde21249e84997932e264429d895c94cb299414080f901e6374a592d14528a2126c7524a6585023acc0758e2a94bb0edc75949a79486111452c4945869e04aa03dc2b700f6251224bc49717cd266e38089a69333265c4cc86f7133500b601694909343198c332873c931f263c73f8e0501da40324c7c98f1ba203cc758498f81f203ac714494d8dee296a4a2c27b0c3e017a298c9a10a5a2592235ca5d14ca2c9c2988b2488cf119c235898d08da266a235c46b08d2263a233c947128a119c4a643498a9e181a168c68d0aa2216c16882190691359600b83d1296d33969a083948e9f053c3a78eec99831e4c3c18ce497a715e41d94bd18fbe108a5e7cbcf251e3e3a5e7cf8d19822f3c7c48bd317c6377c6b2913d22812f3e6f68bd317c601e47c6849b198245fc7c68079074e3e5c5e88bcf16fa3e4c2f083bb0fd62164731883706fe35947fa93b5251206bc87b4e6396fa3e4c7c68bd1179e13b428084fd23f23b5c0d793b51aca4ac41ef912729e251ca6f6c07917a62f8c6608e6322fe2f445e790db085a10bc2158ded2612300c41b8d6497a72f445e78bd324063e5c89e9352a407398c03c8bd31f1210a45e88bcf0766474c6b2920306fe3fd48bf520380f2330497f8f9309ea45fa5e9c07917a62f3c5e88429076645fc2c9cff50b260dfa5e9d1d31aca3e3421483b300f22f445e784bb08e6398c058920316fa3fd45c78f9306fe2f4c305866d017643944995203a2fe01e28e9c429021620dc1ef927908ba51cc25d869324054636914917f876e0a0287bc20d1dad43561ef94889fbf1f1c9954fdd8d2a4cc43674fd9830a43527e9c5b707653f360a487851002111a34bc6970dd9139e30284e69f87039c8cf4fb784c205ca756c855151618d432c81929d2b1afc5b044f39d5a3a5208ec0190f621ecc3c888590239139e27392a10d7213cc2d444e78b46169427984e729c105e600c802e82e705e400281729f531a7c9234f519f063b7c7a88ca49f073e0c7e381ab1a213e0e0d681af199138de1f1837e9647186c87b44cd899a0582568cad105d62baa531c62f0c5210ea530c0192319297e14091d31ba5134e0b0862f0c52134ca6e45318a62298252eca5d1646297c2958a62964714ec2998b2294bb14f4297853714b90e3633f8015071a02ac1fe44d188e638dc1658f828347068c26881609dd30424aad4e75a1ea0b8402a843917e537f61498285037120f62f1883c9aef4c7c9524cd3803e3eda5f6c3db07c647325f5d31f25d5241698f859507651dd62bd9296803f007c6bb8beb17da1dd204ed36301391dd61db83b51fba3f34342d141106e042c93d421d841e00ec9e48092803f3edc6698fc3003e4a9c5f58bed043a3ea46ef83b71fa63f7421485c589ea0ecc2e1cff506fd08765be9244803f3edc73a801f1fbe334c7e183a7096a018405d80af002e3f6430585e125fe0eec48389211f521fa43f584c3098a00a401c88590fbe10a4aa493fb276a0ecc4978007035e0e1ca9e8ee9122e0a1c9e0868508e624cc20094a2803f007c8bf8fcd1f6e39d40308beb17da334c05793531f8602ec26184b51209007e73a8fb719a602bc1cb917f1f9a16ac0308fc3017612d495a8fa9075a00a47ec8dfd1fba18343ba83bb12421fac26188590fbe119496d93fb2a92007c49785c50b86232c10e89369bfb2e3c2b78fd3252a238c6fe52b59bbe0edc7e98b8f1fb94a9e1da8fcc9cf339e41dd5245876e3f724b8c655254d234e4b8806711a525c6438806912e146960588feea2ff0ed47db510984520112244c489091a10cc78750eb832e08b488450d5856a4f9a2e4c5c921cd427e2a3925aa043094c15a829e958f152492d4ac195820a043518ffe95831a94353908293772b1c560846d13752ad618482f91569406e05794a2a02f18fc891930c892f119484f8496a02b0bb418282fd1579403e3828b2f8db243ac5978af2a017)))) (q (q (q (ReplayFast.packedGroup 6 0x1b7e1db94268b5f066c2d786de86370c6c17385750b4d28ae0588426944f01246b2474f803601243a74a1394263faa511c1f3179d287607e9180942b159c0ca4a1397f62fe45099003075239ec1db8281093a3bbc0d78a1503c64ac49df8d7d1c0202bc601800117c61d6c5c792350f3a401c7a684ef179d2856509900317f22fec1db8281093a3bbc0d78e7b142a4ac46be80bb015e06f44474a159426400c5fc8bfb076e0a0424e8eef035e39ec1038bcf1e9a053c5b690070ade436c5c79295085a10ac5f18e012612300c41b8d7c8d77469c1f886ba9427284c5be917e94272fec5fc8fe300420e7473d8a13200628548038bcf076e0a0424e84f51dde0dfc41b801903560f3c6be8033015e1d6c01c879d1fde13bc7008f4d040e4efa50ad17f09ea15bc2ff90db06fe11342d04a1397f62fe429383af06fa0dec32a83d7231928467fa9262941b0f1c240843a940303f48cf49e781820dfa0dbca010502079c72f81f11c96055c0f1803d13ce13ec8a5837f032606dc32c923893cf078c500828103ce397c0f88e4b141a350474f8ebf23de3b1401e815713ce324c0d8801727363a440148823002a0884a8f83c9072a54f47694a0d83c63a7c958951c940f1d240e292bc9403078c5004a038bf63afa500ce9f007a043ca8e4107820e48124ffc1b1276927f61f8839493f710c41d949dba70627da406d26103251b161d886c525e51fce40687f31ba520364ed8dc10e42078c6e189f71b7e07c46e28a91101927de2ba924902ae14049d849db8e42370c0f289da90af0a4c095882290a30f5c91447218e4237223dfca9523ce28f2390c8571ba21c841d28dca8e431c846e188571ba221446df81ad0f7e4e3c3f588590fd21e44634801916f200240ba84d71b9620dc9da8d2c8f7f1c844288857037a27dc6e087bf1b86215c6e888511b7e06b410394c50aea48f49588dc504fe2ddc69649f790a2370c42b8dd11b7e06b40a783b716da374c6ea8b8f1b9e126c6e549f38a1227c610c93a093db084c1038c0a93cf45f48c0485790ae276e6df8dc910a32dcc5b883b710a1215e42b8dc8936719444d6c3c307c9215e3f98dd310ae37542b785ff09ea2d841bf83b521b611346e648579b86215c0d58c689353181494c479b8f3613ba42bc85718d12466349843a90af00643f98dd31b86372442b8dc7073a008401983b50eb61d646e6879d0fb613bc6e58dc1252248d46e748578fe62df46e948519ba61274390480d8e4237223f9c3b71b911efe1db8dd28eab11542278459234d1cbe1ee8d868e430ed46e646ad895a381a345d4c30c691a2620f8065016e1d4c96243d5861601ac1ea42b18562107c31c93d48cdf1a7c06b93348c9b0d448f14641831e4f22162c64b058918c622a84c08573193415c40ab81562462309c31f26490f5632082670f7e1d543f9885707aa184c35646278d2e447c2d2449da556140492e8ff508b24062237c49d08dd156e2b0889a88df0e84237425584aa096421a937284af1b647798af884833b5c12081e30ab62d340b3862702ce095c5d6455b84ae090461581f3083b059c5d64257883a09040f1825704a618c42ad81928c632cfc20ec24103c60a3c141841c8c5b059c5e3441d837e1072313c1e5178d107612b8253031910460b38c2e86cb43bc8f086fd0e1e1c5458f424184820d9414782830ace06fa1b2c241051e0a0c0df832f8ab60df2120c16704810b4e40e880509c5090676b8241168e06c40d58c27167e2eb2120ced702ce090460d42d1877230aa120c2d117260d7c03c836506ba18c431386070a4e090437a825504a60b4c19986c30e621cbc60f84ab1416295c4ae80f7202d0b4e0878e6318550b4631886270c0e149c615824105060a4412a82530c5a01e416986a105a2158c39c8737183628a41998a2d08221074515912b112d0b4629382d300f21bd412a825305a2281c50b8a31261a210440683b91de90b4637a825504a61cac39d8b93065e27745028a0b14222854192868b0c72254422181310d5a26a4428804305a227ca197c2550c860cbc4f68a2314ae29bc192868b12ca110c09886ad1366214402182d113fd0cbe32182a9261a405c41f884110b6203419789df144e286c192868912a6110c356432f9dea03dc337832513e20cbc4f2466f92ba25a4197c499068a4f7a169c0790dea0954129866f065e1cac3998b9314e2289450989ef14da1a341a2832505524c344b39017107e03a4169432f8cde01e437a825504a627845038a17146628c4361832f0e420aa49868c1f12aa28d480b883f01e21a341a282d28c5b09044ed862d0cdf1ce43978a328c5b090431386310c0e276c17485270dea18b4310828d0522095412989e72202281c50b8a3314621cc436a87210c7e4c345168459146a20fc515885b0cde4f3423289ad151204aa4f3c2e9051a0a0c1b649db85d20a34141836d12bf09541298a0705ee285a313c631185e09043028c270c4e2cdc5e346278c6218143138621051e0a3414181c3043208ac4ed89fd0b3627ec295868313fd0906318862d051e0a3414186ef0c12059c6178bd71866279c1158bc7043209044ed8bad04160dbc4af807893cf059c6198bd7051a0a0c12a825316ae2d341b780790b3a0d845038a1705ee28ca120c6310baa0a3c14681c3043213bc11589db1406) (ReplayFast.packedGroup 6 0x26be1768bce8d1f1a3c3239258935737c41658f3e933b07d40db499385160a5c1b6497d8e660dc218ac69506960c54170497b92f23ec473e907292f32c1c2ed8fd484d318fc134497786960b824b6c6630cca1cfa4b5c289053206fa4b0c3fb0152122a134c2a904d24b124a7c017203500ae148802a8c870bfc32145f18bfa17c2272c57309c9252e0f394b49293083c59d449d97b612724a0c665164d20f61d1883c91df0c1455a48d786ba235a37fc7070dfd1c9e10589da81370afc393407b813601ea337c3130cdd23b61e38a308a6b4d2c86f44258a6a1092374c7450dd11d360f5874c91d3009c75e402b851200aa46bc6d91de51bfe2ea86fe918b03dc960488d89762f2a442c5e12965220600b93fc9097198ca36481f8032462a402c0e923350a960f88b1082d30a940b4469b8ac63e621abc3570d36432410182e68633194c34a83190d9d1fd61a694de8f9b0d3411547cb857626723e1c65904fd1d4e00581708e57053c390c1ab20011c7e2fd85e92175105620a841914ad1aae2198bd283df07d40f78f3e82ff05fc00a4689a8a2415424c90568ceb0a24894465b8c06193637291c482f705ec21145f18be217947ed464385d60c044be4615885e436a309c42907ba0f5c6e44611a2de50da2e0d0d707f1007e2fb801e8b73372c40d85ca8adb4f641be4533844a0262296c3ad2445138e34786470e3e1b3a23bc459246d110e1a7836c855f14ec157441fa206105420f8a9a84cb39ac73484a71ccd065e21a940e82d3190c0b48265239e065a1b7c6951fba458488943258646446a158c45921e1035606a83550c2506ce1958fd883331f343554197845a06ca098c42908bd046e39d8370818b0edc7bc4099a5a2011204ac45f018100c63958753041e182401887c308ee1932018c72b0ea6083c0f1835106de0c941938095032e082430685270c1216e42e085bd0b560dcc15f82bb0542434417485d505620e5c2ac852d0f86193421a92db08ca0114411800f003a022c2718031076a031408d844302623eac78481ab013103160628ea309523a5a062c4ab033100c60188e9920aa41a425b8442806300c46d18d3f096a110a018c0170c2a00c4308875910b21f6c3f583bb297e03141c2856d0a65185605780b31d4918463fa887c89c7138c2218d0507723422271c96109c6322c68684b919ed138e25384a91a05110e08d81310886138c525889d081e295a221cb13123a103c587409992ba292c44e8a571416026409684428263273c33a89ae818b031409887208adb19d44404533929226fc4ec894b1119046e58a811b123d0ac6395860d06a20dcc15f82bb0c1216f42b6866504821f0c32686990862482a0ccc4b120bd025604a819786a21cac05bc80505be1bbc24287c2812b1d4c193832506220ba41a8872b06de02540cb80b7157627244bd8add04960a9c03287cb0f72201478786ef155a16f456d865f0d11065e395875306220d44868809511da02de15f912c812b0d4439590d1100a1bbc2de8f0f05be1d4c193832506220ba41b7837305420aec30882b10cb6066450289b912da2af45538ab9156e025431c8197068e14cc05b870d0c2a212c33841998cb6092c0cc897d12f225044bb895312d6235c299870d1c0a20fc98641998c7e092c32d806504ce1ee40cc8a1f135627d4344c19b1c09066631f806504ce1ee4125865b0332271c55581971c09066631f806504ce1ee4125865b0cd61a240cc85331c0a252c55446118b7a16ac467886d11de23144748895032e14cc15888e7016e1c34308930d0ee3207c28842b18b722efa05bc2b1110a23a409880b6856304ec20f82b113962af404a84438c7e1dc205bc0b7112a233c47785330c7e1c3422193d30ce102de04a80b7157a0ac6386844305611f2634c83b28d131f244d540b7883e019434480b70e1a14cc51247f590ce21e443a887f10ee21ac0b6840705ee1fd246bc1990336253a40ec2f51295201634c8c06823727445298ab10236264a3a9c72b06e102de99c8753016d1f264dc89c9138a250444289cb0a660c2c4a5452d9bda1f0a271c1990cbe204441087c9012a026446b8811103a2014263852d02da1914271494b8c7e107c03291232671220e17d84728ceb14b4408881d0ee61eec41f894b110627044de863b083e19d24a5c64502da099417a89471296219420f93388237065c08d436f85660c841b74dcb8b96069c2e74dc9a64640921f0c56f0bfe172a1ecc3d907c2465201ac021016600d26e3c36103ce529a307c6052a21139630286af0b411386270860f09c937168fc90da9b872bec86d4dc184165432362c6c529d136fe216869308c1361e58b8b190e1e2b9a1c7c6690cce0e3a4fbc20113ed32a665493e89afb3fd45b04b21885610b4905837907ba0ec48fc851509aa00441c94b1f8db62bb658f8b210e1e2bb26b2c51b290134b690784fb09d640141bf4c698d8218142d4410d87be0432581c6c1040a2c0a617c42909762f2c22d480d83fe055c406914a97f70d2c1a6915e97f30aa480b422182b608846054bd79bfa47aa5b9c2070aea089460581dd0022011406c913e96e3081c2ba85a7255643ec92481572296088c18f8613032603f415a8b3f8ca609ea4f8c1e513e12cee087918496670ea4aa34a6f8d264592536c293050a06fa518c4832a81)) (q (ReplayFast.packedGroup 6 0x191c27d875b0eb221647548837101a1e743ed87eb180a397c9a183bb1d764cec1f384912a2a297a323cebf09f620dc3234707876e392a34ac30308d213cc0b38695076e2e847258ec51d8e1e641d78ea926a6450438347a7802e213c86591c68f3313ec754837f106e2234383cd411bbe3aea367d2b107be042c5fa88368d2b0c0c23484f300420e7437a83b71c964f041b88abf0d2a18341d78ae08d2b13ec754883709664dbc323468f83d2394a323cd4127f63aa2279c46906061a3c2798021073a191c73792b72a1e1d6473987db171e39b49488e688c8f2e340b384f522e639a41bf8d391fea377c96d8e6c89e70c0c1ce868f13b61d643ed934308d2059c27985d50bd217f42fd86470ade2e3c36784f509fa13b45cd8dc48c8f1a5427a864689e711a4a628303073a1a3c4ed87590fb64d0c42c87eb0ec21edc0d583bb0e0e15bc5c7879909e6180435f8bb124c62d840f1879b875e1efa279cb8f09e51e6637a94ed03e20d8412447078d1e0c0c4ed88590fd60e741dd849108d253143ac87db26861d843db875b0f3a1e440d581630e0e543c27787990f36135c27a81bd1cfe3b0c72e81f10d7e081c1248173060227ba3cdc16706fa0dfc1eb83dd075e1e6c35f860509ca498c4d0929e8f3713cc91a8e608f3312842598e59246a3a9a383d4c502c63a0c0f8824906c23b2435f869509ae13d40b981bd06020bfc80e89ee8d2b3b240b3837d06fe1a5430283ae8d9f498c279468f88d21a3c5c6849d1c751a565d18a111d911a3e234830302ce1a3ca6280610d2a0834955850124ba4a04907849d08b20a2c2d483af04f6285234ac1670d1e005c5c486951c8e2e3c2148e4d299217140e5469582ce1a3c6ef8e428d1f1a3c106849d25622d7a347cb890d0a34da234c469076a2972320c5f50bd23b12234c3b50c82058c181868f0d2a06f41ce8167173239ac7588f5113b617ec3ac88590fb61fac9fb934313b2141c2348eaf0d5b0ebc2b644698ade12842348eb70c0226c402185cc8d2b15bc2ff914d09ea2d84107837f076a39ac75289db0eb21f6c9fb8c050d26141c7578695246d19063478641076a49b472246958dca0f82320d3890c811a3e181868f0d2a0ed475a950f1d611a5627a83b5073a3ad47358ea513b617a417e88591cb61fac10385750776168c25986051d6d1a3e18183b500420e740b38b991c8a3ad4735820d2556140492e92810bd22dc472d8219107a3ac4752868f279e16a42b985710ca218d41ed83c11a7e02ec05993fb1bbe232c42c8eaf00861faca0391388d1f18142b38eb7032a12cc9b680890fd634fc42c93fa8c8f3b042f48e6e8c830ed472243198ade370c938430386060e9c744430386320c0a1b7d33322da10b421591f924160f741bf43199d120c6471f8e6503562e440b3864106de06f474783af0bf60dec1be856d147a19542768e8d21b618048fc849b098228e21b7c56f0bfe13d45b0837f21b611341b74641863238fc73281ab1d2617a417e8e550aea081c32084f5037a0ebc1da89e31d1607c4a628e768c8300f41bf85a708b20dba2dec58b02e60c0412445998bf61ab41b091568b1f09fc0f88b768acb129c1d383ba89c70834940914d075d11460ac819286330c641b7c3b51d150c665c8849d06070edc74842fd843206ac0f2879a8573063c0ca81590cb218d2157c57503c108ee19593e6843717dca5e41f98cb2446a09aca1319b104ce09a8137026604bc43b41d7887246520bbc655239501de1db8fd080eb098403a817680e30d8c0758982800701dc00180708367015441d8bf281ab03540d98473179e17f403c40d591720dc447a80d5047626bc47341b385d2075c47a80d511ce0bac46c81b3113a08f466987070e320d8c493892327920ae434784e304024b9c72882cb0fe5075e174837081ab23d434a81d71242287c49186470d9e1b440fc89270e0e11cc10d88b906060bf443b88d901aa0dbc15c421b92421a5432386cf0da207e44938707063a28120fcd275171e0c5a0ebc69511ea075c2ce86cf0c8e248c0fc8703124e49d418b90c926224b320fcc59d06322364422847305fe21dc22881f903aa0eca0fcc59d0d2a1b3c328884525c643fa0ebc8f503ae22e40fc847306060bf443b88d901aa194c18c836f0b1e19020fcc8f503ae232445c822f067a1a542cc891d03f215944918703124e49d496685ab0b7a070c48f819b267e4d6c10d41f9917223d40eb889d055e163c0fc830305fa21dc46c80d50ca60dbc320cb3f04fe0a1488287d483f307e447a42af83ae232434a8599123a0c6436788d90c8e430c49187bd0f320aba0fcc1d7119222e41178bce83af1a542cc891d063a0d4c78788b90faa249c0e181d714461c0c49185650c8e227432086cf047205ac46c858305fa430c0fc87a70f79288e1a987d503ae0c7445c847306060bf443b88d901aa194c18c836f167e09fc15a8bb4943f23d438c8a1f063a22e411d8cd2943f23d438c8a05919208dc669435986b206824fad1e3180e0b7a4edc39d1f2927661d4938e93a312148f149cf82724faa424c1f7144519c631c86708663044401d83308ce30ab4338884927c1272e14491ae93933aa40578da6938f0c9c1b849c5a3da01e2222c1032ab50f5622283d493830edc7d249bf850e0a4c1b649bd876a3bf24dcc3b51f91) (ReplayFast.packedGroup 6 0x2ad69d287ef0fd61edc42c92151a8e351410c9402956335647978ddf1e392ab6a62837f007a4efc917844f0b262ea45dc8bb310122dd2555c16708522a041d981670b2216541bf8aa99fea0a2c14d81b923ed2a9e27a922f00792a0621483b309ea00f41bf8ff508aa454253fc4f50b8529e6010839d13b648546b84835843213bc41a85b494bb30042f4936e9497292c6004a258972128c85a498d8bd20bf2403cc0110b21fac1dd936d0032334c23985e9035630040f88f871b7a1d6c0a7826129d5094625c84a31e610146028825084ef0acc13b4075803607c403a47d387325132128c3b504a101d607a8074877f482c3924251877e09423e8d51502210efe15683bf076e344a392c37f1c6e44d21dfc3b71f920efc25a9082877f0e744ed875b0f3a21643f583bf214e1d643ed93f70a0e00641dd936d0baa42a439286e5213649948414725a3761744a2f8f78877f17a4a26908284a30edc792421784324c4a0b7c693144901461da816f055a059c0288c41210206f47a883af161a15b425a84bf147101462b782ad0bfe2d8427a914d0d420dfc1be8a9503c6083c1cb87d300a2085c6648f43179e00640a791e524ca1d6c7e2879d257e07341658df4842f0ab42b785ff16c21a8427a8a95229a078c107837d072e014425a837f079e059c10b835f04a24afc25f93f3077e1c943ad87850ff2201c4ed94371a1e31841f492c301fa108c096898c8e4b053c1af84b50f221e74a9781cd04261f4468783e915c61c945f847d186be12d400c80b513b606ac3af817122de0bd40a443bf996e3dd412ec01924c909461af86a104ba053c1df875b13b631d418782cb04a21f3a1dfc6510f3a54bc10990db0d262fc41e1843b0dca1b4212ec35f096a32dc6f480b513b603aca5242178ca22ffc66d8f4f13b6436c3ad869307861e7491286d10c6a084c481405198723ee461b8d051ede04d400c89db0356053c1af875b0ec21d6480087910fa21edc3ed8171061e08fc9a1826104ba085c10a83bf00a11f4e1568ca51dbe3c5c7688ef1016a12d41af87d31bba4afc25f8f2127e60fa457191b112251f4e075830f02921f4c3c5416f855a0ed40b74a138c0a2d823f6c26107a202c4001416f82ce1fb427a837f06fa0f3c1cb8a79096a2974774820f2ab631a408180bb098a284c53f83bb0baa28542d480b502dd29fe3f487eb00722164a988c6118ea006c8d24a13994a284c6a8802126e1297625a839714fe2a0454a8a5d1e863f2c6648bcf03d60064a964a5d896a2974a268a150bd200640d589db016a40447bd875b0ebe0d7c0f8814f0f221e748b7814902e20bd40e64a5d8fd21fbc3f5879d0f6e216452e89db06be345450a9471196d2a562ba82070b452a0625a83970baa181426283bb06e21fa43f5879d10b22a04a988cc89503276c68a8cdb09de0d7c0f88cb7040e2a3253fc4b51e4e329476f8a131de202d4a26835f0fde1fc43db878d28e205247e18ed094f33ee478b90851a0a17a44ed82fd10b23dbc3f58575040e4e942d18605210d297680884ef1e9d294e1af91b494973e2c9b64a31844a076a512d34921b20eca511cc630396337c13f835f03e209845408a7914fa1cec30547ed839634448518c411ea23f1c1ce85e913b60bf43b088591eee1edc3f58575040e4edc1dd93a5201a128c85290990d821fb250fc6c10c0a169215bd42f23860adc9f3430f81d60c3a50acd150bd23322509cf270bd23b7a508d2c7091d03be07787f285ab1b9425f422385aa088c0ee42d9840a2c0c2b790db044a4f0c8048c0b05b2057c5fe86350ba610c44fa4a05a41e0f5c6e04a0385920b2c97387f293df1a1c17049af820a017496749a187ba13e41bf48cb8732126c73c9290909f08640029312908b17d4501483f886244923f1ca950076262a0efcfa903bd191e9ec837e855b191c156816716721f8c41d95368b7b136c0d685bc9077436c18c842b085a4c2490447e3855a4ee23dec69f05c91a5601c87912431191e1569537055a320c64a85e9190e2ce40b3864718fe1a5464081e509de27cc3d18c910fde13d41be837f19160e5c1dd83b50966323464b87999fea1c1e30292628d2b0ab46418c95190e191c63f82070aea00f491e83b5191a4ac4a628c5304fe321413081f1245e13d428f8c910ccf142453f4647967212749dc4641a1f649240ab8b71008244fc00a869f079613fa2add20f06fa0dec2789004863315bc86d85ff171e0c6457d85130b42498c7ef83e089e71b0c61744698cce53621f6c3af26a50c0e9788098855b13cc15683b71ce10ab615685f509e617f4763864108d20c0c1ce83ed1c96276c3ac87db1d524d0c60283e71d76102621492d687db11a415685f509e617ec75f85fd1d8e19043cc8302855b13cc234830300420e74323801913b606ac3ad87610eb221643c887b70ea21f6c3f583b727ee4d0c1dd824f173e06dc121824903360cf42048ebf2412543c26b8ec514c2150c0b98e5f080e0ab438d92c50af620fc96d875707da3aea204c1ab076e0e744ed88590fd60eec24887590fb64d0c1f38ba10042059c7548c05081212cc9818ebb1d8e10a49168ec505fa397c30993c723a60dfc1bd80bb0ab5191e181846909e6008434a8707076e191c29393f1036248243f184d70ea22212323c1b7241e4f04010839d1d7e))) (q (q (ReplayFast.packedGroup 6 0x17c452e8b8f1496333c5c792db0af626840b38c65017632f45ac80b103ca4d4c9d983d706fe15642a48a791a5217f41b388bd11f600ec108832729d129e6372947722d1292e1cc84b525b615ec5c78429004200648f2875b0eb21f6c9a183e71552292c7a38be914f12aa620492db0af62e3c2148f85189e29e64d0814f276600341eb80470799297696d857b171e10a461f8da71ee2006c0a7935313420e5c9d98d0907ae00845a1875b0eb200343ed80472a4a4d0a2f8c3d9092229741cc8a790be200845258aa88be32e3c5ac85f095532e3c5f485f094f30f6425d8b8f189e17c252ecb8f187e17c64d08a5d276513ce5c7846503963c6c5e189a107324ecc655802114ba17c45a1875f10b245bc3f58ee51e3612d4403936d050213cc79d4a5d87ae10a408592b123a6015c512d47528e50f66214915125b6042c1ec92e0944715bc9314a138aee4bea4c6cb55107525b6624883a8c4f32ac59e83188be3355c5c78d528b8b15bc2ff9349063109461db813580a20ab409a85c504a217c4693862704060a044b68d09073225c625a8ccf18ca17a41af83bb232e50da4b6c2811c92450463d8d09072e20248e98d1a8c4f34246678cbd096a0e642f484ef28160eea2f8d2b118ca02ec6908d09199e02c44d08a91050209fc13081f11159094600c8021073a0ab431381e30be225b4101828104a23efc25a80b52a9649943ac88591fa21f6c3f592db27ee0eec9d281d123a616b466980bb097623224b6c01900420e744b684b52a9629743ad875910b254ac7a3496d9ee226347df45f1803200841ce9095096a552c932875b0eb2216485887770fb61fac9a183bb07ce25b425d85f1217925b621490d525da54546dd8113244e38e2313c021073a0ab4313896d15220a024b6d2b104a235cc90a93bf0eb637e4318c039103d189e9588019212a36ecaa5875b15224efc01c8281103e38e22e2c135055a3ce478d84b507323b942f483bb0fce1fac65587db10b2008460292151e5a355c96d810b106e0f7c26591d31b7e521c2c045c384060a02128cc01235625b209ac2ad026a15d410392b104a2170c35f89a90b4a17542e286270c61201e1af94368c634ac4666923d298a288a313c39d26de29e22e2c4b5094648d484445c3840e4ac42ba82ad0b86171425a923d154e53146928d230bca288c66645c5840e15d45538d068b87081c2ba82ad073a00642e184b523ca21643f583bb0baa169401e8aa708b2548a2e1c207256215d4156803d247a2a9ca62827f075e400c6d2909306f6098491a84b90c622b22128caa7039504d612885c50b8604d4313430d84320c32313c1670c4e0ebc5aa920906f613b44b846278d7e059c3028806826b17142e181e30d7e0ab40b3839d0042006409a84b523ca49943ad875910b21e743ed87eb27ee0eec2ea862714ba16b49128f45100f16445b046278baa1afc0b385910b424b6c5124135841e1afc09a88071552189c3b087b712da16445098fbc955345048b983ae900f42442c886051d291b1625194128b870ab40b386c5100e0e64a6293bf14f6170c68c8cdf101231e253dc42909763d2c540915107ae35dc90448078b86341a362c2ad0d8a531435f8019073a201c25a91e524ca1d8442c8be30f6e1fac1dd85d50b5228944b684f51f9d289627a90ac900f4ac431381350eb61d843bb87b7100e4efc4b68fbb1e82523c6f9496d8bd206ac9db48078b864242362c167085212ec7a583dd07ae4b6c8a885712519189e010839d13b648546b5436394a6334c1b18bce8b8b1714403820f06e20ab431384b5073225b42618a2514f6334c6668bcf0d8a332a53dc20f0bd2294c56f8ae7075e166c91d89a122e62b94516827f02da2b0a512cd2b1a46347467186c586c613d41f486c506fd25b60b392db0b231654904859106fd201ea6285c525620ab40b383710c4e201c25a8399098625b451284f509fa0ebc65d8c6319be09fc53d4a25807a0dfc91784590d2e3fd43318b5b163e2d424b6ccbf1a563344671836303ca2a32403d2b1055a059c05d86270732201c54083af1a4a318c305896c900f2a0469146279a1650646868cb5026a331c0a78dc68b8b0ab41ce80210b8a083c1b88627075e0df48a08f350b2a02ec53c87590fb64d0c1f392db098610145124627841e0dc400c8021073a189c26191730176289425a80b524ca201c47a8be306c6334a512c135144a2aa46698d6b09720d8c05788f4955317a452e82fd09723dca512ca25100e3f02313c16709ea0dfc96d859189ea164455445c5855a4ac405d85c509862aac1d792b1073a182c53c86270eb21f6c9a183e7007a3cd41bd94c508b20dc4807840521252aae15692b1003200841ce816709ea26841bf803d298a4efc13f83d7245e11641b892a1292a2aac25a9265100e2f92555c13518862f722e2c1670b8a0ebc2149209007a0dec22a83d722a235da4b6c0b1292517160b38a8084a3072c12886050d7e059c2e1820f09ea0dfc5b08ff5132625b22e1c4f50c1d09460e582ad02ce2aac2e2820f06e2170c96d8251098632b46518c9b194e13d41bf836707d21b169f98ae28b87165459e85c28b8b059c2e28ca3098613d41cc8aac8b8b10a459e85c48b2f165c3624aab83960ab40b3839d00422aac26184f522e62ab40f18ab1156a3cc478f8ddf1ab5) (ReplayFast.packedGroup 6 0x3bb4465c4d72411221632b837e9083006c7f9431b863e0c6a40acaff02e11fee29383ae8fa3062ca93885487b312ec1ec40c5818a0e04a9087d08047276c3ad876100461d623e8c381018a01448a085270f730e041d740238f221edc3a887db004517c65a086848737315c5b98c66818b0e04062839b024d03161da83810be2031493689590be20e041da8383018a49b415683b71a261be4841463f8f6e4e1a062c381055a0ed41c185f11ea21f4436b89590fce1f4c062948722fd03163f385f10702482426b87b9021200f40f180c5076e3c9468980210c7e2de23f3c7b310b20edc79292b71a251f4e9db94831e491f462f883812412135c1da8f5102ce0ab41c18ee90f123b7c6648bcf00422de4a87875b1f961e445b98f4303d629823c4c4d70bf61e243dc8b730fa24edc66d950f20211f466528f270f774fa497c88848f731d5c7788cdb1e9e053c0108b790032079493347578bf6516c3ab478989ae1ecc3db88590ff61fbc442938f09461e240108b79176e3c9c9ec8f208f132d3c68a93d91a1d1d5e2fd8ed1196e4edc01091ab16f118fe3ad879114c10e0e1c0812684cf07fc0ab81df0765092e0f981f10501008e2fd81ad270e15040b985430492090c32f850b049618fc1548267067a0d9c3dc87bb0eae210401192c507d60e0a3a2d09b0936420a36bc5ed0bf63f22330c3af1479185e07e92aa84df09bc52745f18702149c093450d96c2098e71b816f8d5605bc36885132629093e354847282a70ed468a404b89f620dc05d920f278220341bf83cf22c60e5c0b182ad0e4620dc1db82810eba1d140828153009603d46d38d631ae617a4a3f91550fa5012e140875d02a61d1421780210be2005c0578b4310f21d6c3ac84e100721f6c1278815129e000c1c18385008e012c13186610a1a1b5c0718617024227ba2f8c2811b4e17c46b94153804236ec7ed909516860d7c25a81528e8b0a043a280f501d634d23aecd2712e234223a2c2810e8a1d7423b8d730bd21e2223bc02108ed1e266b1947d1ae51d761408df91c4e17c61af85e90be21f4a3a2c0211b7638e423bc017015e11dc5a14723a41e4f0427d8837101a059c24e820d053a0a2c14b829b277e2a0413d822b02564cf4022466b86e22b822f8c7f10f1a1fbc3db84b5029202d40588c6718b2315c62d85e928e107261168aae824f014409383b7055a059c1da81c909c642820e4d38909d613ec8b18d131f920dfc841839700420f3c05a81c905024ebc08481031b5e38ac5a1801708ef1d747f741c9896a00840e48daf16861e2440341c986fe311471b83db0e4a464c35583b3213610e44048e2a824f014409383b5076e072493690a0839317c41568167039213ec1bf8d0528a212fc6898d0f27e60fa423b8c61017602c448941c982ce13ec25f81c908ee19ac2f48d6d1f72377c7e2466ba8a200841ce83bb0fd621645a18dab1196368a23bd2ab041a13ec1bf91631c6e52b41ed8089032a159c2d185a9239a15cc23b89930e8907260e490828c8b1fbc3db947e8be30ab4853909d2556128c68a925d210a12fc9f980b507d2377c48980851b6115ae01c879d042e01ce0028072824f049c028448981f20d7c9004127876e049c936880e824f17c41568127073213ec1bf951b079e4aac5b880e7076a12d40b18d15142a32dc66483bb0fd21fac3f880390f3a1f7c3c6848918c202c44038003084e518c0a44489a95a404c66d894b18e9049e15684fb024e0ed40e4c021073212d48538fc90bd24d7c1dd81a90fd21fac8a5879d10b23de45a191e5043236bc00281c9295a06d60f38280824f13ec1bf83cf073212d410692ab01ce12241dd85d50b4616a497585730ae2049c1da856a824f194427d81670c6a1c941e086450246049c0948111036a5542322d139091e1c8c262456b97c217a46234489816a0e6425a87e70fd61fc43ed88590fbe1e349a193f70002109c0a183e70a0e06a43358113238215ac0228605098a12222f8c5f1076a42022f8c2ad0be212e4257849102ce13ec1bf90831876421c10692ab09ce31a41ed83c10fa117c62f88627876a34122f8c2ad09f617c4308c3b5210517c65b883b500420e747dc90851ede17a41dd87e90fd61e7442c8b431b4652b48098fff12963892279c6a12031137e30284c284a315d4102938082a718443af405180a2094406ac3b709e60ab40b385f109be03540a990ab04ba34820a9c4f3055a059c0a981671319054e12e896c81ab137c15684f302ce17c406a86271342059c68d8b5906de054c63288e318f6041421793bf076608448c983d7299a4b8a0a9c9a102160f7c41b81c11b7e13a490591f9250903561cc84b50b56059c0108019016a09748ec875b0ec21d6442c87910f3a1f6c3f593f707760354625836f1efe3f440a78019035607946aa815302e103562ea856f22e613d45b094c501760dfc511845301a9137e15684f302ce17c426f908f187a20ea26fc16709be171468444df803216ac0b38627187e3efc1b789db03563dc43ad8759029e07943c8879d0fb63bb40b893f702a7131c32284df28de054a313c1670b8917c60e585f1096a0e64525862707d202d46ef8c050fc21ff4405842328b20f3c1bf84f51aae39246f04a4b8b8a3cb22f8c5c51e3513ce1db8b8f055a059c27985f1189a0fb22f8c2ad02ce)) (q (ReplayFast.packedGroup 6 0x49c1c182ad0a4e03147a883b7022e33246308d130bf6006c222832519b5045e01183b5024e0e0c1c082ad076e149c7a892b72a1e00643ad876100721e443db839b015e0ef422283ed1f962f3c5b9826100da3d0c005811687db17ec37c93b71ffd0ef636b935f21050e6e1c082ad076e03146d78d6d1b6211145b989da864b07c413093b701ea1ec43c887530d29049e1da8edf0702008c1da8127055a03146a88ca5002e4bfc8e383b71e4e216479292bf0fd63c84251938e83370ed46644023876e008a08bc1eb02e1008e08b8023038a37e45bd849d07020ab408b8023018a34bc5bd8df90336059c0e2805125fe20ec6fd419b804631b408bc3b7022d04de21491512689045e0628023033635cc09b8527022e0e046678477079e548a0d2c4a3203e1dec1dd419b8336008c0e294c5179e045c2c881370a4e059c0628381241213f413f81a5049a00845a192ff0eb618c4773424d8a4e0e0428f8c9b19a2098428483af159506965c7883b1682300c5f2419b80460714a628bcf022e164409b80c51a8e35ac25a81a51ade2e3c6ba85e107761fa43ce8097246a357209bc117070201440b38023038a03142c88d731faa13ec333837f079e11da08bc3810559008e1db8022822b0c94547402387020ab40e280c50736008401193c10b220a041af81170a4e17ec0d8920909ae1eec09b80af168603d43b087590ebe1edc3a887db22de091c2a08543268605240a0819b0cbe0f9c24884a3022604549768e32826f164469a8dbb0b222dbc9e0828102ce0ab48f783ed1ac61b146db4117838a4f04140802107020ab408b80af168603d43af916f0292128c25a908f02ce0e0402584fb211630fc9a2837e822f07149e0828102ce0e0415680c51a6a36e45b7804b09f6369c1bf84b5034a4d146db4023873600841c082ad038a031402885270bf606c490484d7022e093414093c71522078c0118b430eb61d8442c87770f221edc3f58249271e04dc9138de114c237aa011c0231aad09360d885fb00420d7c1268b430eb61d843c887b70ea20a9412385410a8637845e0819b022909362c68d56822f0e040e2839b00a2149c90484d7036217ec0108167055a0314a62840d0cd62d0c97f875b0ec21e443a885410a86197c28581151bc60a94704411580422d0c42c87eb271e1d643ed93430eb61ddc05781b1009203a423b87a719c209349138117022a0ef415487f68cd719ac6a4950f1b0919ae1c082ad0df2353c2c6c1f100451036a62883b16e6436c14e829b081a267c266804100290e6e0e2839b0b1a164463d458d873631ec1c08051055a071406294c50bf6149c9048c5118d631bc26b81ad054a382c9db439b87020ab40e281670736164433593c1050216342c78527018a2d6468d83ed0eb919ae062866798ca4f041408d2116b234243ae84fb11c60dfc9a28d1a8b234f04955925d0a02083424e845508b248bc3318665132616a42b787410e46182a1cdc381055a07140288527073616342c78d1b24124b6c265921d2a4516360628c6487370e040288527055a071406294c50736163c2c68575040e48d41108b73241248f46538d1d17c6206c13f86668b1b0e0415680510b1e53142fd816707021c842c68caf193a1b04671458d8702059c3908527241213f4a6285fb055a0d7c39592db0b2216341d78a7b0cd51cae65c8ca71a3a079c4f9472190762e3c5a8466783e2098433346c18a1227c21cdd4c50a4e0e0436081c30aea081c1108b73251231540de839b18b6206c0d6850903e227a2360c1670bf60e0462a8b3518ae07944f9883b18cd191e2b794f521b50c3e1af81e7061d163e251898d203d088e2d386c10c15032e0f2801b270e098416580cb0f6107161db81c5076a37d40e28381024e059c15683b5018a35b46648fc917c2300c23b92ff1f8a0f3c3238fca838b0edc1c08127055a0ed406281c51a6638ac63a802125fe06c45a18e2d0ec221643db87eb043638bc92b81110b1e380c9558756838b0e0409382ad076a031411181c513ee47bc0e3cd131b5e4bfc85341c58702049c2fd852702ce0ab40628721275e039c3958049142a1e246898021002e06c43d39001168607140e387d3a5261d823c4c38124d91cae293838124da36ba390c381024e031408892ab1a2636bc1408f7914ca0b2c3d342238702049c0b382ad076a03141118ca51e4a2edc6a88c0308ee4bfc79083cf0c8e3c9a111c381024e149c1da8f51037a0ab43958789040600f407387d300360124111872125fe142468982210a4a0ebc51d47218092006c68a90a70f4e1c842ba921284470e04112857b1462088c1d9814b00222ff480094c10b9a174c689860113a11f4e0628c610df2368a3c4c381024e149c7a885fb055a0314088919f05021f9c3e9472b8702049c29383b51ea217ec0b382ad0f1227bc00d8049142a07944f9872b1a26345492b8d1704361fa43c8894a942b32dc7bc8bcd180611dc97f8f75079e191c7bd49ef818a31846d78d61107a4adc6d8885924ae1fac10d8db28f130e040938527076a3d440b382ad018a044401e82110f1248224edc5271ea231846bf92b723561d5a4c6c77b271d163e7018df51a6627dc2ba820712da377491e81bd1ea2163a4b8c27f13b925b61038575247a13d41bf8a950b4e030493745ed8bda17847ed494b83ca) (q (ReplayFast.packedGroup 6 0xa041af866b1e224adc3ad87610eb21e443db87db14c208fc12483851ed2084c2ea87748cd7008c74f907319fe3ecc0d883812412135c313828101f20e8c3359209007a479c994466b804647bc7b4907319fe06c41c0920909ae189c14083a31d3e00ec07e8e1f059618cc83686ab05ca0ebc54346338932504a313c023290e52b47b48f1100322f7c95b40d1804e06d406842d78fbe1e1a068c0231b3a41cc8328fb319fe005c8e3875f22de03441408e9f01f60d7c900905a81a3008c8398cff1f66005c8e3875b007200841c08e9f01ee0b5c78886271ed2080c2bd8225286a034470f46278f2233fc83988cb14c10b5e6748e1f144e416a013c1b5004e0b5a29acf19179d009e77490db0f1215bc0118381037a17dc90486270c024d242dc86e5004e03f439140279dd22dcc1c0856f0b72436c34c84ed087618cc02b8535002a009c360462780f215bc1b884e313c2166c2cf86271466257c33544e389c601e22fbc5f70e4233f2335d0db0ade4d2437885b927b2478a271c363295e399a16fc4ab016a23d2137c15911d2530c0c8910d00fe020c13742d7836a0e0416f84e30cd62dcc011807905ae072c7d88cfd1ece366c74e81ab003200840a78261015e4f1216bd0db037a008c2b7872105ae18fe31f837e85af0e0436b856f2692008c03c8b7321b613f42cf85b904fe4b3401d8723138a0b5a391cb4b24351c862fb8cc5035a3282378c37f0b4219447fe46d78ade4d2486d803d0b46044490d828f22921b0640d80410b9919ae86d802300f215bc1c086010cd6166c904466ba47a00f413f8371022210e406b86d114ed0b7e2b780230702083c92b844505b2138c34a866b2692168c99684d70b72189c34982df27b22f1c8a4841d16ca3b5c5c0801d035a1d3a34ac02303963ec467e8f671b363a7470e81ab003600840a780af009250240bc466b8baa083c1c084e3037a0b6492b80230cd617dc1d183af13c519ae0118381198a317c6598ca11a0632240d6801b06ce0924705894a8ccf134c00a83cb00bd197e95f82df0242442400780dc8c7f26cc2d042d792ce254c17b8950836b0b5c0f180230c7e06d401e810905023ecc0f88f10836b18fc0f1802322ce52b47d981b51ed118fe0f18023070249b416c8ee900f218c479f81eb1db518c60f381f11d9d17de7c88fb1035e3b6a2f6cf6303ce3eb216bc5ed0c7e008c2fb8fb30bee078c0118a491b3a41cc8328f110af6089400b91c70496402416b875b0592546470f45f78042078c01183810bee0b6476d8fb11ad23cfc0d7801921c6053c0f5875b001a01e402484451be117de0f18023070200f416c80e70c62005c32f81f103ca01e47b18f671cae495c8e380af0bee3db232fc01700463b3c78581cb1c82079c8e380af00f21d7c92b916f174a3c5231fc5ed00460e0467f8cc503c60b6465981e519410b6686d856f044a2dac5b9946b14620b6416b801117fa187c30d843b298212142e946319a9a07946af45ed8bda078c8b3802100460e042718d9d1ed241cc7d99065036e005c0f383a3242a01e43ad875919d21ddc70f8049140d189e149881b0f8d17de3af916f174917b6011838124da33fa2c6cdbf1515150e2f68fd48a3f1bc496a450b8bfa429223bccc90bf63442206c3df23f235ec1d943ed8dea130a1dec429081212ec3618669234d0e6e21c92d4873315bc30085ca87071804511424d90b2471a0e3c3d724b907162b99318826b18149be4117878e0fda06ac5f7038903161e88a2a80bb53448dd405186f60df41ee84e92009012e35c85a08047008c1cc839d072e2c3441c83b71a11008e06a805d022e008c082842f018a0e04156804b0b064aac93c94c5026a0f745e7852701760ebc13f920900a203d412680af10e101466ba8c592a1e351a025c381022e0ab4011810501aa01740e3805127822f3c07a804b0a4e17b430383af1315012e1c080d500ba045c02583b71fa901460e380d500ba0e0402883b7199e3f6c77280172739071e02e80c5076e35ca06ac117004610bc86d81170046017406a8a890702049c1db8be8824f0ef42ad405d80ba045c0118105018a0e0401e82ad024e4f0495581c70a4e17ec9048607030e0edc14083af228e1d720e3c11700460414093918125564f041c082ad00ba03140258979076e0a0485b8d211f0236e4a3f802123564852093c1170046041401e80c50702014429385fb2412049ca6284fd04fe071a093c05d0702045c0288527004648242fd8105007a078c30383b7269e1e6a02ec117004610bc86d81170046041401e81e3151210bc0628381055a50ec1d980d52782483c1db828106be0e6c02e85fb024e0e0c05d80f5016221bc4388993077b34b41d7439b876615dc24884b508ba30fc8024383a11e30fc696412796de34b46dc405d85020d7c8b683bb0fde1fc43db878d048a084c0228113024246445f980f500ba2dbc8c940d5822e008c2178105076615dc8b6803d0702035410885272412487409341c783c653142939209075e166c2cf87bf0fc62b3458281b1035a0c2c64e41c589420eea093d2fb27e9045e1c18527024e0edc0e283b5022e03141c08ce9055a071c9368daf1a263f2436b82811ef2008490a81b103ce18fc3b041c7a3de460492581c6864b01740724117822e049e1ce83990c4d045e1c08023076a) (ReplayFast.packedGroup 6 0x436c2b78439055a0fdc0d580a706be0ed4608903d2466128c1be83970fee17542fd83850de240fc02583190d81029e0138ff080cb436c03292bf005217040de8b73283e10c435580a702ce15bc9ec856d06fe189c0cd82fb0c6a1c9431f833b0c96196405d8601072a0dc4163826485f7078c1cb8fe121b64afc01485c116e615bc28d885d090211d42e585d3073217542ce869b04260dc401d82fb035a14c421f83651a2d10fe2cc8c9701da31f217dcc79197650c4648423b93d6288401d896305ea0bbc17d8a0f145e29a4159823a870b4b349ed82e080cb2dcc01480a721b601942e081bd0796186c34c8693097e252c1c2816d1ea214d41b8867d087e2bb43538ee3163910fe69281ad19a50e1625f894b02da0dc41818a2d06c6325a0b6c56f0c021b9c8d14065a83e00a405390db02ce15bc21b84bf12960e240de8919246618041bf862700760e1405d83e502da19640328f510a6a03e407d8c5280cb0dc4516889d14160d8c0328c528713436c21b843916e6507c2b7882d0bfe145c892822925d616841f082e10076197c86d803b0c022dcc2b7859f0d721b4219dc389070e12041e485d3060f4c6c00a430390e228b210ec9ad06f5029e86d8307005217040de941f02ce15bc053944727b210c41bf821d03760f9405d86010cb2192c1b882c704ca0e540158481079206842e94265a88e507c28e85bf060508760b3941f014e4f6431381e30ada0e5c1838b73288e43d435590db005217040de856f0e4a146c42e848108ea172c1cc85d30baa16741b88f35042600ec10e898f035e0d942398cd30486047412d8643220108763238531043a3e44a4c8264843b1b5c4b340a796e600a418390db0796087405389e70b36044401e40a7a1b60c1c0148b7307961a7c34986990c3617040de856f1b96173c2d084d30cce08a4144809f014e02ac1b6936502220ddc25f868312961d0c21f890d201e119c846421da1b60c1c0148b7307961a7c34985c1037a160c25f894b043a18041b88f3511d2286c52c8a57145a0d8c19d443f931e06bc50d83651106296210ec94b16e6436c01483cb0d261a6430d8a630b82507c0b3856f0ea6372c2e585a509a600ec1c6936506ee087439e8371201e334c0d58a55087e142a10eca470439252e8a2849516491b5e1b8895312aa0d8c1788e7e8b83145c1f083950d3228320b6c59b06fe125c25e83e50cb200ec4ae899102da25ca183c9510bfe06f430085d521b610dc21c843502ce15bc014941f246613041bf837d0c4e48dc7cc83970076125c1dd87eb10b2191c1c283e50cb217041838a588b833e440d7894a860f0dc4516800114160d8c1838d3a870b10dc21c84350e4a0e1442e90c10dae1702323c64712ba265c7c88e6e92bf03f401e495182ce24624a5cfc7179e03ec6b849198ade4d2486d843724660dfc54a85a10ca20f9407e86d091d30ed47a8450b803e142c7e346d1a69210e436892730dce146c26a87d50b9a004c02180dc919712bc647487194b21bf452d47538ea61682025d233009649ca40dc36109421fde5b1824886f30e3c86d912f085a10ac8fc930907ba0de23f3c56f0bfe4d241d9938b15f60e0a3f1c3b519491efe96a8d828f7717ec1d2944c8eaf0b9c199474d8162108a36bc289253919ae3358ed91dd6079c766466b8cd63d240f28bce8cd707ac0f88f3c8c8f0dc41b1803b13050f2e1e5843b078e00b21fbc3b51f3d007e2fd801e837715bc9a483b327b210c40dd837e849b1d5c3354027804609349559389041a009c9df8bdb0c8e2e0c1fb4647849a4e24013820d15222ec41b8802309c64ac42b792db277e127403c8669053a0a2c14b86190c4619945ca8c25025609ec8ea8119137626d417989c287ef436c9c68646849b093436b802707ee1c8677485ff0ade13d45b08e370de205bc8c1804122910fde12686d71dd2009c2ff856f0e420fdc12686d7004e17fc2b784f516c20dfc86d83db12311c861268721004d0fde07e8b4b21b64d2421c8437224a168415b92370ca21b9c31a8e750633240c02193ee84b31aac892924c849b18540118381049a3b5c5ec883a849b008c1c0824d175a2ebc41d424d8f4e15bc96d80230702436c21694c500f21eec17281ab049a415c6118e1b1eca0e842e282cb037a0ebc50c424d8702008c3d3856f25b653143dd81ab21b610b4172807908560fdc126810b04a617140de83af0f120c6451b83e91c2d094e12c825305220a0caae46958fca1d8c600431987020c64165895301d62e5441d431987021efa126c381004609345c18b81107509361c080230f4e01e43dd80210fc600643a68d3d16ca2da4a4783190ef2093434a47e3978e1efe5e4883a8f772d245a3883a8f4f4f1c5b9479b808e48423c4c3a1074641623bdcb6916ca18d23bacc1d183618d23aec4f516c21d4e3a9837e8eaf2d8492e87538d264b523a7c79d29c91cae24f86888e470e5c7ca4721840e453236bc0270bfe15bc86d86c189ea0dfc1e184f516c24de41bf466b87662d844d9925c8c4f15bc91e85a30b4e18047fe40278b06009a258c4a909623a5a1e5c43b09a60f2c00a438580ae015421d42d794c60eca0ddd3790b4106d615d81ba81a312ac05880f70cda2e9416b80c4804f06d401380d100460e0483990651f663a7c67f920900420e8c0d884d70c4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19470687bd01e60472032c04b004e01c40de8f9b21b601e477c81eb029e339c81681af003210d48158e8701f20d7c24c80d100ca3622068c56f01fa25544ae837102361cd439685b9269901c62b790db00e22e3c21580d10bfe145c1f087c70fce0a4454140d180e25314068419b82de0a141a5827d067105be19b8335056609f20b6cb8b0d090346025807900e217dc0de90db085610b42b79295283e1e9c5cb868526121ef41c1837f09c60dc43aa83dd04fe4402065c631019501c65be8070814f48f44b840718096029c67e8cf9198a01c4774925718be340c644816f072e034467b40a782da01c492b8ee9009617dc0de90db005245240d2816f0982029c1bb80bb092e439444e8a4323fe105474b416d888a01c208ec2cb0335032e0f58f3e814f279c8fe837e80e3029c0149149283e012c2fb81bd21b6271403886ab037610c417d84e306e200ec4aa407196e600a486d804b079612fc34c869302da01c2053d0db086a012c2fb81bd0052452448c8601098a01c62718371092e28b2032c261015e0524a7d81708097012ca628027009601940b387a700e2029c065883b055a2fbc3628bc48197012c30a806502ce009c5bf883a814f012c0328167004e2f5441d4071809601945c78167004e304c41d406580962e3c0b3856f21b610ac03285ff014e4d249dd838280cb012ca628065009615bc94a8b8f0f4e01c46538c6b1936327464c86c518fd01c603281cb21b615bc02592950f4e507c0148167037a10ac2168b8f00e23e442fd930906fe0e0c26183dd089a3e641b891f90b42217447687ab10460d9410984731bca3b54a188e4e80e3059c7708dd71c76300c3428d4680cb012ca62804b00ca06f42b79295171e1e9c038816701960e5c1bc40cb971e15bc94a87a7019617ec0d690db0f7a507c08e81f10476180410e80d51036325a10ecc771972347c165836106e2285a08ec16717c631bc3428c850b1e316a065cccb18da059c2f88c591906238c663407199be346463c8ccd19761b1464840658096531486d804b283e059c215842d00ca0e5c9644065a1b615bc02592950f4e1ef4a0f802902ce06f4215842d171e4c24342837f0706130c3aa83dd089a3e641b8803d23f209fc2d081e30a3621742ea88ed0f56208c1098065035e14c41b2847319a6440417f811d0485019603881ab00c901c61b88bcf19a637dc7e78e6f094201c2032c37100ca032c10e8e7f1cba1fcc76182cb04b1032e5f18e311d7242bc7be8db50bfa032a032c3710216019410e8e7f1cba3b0c501825986c2285a10ec4a306c6285c3fb85fd09a101965f18e311d72154c7be404b804e012c4de825924ae083c0b390db00ca0874053406580961f8c12c804b0396495c77483a9076a3b7c7a88d511e52391425c806526d90b1e36385a684b3009c02582591379099634f82e084b3059c132804b0396059c12c92bf21b62dcc3de81bb003e0dc41638cad194a32746358c9b19321a9c1b082cb03ce2b5c542859d15a90b1e0b382590376436c95f8b730f7a507c0de84310d56012c16382fba612189a163c371058e0bec7c88ef11bba3b4472282cb06be285a0ddd41f21b610c4355856f0c021b942e593090a361c940dd42fb83c6072c1d482c71f220bec71e85991c9d0bee257836305f50b1e1b88bcf1d9638ec6eb8363007625d212cc25900961f8a12ccb7d04b1099686d80290712170212cc04b02ce15bc12c8627076a2edc9198ddd1e423bc45b98edf1da21b1472242598096072c1d481e3076a3bc476f8f511e4217ec72280d586be128c3fb404b804e09649c9825902ce012c10780d5043a495c01382ad05b20b1c1da90450a163e0c7cf8f5709720992163c167072e0ea460a856c84cb0d9c0f287f684b3012c06a8167034908762b783b3086217fc9a48258834b15bc1d984310d56083c774923d283e4c245c240d5804e03549c9804b24ae035477490db014e0ed4687847718c211146468c7502de0e5c0d240d58096495c1078027043a0ed481e904501aa453481f40d59dd2362c1d480d50fd6216459980af0559098e8238e131806363a10ec04b24ae083c774856f21b6029c0de923d098205bc1cb8497017619f41da850b1f060eec44e8a570fd6216410e826304ca02bc9da8ea484cb368c37c8d3e84c736b40578eb0843b334c7e3866d1f7105be107856f247a436c774821c814f15bc2ff85172461019605793668097436c5b9804b257e1ef421886ab004e01940b3866b0ade029c6758cc3168a33546588c71059603cc13185ff224a16840b786b919ea0d842fe837115a9098e66181bd19de06b40cd40a78096436c0b3856f014e17fc3608b6109ea098a053c0a721b62dcc02592bf0f7a009c03281670cd609940d582ad058e304435642c782ce009c1af84af05f6305435642659f3e3cf46f782cb01e60992053c04b02ce436c03280270ade2fbc9ec856d075e17fc28686c080970194013939316e60194013804b1fe2029c7078f9f1eae40f436282ac814f059c86d8a6306323fc45b987bd0cd6029c0d582c68633436c2b785ff0d8213d49a48752858f19ac15684af06be0b1c17dc3a90bf61fda163ce131eb61b1482340a78ade2f5479e8def01e60b2c0538265837a3e8c0d7819b92a600ec4ef40a78bfe1d74360404b804e01940b38b730cd6) (ReplayFast.packedGroup 6 0x1e443e280751ec216669e380788b1f163ca5545938d2a30122c7c56f07724154814825d1d3115be6818b4919ce2d1c67b8c890ada26842b7883722820f7c72484e9072e31cc8fc88092a8651ca2b7c9a119ee322424f8ce707d202ec62f83570efe31cc2b7858f27e60ddc48a891712261614229891a8b1f10bc08292e308c21b0c39a807904fe0d7c478456f968e2d241bd805127e634042ee89168adb0ee467c45538142022a2a1c0ad24fd14fe8ff8c5f06af02c41ab438b99120b1c69e8ddf1d2d0d5e8ff8cf6854b3be41f48f0883a710dc2498e9680ef074c152807681b70ecc2e785cd06ae0e2c06d80148727464c6b242a58726074c1528ebb2156346c37c908a8a730df41bd8b9d099248720c2c18523d643f20e7c1d5039e553c1d94533a83e00a40b3837d06f64d945ce8cd70caa19fc1c683c107f214140be83750512156c34184bf12962c5c580853f14a9145e1d685171e4614b2298c3ad172e0df41bd936509d203040bb4099a8ce02621c9c1d300ee074c2988167134214cca0f8029075a497c1bc839306f60ecc28a83d7233a4e9a299c167055a008c8248c13206e17d467683a726be51340d481ab0fde3bfc3db84fb2782049c8a58be3209651fc7ac453183a6059c01183b72166412428ec3ad06f60df401483930a2a4d940bb86930782146440b909f24be12fc06093a707f21d1ca4389ca8a1b46741d942a5876e074e0e9950720da415c7d78e9b054a41bc2ee8cfb016a1434786925f278254845f18d99017607d407a91588a1b415c05a85dd03e600640d582fd1eca4f1c5f1835f04921ec43d9803910b247940bc902b000e20c40368d98854b3a6c7d78c25184633ec40b81271e1a07cc0d5801920ae3094611881706de40ac7b2802123ca053c3ad87590e921e443ce80470f8a073426b82c9106e0dfc6cc87550092481470d41d3aa0e3ebc836906b0bde074c837850d17c607d474d851d06be3c340d691d720d6136c7d781ad03ea17bc41387910b160a940b98d9906164ac4085883723ce258a28ecfaf17c607d42f78faf17c63a6c1af851d03fe4ac45478cfb23ba366228ecfaf17c63a6c7b2821928fe50c43d887b31c361e7442c8e4921a6366467d8005001206c48bc41d3aa0e3ebc835850d0a3a3ebc8358f0d035a41b45f181f50bde3a6c0de835f13d608ec517821103a62fec93e916c8a3b41b45f181f50bde3094611855b1d360e5c1af8cfb036209243d98859000202b405786cf1b3114367d7906d278e4f045488f651e1a078c82b81ad09b63a6c67d80b514c20eac3cb850b8ec2000227fc6930daa43c490644d193d64ddc45e44b99e0a3fb41308d9289630ed4821448197ce0d34a32447781ea261223ac6970f921bb220fc37106c62b9a132c14f06c906ee07981bb04ca3ec219bc41f066d034638280d108ea1c6c3848b2c88eb03443828af30e022bba132c5e720e9093624b84bd01a106ee2ef85f91f6903ce2fe801f0bca3f5a025c265264d009e0dd80f3004e0cec2ff856f2692171402584eb049911ce2ed8542818b12ac0624467885626ba226cb370c810f0e0f283c2887f12b4258443788ca1caa1cec39d0f1105de334817683bf0ec40ef44158e0619c21fbc2bb037d0e0e5b58382806b0e8401a4169861205a21f9c43125b90f862bd8a3087970c9c4be43c58e4e492a1adc43106b50c6e18d91d48787178c4f943998762164a1c4c4b51fcd0e160dd9288870751ac2994379875a2c821b2c5e71b8d00d600b8034854f0a9c40e435b80b60fca0e4c9f9039228b219dc16718190b1e1568e86837703cc1d781ba81e72df402580f3041a012c163856f283e0f142d185a70482495219bc8b929de2a6218cc9d713aa1bdc4e942fb962e0c6458c423995ce2a8411c8a54858f0b1c025833704160f142b780f30b46169c12086c70d6a27eca0f863485b31c4416c42c785f6012c19b820b078a15bc86d941f086e10e45c3927309fe0b1a17dc04b066e082c2b780f30b4e1ad417d90da86732c6c58c86fd15cd0cde02585010096083431342d58e8e0b5439f433580fe512a18cc6f716350bee21d83c324b90bc61e4801485c321bc4c0898685b31c5c38e8af4856f361c15b8b1d0e322baa15bc7130e221c2c5744285a3c2253452b427d86b627d212cc999134a266c4d141218242442212bcaed1dc62c7437e8ae8843b19a4a0d40e380aa49cc07141bba502012a0d2c1a515a22b620d2c1a506020bdc56941a5956e0bc4561411d8a7214dc52b411b87820e52079c5010095034638290ed162e1c0c573407180e229dc4778ac505e62b5a065c6d904ae2cbc37f870b15ed01c61ae901514ed01962518c8c8097012c013807100ca303c606883a80cb0194065820f2299032e025807900e2009c8148ce71df200645b98f9b01963d4c0d5814f01a2383416580f31b12098440a92bc81e7012c03c8071004e40a40688e0d16e63d4c7cd80651d0e18cc390902a81a3012c013807116e6303486d80650bfe303c2b78439086e44941c285a10d8210e415b93ef0ca248dc021890324e50196038804b004e40a48168065041e034416c8f5281a3009c038804b24ae40cc7748d891df2339c0d78f9b1d0e079407b80af2266526c5d2406596e6012c01380712052012c03c802700e23be47a981eb19ce40b40d790db037a)) (q (ReplayFast.packedGroup 6 0xe36138807700ce0e3425f83d50a7e125429f8d21211e3afc05a892101764d8ca56828122ea0d7c573453f837a0a9452a4495aa360f5425f8495295a0a040d889d90fde1fc43db878d0a7e1be4a8e453fa1063aa49ca835f0226503224ac0bb124210dc238cc651a1202c4649443793921be4210c0b31a810e9601e8bf506fd0c5618a908f074a0ea468443d589361254841438d8bf6203a18ac3a5074e3482154c49b09463aa2152cf91269e3482138c3b700cd09be0fa85bc84d3186431242398936125481a418986fe4c04231405ba41e4f040148b97283e497c8f781ff02ae4ac49df8015101a099c1e484f1233a0e54290805b1776215a0becb011242108458b4065892a019208ec029226d019e033807720f606247888e9f19fe06ac82d825d093e40bc08e817d03f30eb44d0837d06f613a42b7417d99fe3a7c82d80b5093e3c4400c81ab20e60eac000875b0ebe1e448b7817d106e4ac472484d703c6387c77694490b863da20beccff1d3e416c05a8f11035641cc1d580010ebe45bc3ad8777037a127c6158c2d1b3a02ec0be8807203e22742f182811c3e41e40f0c6c303a71cbc9fa411d99fe3a7c82d80b5097e00a416e9073037a0e341d58a39113a0474528837700ea43041ca88531481047626b811d29aa0dfa0c4ce9f19fe074c817905b093e30146ef87dd0fc2367401c916f2a42062483241d3a4be41cc0d8905b093e02d41d580010eb61d7c01c916f031241949e08079100e51246ce8e491c3d06260c48d9d295a122403c4189816a005c1e88fef100e387c6748280830b06c43e993b481b719fc2a98090810b3c2c1308d9680eb187c928406780ea01dc03385ef1cfa309c6148e9d19fa02141e7942707ae0f741ef91951b3610bc1b48e1c810b33f474e9059016a127c6148c27054a0dfc1bd84d70dbe021490793c109e247bc03c91f91ece504c8ca84671c3902161cb8cfd0bee072c00081f300321d6c3c88eed02ea3d9c0a583e1044a15ec06d81e080cf01dc03a82a5010a3a746448e9703620eac0c4806707ae0f741ef80bb1a7a02cc4518907037a29b44b5856906ee4f041fc8933101a01e448b84070d1e248445e84550309019e1bf8e9d191206c474b8b93172a074c9e081d700f202ec69e81f50166019c2c784d083a700a474e8c8903623a5c0de8e41148a07cc4f5803b03a607041ca8a4d10a6100453341d38176019c69e41899d3a32240d88e97097e3a640e9838d14aa25ac89d8921016634f4a56807903ea1aa45508b190b1e1a4c878408580ea02140c483df017614fc0be93c100f207d41af88bd11f600ec0ff81f910f6237418582f5126a0c54475417d837a17dc0be418986fe021403b8075054a507c5cb8189241e4f04278807923f207d41af81d7017614fc45e88fb00760dc4230873508b9075e907837f09e247e408581c1250a16320c4c029037a17dc522817d021607044b18395149a1324429850525f6299c32b8a690802283c15483d482fb02ec29f88a2810b01dc03a82a5097e10dca0f8029172e09c41c6817d06ee15b4a8180b5124202ec9b1900b0142209403e83db07c60214a56826f072a29541ba8635132a06c40eb898e82fb12fc585837f071a058c2388239036229544b5913b0abe06240be8921162e2b3c33f87d9015e09a211cc38d20b2418c05a83d10b3224846cd936320162094a569175047111c667c8cf70b320f4401e8aa118be04240fa8078871b06f42fb8a5484e30df41bd865500524d945ce8cd70cfe02841e083f9071a48740be83e505120a540c0827106da08e2152c3af06f60f3c9f9839d054a17bc74e8cfd205a11c482c42a595fa0a942d09141017614fc48345a1897e10dc580439d961233f41ce902c80cf291445189eb00ce00ec4b14599841200ec03c80f91329164e39f85c91045163e8f3837e854b0b1c1f48e9680eb01d41d6837d09f213a41bd82a50adf0f5c1c5d25f075a507c5cb93a706f30de428642a587720a9216ecb970a390a968348c1f0a3901d603b807509f60dfc1e79163072e0b7415289a12782548403c880d2a420e2c8ff856f204e362424f80f5100e1e143c3803910b233722b7c0210ade11c660283e90fc21ff4238456f86be548460e8c1b1b2a3d8490a87610f6e049ca54905c854b0b74152837f079e540c60283e90fc21ff4a828471816a127c21142dd86fe4fcc6738cf719120fa42b693c12a4201e405d8c5f01ea20241ab8c73020a21d2152c3b92051038e16e80e280eb01dc2b7858f00ea3be478482a51c8230146ef849f0fc235344058e4908e2376a03ac58f134215bc03a883722820f7c08584e9072e07042cc85a10042164a2d0c8d52066303c8fc9473250a4eaa2ccc8d520be30748fc9473250a1ac43ba4075803206ac0f989a101760e2c8ff8075072e00043ad875f0f221e748b7859906fe0f3c2d0825d093e40cc6068c0f1b12201c1b480791c1a4f1c36194d31ea613bc39790308b4347fc8138d9500420da470b81050b423d849e3807904fe168e07a93688b431e740a788410f3607322ccc1f30a4e135c2a4855d0ac205d40b988a1114a228c0a68151261a17743b84075871647fc05d837d06f6135c1e7807504ba30346078d8906d2383408280512062177417e887b1ea603d42cc4075a3fe00640d590271b2a00840bc875b0072) (ReplayFast.packedGroup 6 0xbe4468910f119d0bae46e88fb05d623aa054c5bd0151176e40f9269012d173e13f83dd1109172600c80171ab117161bd8105285a04c49028d81001e0e422e1c6570a09134e02b920a87e7098445643078bc20c1a1d2cc0507d205ea14cc823053251721cdc3dd07ae3fd494684ed24c50ce62f08b33096a4dba183d36f16650bee5da82b906ea27f2154c3ad071e0aa216ec4290c26372416bc3f10b920fca154c3ad0c260dea10ec5a7043a4a8213cc461043a47e20c1c2a9030612d475d424d84c233820c1c2a9211505fe3eb8a8a824315ec0ee91070076535a06dc7eb0fe221643c6800102920932054ca8b10aa0f8c1c992d4811f25ac1fc407f811e065203dc0a900fe01ec04183a4815305fc0c1803d01120dfa046c029283e048407e9137073602a4016885d02c2530404691fa815303f401e81210b86070406d828901520f8c1c1827927dd09be29883ad06f60f6c5ce837d0a8a151c9b284bf07f20b7402d8675056d09362e78e6e846739c405a8fbe8457068487493e50671068602d86f5097e093417d837127220ca401e412b860e0684a3383b3052608ac5318ce481b300a441180d90b8a04ac14982d7045719fc1fc801507b6497426941a784de08cc0598d388343519c014941f04560a1c0d381a08b9f06bc71d45cda33e081c2ba913f247a490208fc44501fa280408f42238aea081489f8beb263e088a157ca6d255d036689f80d911da4b4c15743078ae615c45dd92d5072a497433f830683430e5433f81a08b7f081c2df42d58cee0b522e4c00f0729163e34e858e8843272405a84208b8b0a6405482d7872a1484a9e82d68b8707041ed83f8823f457402a8029226e0dd41ca81c107b60fe414a811f1cea0372046c055250e4b5404645c187b60efa2dfc575247a0ecc991843103be00440af821d0c6916f61ed8d828b730e9c2538b008b431a8c12742b18d260ac487c837e8b3349742808bec8b2706a43a5452d89e21efc42a4517875a0df4274837b0a5a145c35581768b1f1a7c1d9458d840a15d450f456f86e21b4c4c44553835a136ca19438d876e0e3229dc6a50d4e3f22299c0150c5e0582256c02d0cfe0552250c60d004e182a24dc4ad0966420a24ac4ad0942426a1c5c5fb0bea4282178c5fb0bea4132138c5e90bf6413a0ebc39127460bc203bc5e312f5016e03b806719a63b5c1388fb31ce214ec0118fa51f7e016c6fc88e31ae620c40eb405b84e2019c03b8cd31dae3ecc738853b199e008c7d28fbf016a128c5f48e49020a10bc6b980bb09360ecc1c5837f06f611846df84cb075a193c36186350a0a016c233438b9f66008c7d28be91dae0f5c1ee872f092a0eb41c58515173912567388fbf016a3ecc1d380231f4a3f54239853307761fac42c87df092a000229dc9b91f650e360118fa484e301dc033827119a60edc1c64495872e0f3c1bb84270a7624aa0ebd41f0052042c1ef88370382075c1ca88530992141497d86570126535c0489363013e522c5948592871b399c24a8029071a26841d6837d06f6335c2b7438d9cce12546628fab093e154c6f88119071a35a480f80e90f261e0c5d3438d998a3eac7d883ab1cce02d45ec8ed707be20dc95881d709ae078c76d85f70002143c3ad80eb0f2201e4530838c8aa73ec47d58e67198a02d472480bb0aa61b0c9e093f51db614e40de85f706ee15b626d889e8aa739246b493bf085e04145ec8ed7179e03d443d85d71f6a10dc8b682108937117c43b86c301ea2f3a24accc51f563e6c12e8ddf1db654846b4439ba95a03f402a8a1d1bfe530c1cd8bf2883f46649d64271876e019c138438da78e3cfa152c3a707523ef2138c3b91f5909be05a8232846f126c2518e68846739a466380af1ad507e61198ae683c317bc12441478bde09ba070c25b1101019e0f08271185601dc03381f90046305c8298cf1071a3c0c00c81ab054a268481c849b074e0ab405a935f000217a43ad875f20a21e443ce916f06de3d740f2814f1dda48940e684d7042608dc164837f106e05240a38755200a364407481131206038470a42a5804633c478181ab054a06f42fd83a90cc10e360118c1718564f049078281071a13eca909039101a364424d8f5d024e0ab482888070bd2526ca3f438d854a008c6788389855a1be481c41f983c207e403342a5804641320fcc023208107861c681f9071a09c4615806700ee0c54154841f0bf62c1c4228c4d2172348484780b503c24ac4724883707be078c71a84d703ae046415281cb0712000400c80eb0eb60a043c893c71dda3e020f0d08f1a4202d462682a9017636e46018e35277e10bc8b68437037a0a9410881e1113910de94a8577085e45b49e0920f232a4014233441f98560c54a0f8029083e34246908c930f761fbc3f887510f1a10dc085883707be135c0eb81c1054a4a8c1ca44379926342405d8c65100e02c414093c1037a0a94451441f8052507c18a83bb0fd61fc442c878d092a0a9400080ad083e042c41b83df29e6024c59181c10cae18d42648394883f107c21b853fa6be3afa24ac31527820a0424a851d87be075a24ac41f086e3afc4038db8886f06c421b8000883f423c4e491e8871b09c4033838d075a0dec28b841f0bd20b7485e441f80ee019c138838d07aa12fc1d6837d09d2458c615851d0a624e9c7639487083d))) (q (q (ReplayFast.packedGroup 6 0xf5c1d983f911da519c022412b80520054a0f837f04de49ec09584cc8133507c0b68029034600540c8837f1fea02641d9419196fa50fca0f927b21ce496c095c1050531047e1da8b7d003e06f47c8802701b212fc0cc894b0176227408f80b50166350a08fcda9015e3aaa06ccb7d0052507c774811f025603620c7c375218e14840c8818f050e1964105827a84df0dfc98e801480d3009c014941f006e059c0e28b7d00d21274280925d255608340d0896b14da0abc411951701a60c6c0aad4c302aa4b5486383f720420e5419883f126f1068692e8501038a00a4a0f82fa80d32df4013941f006e059c00f8f91037a0ed40d0826f05424b6ca62816d07323fd42e780bb0976182c1b88a45141e228c517806914a6350a150d08526be3ad2137c0270baa17f42fd871f21460e6c7a541a19f22009c2f4819925b610a4a62816d07323fd42e784bb06fe182c79a837124ee4e145338a0f145e29a41848f88833317a40cc82fd1c8a4d7c78b41999ede4d7c72d40f38e8a0f54253908a806f06640b3941f005200dc8f781ff054206849e0920f01a24ac49df880d05ba075c9ff80f2834300dc0ff91ef003e0664150860704de0bbc03386f5092a11d42608aa1036e0d9c57390e903410bbe01b81ff007a47bc00f81990542181c137802902ae507c0b3932306f20e1421080bb05de22f21c2c52d24410de60d8880e8543497c01b41c3a5624efc1e440378332007c0b381c31f2206f429c839704de0a849e38379030603441dd81210fd6108401b4379a78e007c13791d325b6108405d857b0c0e228a150c01f0332070c1378539072e06f47c882a10406521c21080bb111e0bbe17181b684df09bc15242e3a6be1842150cf9105020d1415082a5030612fc3fb89e50076073c4ae82ef14350a860148167264609bc15089eb0c0e4c4411294c105c640221a2c24b036e072c37c8f1a85434c8c23282810052507c0f181cf0476181c250857b26220894a60916d0dea1b94a738a650076461c978848308f210c44b489530542256c4ae863527a218dc33b885f12ca210c203867284df17542fe85fb160e510485c41c382ce070c02fc05f06f1070e0cc8531075a0df4014941f02ce0dec66b85c126461a4c0c1826e8333059ca0f82a9283e113489f8207044200a42ba80270386059c00f8b7d1f2206f42e6923d06d6298c25f894b0a4227941ca83c707f210ec14486870d261a7c34c868314b2286c52d828514ae0be41a2910b0c7206621b5d41f004e088c2fa435983e2035219cc3b507150c16855908b13fe36da175c1670baa17f42f490bd0d660dac33d86e908f61cfa152c5d50bfa019a032c0651196343a080ca01020108de7f2947f1ead08ce2ba82070b4d086e0d58c010a860002100c10b0b2e4ac20e3c6e50c06172a067c7f314be033a06dc66506b101d60e28a95107e44fa00fc01f076a332403a801f19360ed46648ed7076e333c2f894c50b9e007c1da8cc919063b5c2f88c59298a2f3c1308b410552331c05d830480eb1644220405386c6052200fc0db038e009c1c68817283e009c76b8053241e4f0421b83b7046639c47ea8df9003e3f4428e8c031ae5007ea0f802925b64ecc8e983f101760e5420485b7003e069a029c817054a507c0138ed7076e08cc7728e711f7e3f5459984b510b21fac1dd821b0baa007c02d8409097610a435d402d821e4f1c1ef88371c9207046df8075005a217436484cd081a005432b805326ba4d8c59487568243205ca0f802902164ac41ef88371c9236fc0e0821100ea217411294c10c6a0b8c32b8120838f036c1da85fe81b7071c01180db0b22270406d85912782497c303847301a2474c1db8421017639c41008fbe81a3181c02d86f51e6a11d4261837101a108060d384b52a25069e1b8836311f503ce9e091d3241e452c8b882dd04f60a1c56340db8046036c7d382ad17aa3b640d38fa1094603cc7d183a9060e02bc6b3816d138103ce0118ed917aa0ab40798f9d076e3e94a62816d154e2f3c2e78d670176081c22b41a780463b6496d80f31f4648240de85e1035e0edc7d294c5246a19ac9c240f380462f5476b83b714fe3e9206dced7283e0edc0798379037a0804a62816d179e173c0d380bb0552036c7398ee71f82115c6ba40db85d62f3c15285e1046e3b7471d8d471dc20c1425a80f518060eec06d8dd706c60c0408286bf10fd08de0d78307112608dc1308d6e85d72f3c6b881cb1cde115c7de42a9a98a15d410385cd227e48f448481de81e70edca0f8ed708524b6c02f8201298a05b41cc92351fea2f3c2e781a7017612ec93c8cd30c1603cc1b88105292a0baa100c2a504663f6c7728e711f7e0ce47ea405fa5b600a41d6883105520df41bd8b9d26ca13a41eb81a302ee0fd400a86910d3a171402f41c7876a3f2c0118f9f038e497c7e383a90bc20edc7e4820d0a0249749558e6b079e039ca4c8fb9077602d43f487eb0072216466e80010b2635b20e3cfcb038e3f1c1d48edf1f7239ac05a8338838f008c7cf8b7d12b1028e92f941f0052483c95c850124ba071c7fa928d070a0ecca6182010133267c1448295014602621bcc3ad173a14541be837b274e13e41eb83ad071e0de22ffc02712b117d62e685be8bcb008c678445784c20c1607a84b5016221ac46c810508ae00ec47088ad060a) (ReplayFast.packedGroup 6 0x166c053408f983205b46c98839010240ec1cb8f5f0166053c9fc406580fe007c011802d0bd2023c9048591298a3e440de80990cd64e1405183a700c9028e011866b0bd24b6c15680a305fa3bac06a8efe8147008c7a480d51eb1026600f85911f2253140118575040e4b6c95893bf055a098c04c8eff1a96300c6ec4099875217a40118099015e2ccc183875b094600e45f1881f1c2102660118d8d06b235e2047c01f0bd201fc011802d02ce16444d0917309ea53141bf83d7010201940348bab1a963bac95080b30e0e3c1c96d84b306c202ec261808d86e223d2034c5e900d102062ba8207154d01fe011802d004e12c400f802d00fe0204936820d255617a401184f7076a40f441c83c5072e08e47ab83bb04321fbc3db88330b6a411463482370559020603f802d24da01fc00f85e9004600b40b384f7076a20e41cb903524ba0f3c0118c112556039c10682ad038a51349af80b50fd21fac0d4803910b20ae466e83db1b1501fe016801f0bd2008c1da8efd206a01a60d5935f0559019677d82fd1ea900de2ba90d70b7d00b601b8167003e507c03280691926342425a802d24be4f0469082810f761fc43c6880718ca474c28e402d806e01940348c931a1212d400f8029283e059c655805f1a4206f42fd934f0f761fa43f7879d0f6e4edc14093c7152232f40f184ef2266349c69483bd0d86346c0168c65017611c4471889d03a631ea034c0372a360196014941f006e059c0138b7d00ca028c1548069287e02641ca867f02560f5c1fc94672a8901a6013941f00ca0aa4051816d298a173c5be80690052071421492db07323fd424884bb06f60dfc93c8371072e135c6bb890524ee04141dd83f105ca1fbc1ca80710ea2141c66f85350a8101960138b7d0052507c032807f0a024974955820d011e4974014941f038a06844b58a6d055e208ca8b80d305ce055203fc02702a601945be801f076a32946888f51196e01f60a781e516d901960138b7d00d200a4a0f801f089a15d4103913f0b9a0dac110923d00ca12fc531943f0a420e5c1ca83bb078e23b43f783f9087601143db82890d261a6410986830b4a182c3a0835d11d2091a03dd2e9151901a600f85e90bf6348a01bc037003e059ca0f802900d201ec03e9143062a01fc9e084370502020415281830a3a0eec21087eb10b2000418281b11f023afca098e34810301ec03e8167283e01fc21b8037278241fc9078029228601a400f91d32766108405d83f108121284a5d81a714be23aa03fc06900f600a403e9143062a507c00f81671f2201fc152818307761fac42c8001084200b4090407f803e06f47c8816725b610a49a2857706fe4bec8d394730976108405d84a12976228a03ec07b00d2059c03e818300fe497c9e080d080ff007c152805f1f2206f4303806707da295203ec07b00d200a401b801f25b601f492f93c1062a2c1c303828123a6108405d807f0362228c0008a6d055e1d8442c804b2a2e1edc3f588eb0776297c25a947a80ff2c1c7c0908f216e3afc322944c80fb01ec034803702ce007c02f94fd1f2206f45838607106e036203dc01f006e01a403e807f0102497c152802902ce03cc256831507761fac42c84bf019e06c40008421011a52b4140807b14ca41fc08f81bf057613fc0d2411f9416257450d803b05e62792067c06900fe497c4074081a4be0a943038067092a1bd423a925f0c0e12f4115407f80d2007c03e82a5005201fc8a185391f2206f41cb811f01e612fc3f787eb0f6e21640008421032209244f2803b12ba04e4a8e407f80d2007c03e82a5006e01fc7c881bd0c0e03cc25f8a5480ff0eb41be84e9274d01f6034941f003e059c03e925f062a01fc35580a908420ce440781b126ce047a03fc06900fa497c18a8029006e007c3038b07101e06c408f87e90fde1fac3f887770f6e21643c68001015a108480994ad050201ec532807f055e208c08980812322033a040c199049206dc0f384af1ef101fe51e896300760cd403f407d88ca01a40148037003e01f42d59143062a3e440de83390102128437a86e5023e1fbc3f587b710b20004210819104860924109833d10460664137847d08f23f4c1ca426f8556279452d821100761b84174895d139e218a0ccc13f1d52129c759419183c64ea41a2411f85c63aa42b28eb28103007c01b806900fa00a48a18315067206f47c885390102036621080838176228a040c029228602043559447283e059c80982e71442020c41180d914aa0eec23e87ef072a21743a88507262e1c9206cc49109360364763935f212d036637291830ba20ec41c3922c810716ac23280290426010c4d8834301b229ac041868d0922131437183bb0dea218c3f787eb22221edc42c8243048e0004176833e81b3211c8df4083891a122c1c390be810314fc847407d80fa2c1c7c8808126be3c6c84a82fd1ee102067258e5f05fa3b1203ec029283e059c29383ad0a620df45ce936506f616f427493ff2416151c28c81a30a8a0fd403e84330d2600541d9808101061a7401e821106661f3441192f108fa0bac06c81ab1146258c5108a5514ce0a9c50740d99e4a16e478d40698052507c01b8167004e01a45be811f093a140492e820d011f03644f39023031e0e541e0808f0571047e0138b7d287e00a4a0f811f01320e5433f812b1fea)) (q (ReplayFast.packedGroup 6 0x12f2356c0b50d5a1a7a09fc13310ca04fc4a1444789560f4407b875b0ebe200401c916f088e000c1809200827f02b409f81388d7703e425580b107a21a3a358c3b90b951ab63af916f09111a7e1d591e88d3b0eac28745538bde154a34dc31112ed04e644589cd0272251a34bc49f0956120a34ac03b11551a462f781848d1f0d7c3548fcc88cf10bc1d9857722da190423391928d1b043c9e092fb08c11a1e26d81ed83da2982342d53b01c91a0e2f583068cff04ac0a7843a8cfb1e943ff467387720fe2338c3b909ed19ae1dc85bc80ef16ac03b4667877212f2330c4b70956122a235c52709ae54cc235465f872e0eac41c848c8cb322e446084c50e6222f213fd29b04fe19641bf446b89ae11ac9e581948ca7072c27782a68c9f064427782aa8c9b0ee428e464b8baa448403346478f3a0ee428e84ef0a2919161dc84b48c8704ac513833e8c470ee4290421b8032086a2a9c1f30aa510de544843681c7188c07140a38956028a1abc0fb0fd90aa659b82a8810302044b6406180c20d5a31cc3b124611886310863882033ba4080446b89ae11aa320c3dd20090ae6a3082b88c7f1a4c36646398c32187c30d83e3151518de25482568c6713f471b4631875a0dec1be9323177914262ec86db0a11189e1af81f1047d168e08280790b4609fc3298659287118962f2835707ed185601d829e8c2302c42d1460d809201ea1f9c1b100f503661d080d8853f02c41f9402b80560a7a2afd3cb0abe45da284c475126d0e7e284839f1525182e0d58166873b08e41d08198803f007c1ce4085803e02121abc01f06ad180600f89aa8bff007c31845ed803e17b22fbc01f0bed138e00f84e28bfb007c3bd45fb803e46f22f8c01f138907be00f81ee8bd3007c52445e5803e47fa2f0c01f2845173600f94168b97007c83c45c9803e41d22e2c01f184d170600f8b488b7f007c5c145bd803e30b22dcc01f184101e600f80788b6b007c70b4597803e3a822c9c01f1865164600f8b648adf007c60d4565803e366a2a3c01f1869150e00f8c308a7f007c612453b803e307229ac01f172914b600f90728a43007c67f451d803e3c4228cc01f205d145600f8f6889ef007c83644cd803e41ea25ec01f1d3d12e600f8d9c896b007c7d944b3803e416a258c01f1f6912be00f8faa895b007c7d644a7803e2f62251c01f20c9126e00f8c1e892b007c82a448d803e418a245c01f20d1120e00f906088fb007c8384473803e3a6a238c01f20ad115e00f8cfa8883007c5b3443b803e357a210c01f1b31105600f8d9e87f3007c6cb43f7803e317a1fac01f1b410fb600f8b6887ab007c69e43c7803e35a21ddc01f1b290ede00f905c876b007c83743a9803e34021d3c01f20cd0e6e00f907c8733007c7d7438f803e399a1c6c01f1c390e2e00f8ea28713007c74c4387803e3a5a1c2c01f20bd0de600f8bc886eb007c698436b803e379a1acc01f1c3d0d1600f8e20867f007c6ed433d803e386a19cc01f1c310cd600f8e228663007c639431b803e383218ac01f1be10c1e00f8fb0860b007c67e42fb803e4162179c01f20d50bc600f8e9c85df007c83b42ed803e30a2175c01f1ec10b9600f8cb285c7007c79f42dd803e3d8a156c01f1ea50aae00f8f64854f007c7b342a5803e3db2150c01f1cad0a6600f8f6a8513007c818427b803e3622138c01f19cd09be00f8ef884cb007c8164263803e40a2123c01f204d08e600f8f9a846f007c607422b803e40ca0e9c01f1e11072600f8cf88387007c68141a5803e32220d0c01f19ed066600f8cc48323007c7864183803e3b6a0bfc01f1e2905b600f8ca082cf007c7204155803e3b3a0a9c01f1e1504ae00f8d4c8243007c789411f803e2eba079c8312a4103660108ca880bf072402f40d5a7321fca069c6a70add03465e7853b19a5033e217810508bd029e0918a112a29028e1e8874c81330264261407d835a01f204cc6f500b501fe245848d086201fa047d44f072901fe219817e80f7005c3b4800080d3230c20a88be80cb00a41be8b9d03ae439ca8b401f876e007a02fc07b14e501460ff815703860052016d25f172e017a011c60300b5007e01680510bca008c0168051168a007c24e9392803f0144016801f004e33cc2f48b45193e019467781bd035a0ed4675816d298a482462e8cd50b9e09840f88a0f0b362772032c051005a2d140138cf302ce007c27a837f076a33aca628ff5010233543838cb104ca33d2028c02d003e008c0328051209a008c1c4405180ca023c02893c10502007c011802d241e305c0b384fb2a4240e46c8880d1eba049c156905106be12d42f4947f293650da028c01f005a01940478051241206f426b802300a241341d482f11e0606ac156806920a201fc7ae81e514c21e5c1f787610fde1ecc0009485271d01fe011857b278e4b6c140824b01aa4122034c023209a0ea41788f03035616ac17e86071eba4f1c140824b01aa27ac11d904903aa4b6a028c0231e0640e403490510356305c0b3807f00a20ab47ae84b526be07942ea85fd054a414c96d8409077a12ec53c8577218a08444f2408f804600b4032904080ff008c78181ab044a0ab481c935f0baa17f4152864d20a5019600f8023005a009c03f8065183216440b694c51e0a17242e78fed097206ac0f8808f04e248240de8a0f270a) (q (ReplayFast.packedGroup 6 0x2ec1af84ab02921e1c3ef853104661404940925d072e0f3c811818f236508ce03c85ff0bee06f4110c88f0076219a044c07901f2189405d835f095602241038625007a0f1404085f7037a0ebc06bc01f113102261038b3700f2507c89f8089086a12fc43b88f51172490406b83710d72239c17c8924811304448cf406180f203641af80f9095601842a184110752122405a878710b218cc34f85c916fa20e427a8289072e0dfc01083cf07b630047e692a109e60482030c07901b203e4255823316a6170403082e501120c1441c84f506fe08840b692ab041a242a110c5c10c662d4c27a837f07b64a840a784ef06ca1e840e18803087d02262f1807d28fa05b430b833080c317045a98079040e0884226816d03e201841388089060a0ebc292839e8113081c8cf883909ea0dfc54a80890c0a48ec2628a9e80c3081c5be85f50bee12fc030423380f20d7c07c84ab091202d43c2878b0f061e1c40087910f3a1edc3ed88590d3e0abc25481e303e2257c272869f0aea099c13781cb180a13d421f819106fe08cc0e29236895302d403c84890f0e216434f87830fb61e2c3db87850f3a1e44400835f095612a4272c4e525560834280928124ba02241cb941503291396319835f01f2194c41c84f5072e0dfc00083cf07b606ac7e6841d023e1a9c950843f02fd12a634f8575166e081c50082670952047c13781cb074230149bf84f50322141c1bf81c50a3d12a60d581790012082a237c1ab004205e2157c079283e11bc0f381f1055e11345be82a688df00a42378b7d0ca60a9c28092ab041a4bdc910446fa83e15d42268207140244fc0ef814b04160abe5be81ca841700640d58175249e092206cc20b0b2e01e423783d501f60f440d280b3002e0abc16383a10042036490382f10eb6020415082190e0d11be29a81e703e20a8422681668417165c5c9853500f2069438982c7074200842378473202607143f984e509ea0dfc1ed84a909ce078c10544a980f20e2c262837109c648dc25486a715d5139616382f124da543c0b3420b972614d427a86050e4a01d42b882a124860864165816727ae082a237c2c700420e845c98535180a11bc3f2838b0ec630040b3850124ba49b4955820d09ca1142389c079055e078c0f381f112be0a840b3857504cd0abe0d28b7d05e206c41d58b930a6a1bcc150844d0bea081c0de8473097e124c4f2427381660f52105c7591801046e393925d0a02082c0148b7d10460abc9a0811b04e51c1e01c879d261d1bce0d886f3000a2db2379c2190bc606c41218b6d0f660024898443f89ea18141bf930b16c10ede0d5801910b20fbc7428c00856b12448b7878084370ad421f821b070e12bc9e0807906be12cc0fa83b70bba0b0c17594a928fa1ec43da85b50f3a45bc724933b0776189416480f50282044ca1642c383fe183c95886f2843710fc15a84af076e12cc2ee81d304364f1c16182ea843712bc15a84b303a607cc21f83b70bba0e1c03c835f03a606840d582490f621ecc01c879110b2086c1dd80bb0c4a207c2d185b48437042c8a083df072e086a21fc43f09291c168c080e722c613ec8e4839722960f3c0d4807a8de702ec31288bc8c1f181c8b184fb296110fe15a83b909650b0e17e81a0856b12bc29d82b505861134955820d27820e1c17593bf021601e42da80bb0c4a0b2c0f3907f115d0b0e15a84af076e074c1c382c305d6068427790e10f5e1e7c1f781e5043206ac00c82fd00fa3bb411f85e705f6135c1af838500f2083c30742c3856a074c1c384af0aea081c91a92b10176189416181f1278e01e2161c1d3095e06840d58471076e223c0de8dfd13521bcca9c8384856b12bc29d83b7092a0e1c15a844d2556083417580e703421404940925d072e0f3c21f81e700f23ba467483bb0c4a16d400b80491fde01ec3b581b10f0e0bec5d282c2887f4a041cb925d0a02068429d844d05d6086495580e7041a0e1c2b7843f038a11441dd8625002e1c0c005800724d6434a381c01724ba0f3c940839700de01ec3b781a90f464bdc5da44518e4a0224228443f870e11c425f868914e6010c4db81190b6a257c05d862511710b0e6348384856b074c1db8387095e15bc29d81a105860bac2ba8207233e0ad491e80e703e201e47749435077618942da843f044644fc27a8431170910fe2388689203e046496542c389de01f43cf82fb10b22df441c8723048d0ad62b7853b0aea081c110923d05860ad489f81c5044610c421a923f03bd0b0e0e984af034206ac1c384bf0d12018215ac56f0a76081c89f82210862139c0e984af034206ac1c38495070a131421f806193ca06f416081b90a4e22e415d82c3056a01845468aa314fa0d9c1af8bf8849f160c560824f210d1bfe1dc8338824b10d409241e183ea078237cc0ed06e91bc601384b28dd30ee40a946838d06016a1b1c6d306e2334c1b191d08dcf01e442481f50305034e25a84bd00f20d7c25180d309991b8e03c86d306e218344c446e18906407c19c46d9841201e2341c6c90d051b5e25681f302a503be07a80ee82f70fa460283a102f51b4628b852c8d9b04ac0e583ab01e10fce21d82a701660f4402483ab07e51b262ea85f300b51b1e1dc82dc80471bd401146c58256377c137460d8d4a1aa424540f1816603c41e8860c8d8346a494a46bfaa6a) (ReplayFast.packedGroup 6 0x98c42c803480eb01dc33086970b1a088a029c65f07f2005c25680b506be03d402982dd0bda0864379848d09ea14c41bf8263079e4794030c7070eb5015625681c9074e018425185dd00aa521ca5682dd05fa054a02ac1c900c2128c25683890b720e9c24d807906be01d407e8dff007a0f6c1f1805505ba06cc108821929520ec421c927302b21ebc42a876509aa141ca004055a026120c07e80550b72126c50e928702a618d412e815f023a098a03ac4a3095a01e40fa838906be0e9c2ee81c9016a0ce42f8947d05ba01d40a9860f03fe22f48d88a8e80eb02d42dc849b003206ac12487b30f6a21648b7869f23ca45ec24682630c62120a030c4ad071202d41d38ee900f20d7c32f805305ba17b4379848d16fa098c030901301fa120c955825d02a5018627a82191dd201e41c485b909360ce4a3e91f1299e175424187cf038a0c3c39286a10ae22d82029c5b90aea1134103815303e206ac000875b0ec21e443db820b047e052c4f640378436014c322821b006e014c03a809707720182060c0f70df101960148065002a0ddc1e4890f0802245a058c92b03261624196893480d322e445e8659098a12fc303873b0e521cdc232852700d222c2030c625095602ec29084b9002e03dc030875b0ebe00e48b78a27118a48049d68359008e0d740898103027e456c25f40618972005c030409780a6199a03ac053006e199ca438109275e01d480984bf0c46192c255809701620a24090825d076902c632682fd055a09741554097805244dc0d18b9d075a181c7c881bd14a901d603a80ed06b20cc41a2836b067e023e2ee82fc80eb00f40f186b10c4601d41dc851d0a32145400c921709dd01d605a84ab0772147428a8019035613bc06c879f072e0fbc90f405380ea0e3c02983c701620f4425584b1006e066400b8445062a289c1b4876f0ece1db401c839910661e4c3af87f924564794089823900522df40328823060e0e5c10993b5018a109429e85b280eb01d42558053006e02ec3128077011e0714107803d0206039c04b80c102921404940925d072e0ebc1e78269204600a408d818f02260e540a183e717a21e1a0a4c5f7037a223c0f2816d0d9a0cfa060c2e507e60daa04bc03700a602ec03a8625095601dc047820f007a040c0e284f5107214c4634837f072e131413488b9123a030404b8b5d02922324118822d1242159c44e4149a8ce010c780807e812f05b4095826f0c86005c04b40c183ca052421d408f806e014c03a84ab00ee189405d84bf02d60284280928124ba0ebc13480c1204600a408d818f011d05ae1078625097e12ac05d88b9007a040c2c182e90a4e13d441c853118d224741bf83970182408c9f986ed1226249c0b5816309c2204c40c87730aa2216c3d481fb02fa2324118822d0b5e248444e819f123d05f69ee80430902239c44588f506864cdc167846d06ce19720b5c135029205b43628190829307940b582e501e20daa09ac3f704f604ac12e842080ef189405d857516ae081403b913f086248f41f2837f06f613d498f941f075d01de39384bf00ee13d4050c5f7037a227203bc205286a15d42d386b506fe47f489f407580a600dc1ea8445034a1fcc0598a270eda1d7c34f82f10a6220e416383970835014e7748037806e191401b80530cce01e431283b90a4212e400b844700c3479434f85190a6214b2029c079006e199c02980610d620ee429085190a2a079c24487850f0e1e7442c932080c3018492f86b100f20ee429085150a5a079c1d586f280c301e435886470f0a1224311405380f200dc333805300c22874133857d0afe188c05a84890f0e21641dc869f0b7a30ac29692d52391018603c8623016a12243c3885907721474237851880a700a4a0f8b9700a6055c50e81ff002a077c02b86210a19014e01b8b9700f2199c255835f00a6181c03080771cfa172a030c1bd0bee01e407c8963145e0ac44e58b2914d2228c35480b50a41014ea0f83ad0c620dec1be8b9d26ca192c25f854510a602840be403780c20e3c01b83c7016201e40cc80bb002e014c17180750472111c8f240978eda1d7c8f2407583320f1c05884a7005201d410684470a62140492e830713ce408c0c793b5072a06a41e082b880eb0f1c0cc8017030609841ab81eb029e1dbc3cb81710a6217da029c3c70162129c03c844d03060984040827f0bee06f4449403780c2129c76b84b1033200dc11c839d00a6060c93692ab041a140496c928080a70e3c03c80f90956014c17180190042476412e875b07321e7480980970629014e01080b5094e3b5c03c8a01089a0c540c18809003221348ec8399060e1d7c03a916f0c0a014a01bc38f033202d403c80f90956129c76b8029006e18cc5be8307075604d4955820d0a0249742cc83db08a2087435784a0826b0b8c0cc838f00f2060c2fb81eb01b3143c00081130eb61d3c4114037833202d403c80f90956129c76b8a01089a0c5401b8b7d07320c1c2fb81190d39023620a812b04f615941e1843a811321cc8ed897e80c3018406c8089055e12ac03c835f0176189404680f902920834940925d075e0f3c09a86a11f990236262808c829312ac03c80f906be05243c388590f0a00e4119883909ea0e5c1bf83cf05f20fdc1ab816c85f3000466e81ab02550abe01480d900c2022403c80f90c4a))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4c1bb80b109d200b4905802323f209c49f9809507520fa439d821911e621d4463812f00862222058c1bd0bee14e406b401b81fa02a403c80d9021e17045a9837f06f602c4198801b01d20fdc06186f50d864d442308bf7038210b4215809900b60ebc0328029072a217479586351046195c04e935c818702c4198801b01d20fdc07e80d9015201e408781990a42070c1b380c308c6118421484c281870dfc06c810f007a4f040b685c116a61a8435b832b0aa602442698304803702c419880fd06f60dfc054807901b2043c01e81990a42006c22b842908c21b0c19381c3223a17cc1b38984816302a403c80d9021e00f40cc93f5021a1b0c195832707ee02ec0e1836711e1006e23280fd06f60dfc054807901b2043c01e81990a42030c08c801b01b64d4423181c3223a0c9c05840db8a4206640fd837b06fe03649e382e5021e4f040b685c116a602641828b23037a17dc03e8963127e0ea488e8731134e010c39480db08c253a42e988ed075e09d428d840c8133156404c401b81fa14840cc81fb06fe135c06c80a900f24f1c172810f278205b40f983f70b9a006c3be879310561e5c3d1878303123bb49128491028903f606c80a900f21b2c07e93f52782043c774820f129211840b7819b085a4f1c17340fd815201e406c8199004e0ea42e08b5301fa09441728115060a01f4502816c822b02a403c80fd01b217045a98115255a115a08ac0d9022a4f040b6411581b209441728199004e0ea42e08b5303921e640e140fd8caa17045a9885101b102a607e816d0b822d4c06c82e9241e045423382e901b22d4c2e080fd02da0454907823f06fe13c48fc83b3038a34b418280270a4206642f78127005202a422b81a122da0b9408d8330815315e41f880a9072a102431280bb0b6e069a11fc55b241e0f5c32083770726049a08ac0d901fa05b42e0849d03320d7c1d480fd02da036490785c116a614840fa85dd047e47241bf860709ae13c48fc81150f62209c2c586a10d4a116c0e184bb00c904561828199075217740fa80d9241e52a40f082e5035207fc8c091712562045211fc199075214842ee81f506be03f40b680d9079e0f7c31283f701ea0b0c17282370f6252a211bc2190f3a213c3834233a83e08da100c6970d1107de01386bb0a3903f607e80d883e30eec24f842081fb07c4174816301fa084429081f703424ac405d83f70b9e0a7a07ec19903e2148407e81fb0bba04741d440fd846606641af81630402096c13083f71c920f7c41b914102160cc404980fd01d6402c1608955130a15642fb423383320d7c0d085c116a6058c17480ad0c4a39241ef883702164ac4198809329e603ac9e492530cae467415992db03820b82100c19906be0ba41008e4907be20dc08592b1066203ac11991b1229e25ba119c09310de0acc929420183e214840fb81a102c60ba405d83f70b9e03d430a886a83e307c4724816305d2189405d85a307ed07c601383a90b822d4c19880eb033207c41af823305ca47c4186845704c210a41fb8201076508ce2e082a881a310f4068423185921a12116d479008901b613080f5003607c40d580af00da000c0b8876d00121d7c017406d815e1e543cb876d0ec201b400381788447126480f8119083d087607581190f621ed43bb916f019a4624a50420b915e4cd4458420586be06ac40f82490f6e1dba0fdc5830d9107ae23283950722141c1a485b10db6016a0f2c1ad0bc609220efc64f076907262f38834838b140c8ca41bb8dca008a0d9c4ef0b95068e0d188b7153a106454b41a3834622d42078a9a8347100c20088be833f029429983fa832700d424a83b90de1063e0388993251905f60dd802702d614b42f9830682d717e42f584b480d310a41d992ed091e12ec2e380690ddd056615082c705e2059c1e185968293330480f411d8af64b6a08dc49f2825003e007808a81b3036401a40fd8126535c04f8b2881b70664a5681090b822d4c1bf80930122402c160936300ae0b9c9058333060a17dc39885ef12c503660e480270c4503461dc8359018b009c01a40c181820ce407483f881630d9c25285f315cd025e0fb8fb680ff03441b140778356189a03ac62b086601a44b0848680d310cc60340658c0e016a02ac3850cc20e2a01bc2e9059641fc4364035843600dc1c484ad0b720e9c24d81c9016a01541fc80bb006a128c2ee807500ca0b740f4821905fa06140a9848d275e0824298916309f61a5403488bd0ace09ac94194670086036c248807f0d2d01961d384ad094617741fc81c9016a080ca1a803d0672012403b86d702ae183c38280b1091a157c97f893304c619b4032805a80ef0e9c25684a30bba072445e86070c1e14c40a9826303560e84447923b116501d61d384ad094617740e483f9002e0e2405a807906be07d407a807505ba0864a5482fd030a1ec40a9848d1ff21c1a03ac3f9071201e407a84a3095a07d41d385dd039202d403a80770c1e07fc45e407780f20fe41c4815304fe185203ac4ad071201e41af81c910de46045eb815300a706ac4334035839201541fc8017095a0e2405a85b9074e126c32f805300f2083caad844501ce0ce4024807505ba00d40f2815324ba0f3c7f7807b0eda06c43af848d23ca14c41314035874e0b7410c865f07f21bcc381848d02a6178429881ab0f3e) (ReplayFast.packedGroup 6 0x172c2ef852c827f0adc16c813f0e2a1c34577413f85b22bc438d8b2a827b122c092c3b909990396312827281bf1a5c1c4849308e5029e29485371261028e378821a8057249c49286fd11e9009621a812322a6095401286c100560186a1c942d063a4efa015c12328760112012c4350246029c9888025102e029406f80e50206012c9668295045204943eb84c506f6180c09d4025886a029c091802b008a208c01283af0fae0dea015c435257e0ecc2bb86ab2622048c8a9825504522eec030802b03c600f40818079009607bc0ac80e50bd2004c7564061872e2e7400f402b842610d408d931102464a2c05383e700560bc424682fb0aca0a9c31280a28057084c08d812325164afc0158387097a0e3c34883d48057084c21a92bf02364c44091928b014e0f9c312802b027a17bc0d884b909661454251800101ee0f4400b8060827b12b417184af078e028e07b83d1002e028c38387f8805710d48df8197098a0ecc2dd8bbb044e08a4091928b01761aac98880a722a6095445e890700760ebc36e83f10056465418e869b05a904ee2e8854906fd04e607c868e826704fc0998139027604f444341a19426112a0cdc049002e0084a04920680fb03a403e418f925214bc496417d83621a7c8d581e082df17cca14415982460c920a4c58f05cd04d6547848114e9046e00d81a482330ec40ed81dd00220b241164101878202943eb8291004a1a2a07ec2d1093503be8e4952281b743c488a86d481b31bd40be84a113d5035612085b705ae464a054c34b062619bc8b6804a811b148c2e84081826a1c543848a7080fb04640a4405da37610d4242805c80e322e445b8407117d01b6305838e80a7009c01a807d0482014c08293bf085e04042ce859b24f2066c96d80cf09be4822029c027006a086c0cc805300e2113c22a806d0a0212745b885bf094e14d41bc9151023614fa036c027006a01f4120807100a6113c0cd84590216066417485cf00da081c04081bd0bee0ebc00f8a0913c60c2451f406d8332009c01a8053021601c41ee83d7079e01f42ea808d0152036c06c806d016705bc1e3408d804e00d4029810b03320f540b380d5054101f60cc8027006a0684029810b00fa0834103807108b2113c059819b011a009c1c785351afa0562046c027006a0684029810b00e2116403e820d040e0664059844f033602341ee83d7079e036c03680d8811b009c1e383ed1afa0232036c0a900da176c17140b39e6610742c88b531726176c316407d804e00d40d0807107ba0f5c02984590216066417485a90b4a13b427a8501253615d4a4a807d031d01c6013803500a6042c0cc82e906fe0dec92e84ed09fa13d494d83af283e2e5c154907f23f20ecc93b859500e20dc44e589bf0f9a3d2c4a2882280a7009c01a803d00a60dfc1bd84ed09fa13d42cf83af00522e5c13c4053a556009c01a821b03320ba41ef87c30176014c0d283d502ce02cc13080ef10d5014e013803507be02ec0cc92ab07ba0f5c1e7803d015203f431285fb01b603ec02980d88343009c01a842f076604060138035020a10bc93c83dd07ae4aac5448101033215cc2b88ff50bfa021429a419ba83e50420ccc079041e2a44062407d9dae10445a6841d0b8a01f4316416f825610ec17e841482db0e3c0cc839924ca08e20a2d3dd05ce0d540224135946a1bec519412f80320456010803386be46b4019410d83d21bca044c6510c7d021607e835f003602ec2f282e901ea21bc1b88bd710ce09dc435808506da0d2c1a6886d10d20bdc11a887f0e6621ea042c0fd003602ec07a85e505d20d7c4378bd710ce06ac13b886b010a074c7c889cb06e2005c33d887d021a0454044408583a600d40fb8084822b074c00d83d7005a0fec137887524ca101c0c884bb10ed04361e8841711a6104c2008153075a21dc43a84bb07f903f600d80bb05d20f1c0c180f504fe4daa07dc0bb05d24e5c5eb8dfd01f60d7c25783c70c22060a07dc01b0bca0ba443788d101ea03e42fd830b05ea02141dd943b11fe23943ea81cf063a545c09a406785d21f0c2c180bb0dce019c13080fd01ce03d407d803d0a6a06941c78b93070e0e2410881ab0166184c4498473037a377c01682c680cf0ba43e1858301761b9c1ea83f70b220fb41e385e503560d7c0868211007604541b88bd70dea224c433830b01f2229c04287330c26019a08ac3ed0b220ba43e1886f11a203e4185808511fe114c30981f111e904364478bd7116103f605d826101fa06941c380b32aae21aa07ec26100361794aab936a8197198c332884b0196151a06dc01b067e0dd4036831481b3006c08f812b083a4a841b492db0321035e0ef8398812b144c0e3401b81b202a403c801b03861b0c04a401b81b203f400d83df017618941fb81a107ba0f5c0548079021e00f40cc85210b822d4c37a85f306ce12dc06b860923264ecc94a8457100a0cc206bc0d9015201e443d88fb124203a4188844909860cc4091942a818706f42fb84a11145025606c80fd00360f7c05d862503420f3c0548079278e0b949e0816d021e14840e18bf708ae016c24f809506fa0e5c91d80c3060a17dc2b640c388ae066406c802d004609c41d483e909de19f4211409581fa03640548079021e070c5fb805b08ae006c1ef80bb0c4a06841ee83d7278e0b949e081990b82)) (q (ReplayFast.packedGroup 6 0x128c615852d0a2a147401485390032053c01a80a3072e02d48dc84ab0eb61d843af87910f6e1ff477681712266135c12d84cd06fe0f3c1ed8427084614dc1f3824910ba0d7496a86b30b1e0cca00fc01302124ebca43811b001e0ee41c48263091a0b740a9853909b607b424a83970f2e1d848dc4013849e01e435f811b0026128c29686ad0145004e1af811b0772123424a80b502f9003e0078053096a01dc1c09529002601e40078053096a129c76b8147003e334c271837100fe20dc8a08e4902164ac44d080f309d2156418a821123f203ac8b689850bb212c203fc4ad098a01fa00fc00f00a612d400f8077877212b200fc6f5001e014c2538ed7106e45041ef810b09d215640f884bb00b5004e0078147003600841c08109290e52b401e82e30306078c00c814f095e02d40b691e520261d6c3af83150f3a00348b781cd0192031c0a18491095612dc2568cd307be4d42007c077006a014c043809100f2022c0a3809100f20d7c007838100360ebc1bd83db079e007c904805300ee004c2788099032602d406f83a5027205f427b4013828e024403c835f001e01dc1c0801281230e0400781470036007c90484d700a601dc01094ad275217dc0f18091015a1ba4058c0191802433c3e240ad8702003c0a3801b003e52b42fb8109075e06f44ab807702aa0b7417580ed04ba0dac80982aa812314741288514811707bc0f38514810f051c1c0800f00a601dc8f7948700f2015c1af801380f2006c2fb81bd00a60ebc00f89e3145200ec8d88957016203e405a8494801f014c03b8035001e0894009865b0045004e029814700ee00d400791ef290e015c03c835f0026039c06540578dce092c28e4013828e003ca43807906be01dc01a946b26662dac029803d00ae078c30d80e30be2032a007c077006a014c0a3801b070202b40488109007a094c06984c501b6003c30e86290aee144c274863f06fe1354009801102ba03f40458087058a4d8c1998145202627d40e4817f070a097423e408b8266022c021826d0ba64bc413e40fd8cea0c84594808a801f01dc0298381006a02b40a3801b0122042412980d301b6131401e80fd092e015c349857901fe163c1d98699027a047433a87cb128a003c59482bf04b20a1418c81ab025a054c28e86a31249047619992a9039102fe1dc848a801f19d488c832117ce02fc007804480af03f4129872525aa0efc1bd81c100ae15642a48639079903f612986ab25aa0efc1ad80572565036e262828b052e186433186650a7616e42a383730c7e18da069c0530046180c0dd809501a652e40218468812302b403b803500a6051c1c0807904220d7c2ff803d01ce03f406580230c0606ec35580db0122034c04ac5770129034e35592d5077e0dec09d843106b64a140208227033d032e37180d2815b01dc01a8053028e0e04a5691c909d601e427f83db06be026401184bf27e6125c1b88aeb15c6183410383e909ed0266029862100ee1aac07e81c30c6902464c980ca80ef0e04a9080ad012216ac03b810b07be4d549588053228220dc0a3801b023e0554108883d0396268427491f921aa118404c86b70b024b6a056c09100ee042c1ef9355256239240299141072e20dc26b8147003607fca43811f0a3a0cfc03c85dd06be03ac0fb81cb134213a42ac91f9130a435423080a58e6a0dc2048c07702160f7c9aa92b11c92014c0a3809103fe521c08f81210a3a0cfc03c811d06be0dbc0c8821d0bee07840e5409180ee042c1ef93552562014c8a08837070254841d7811f024208444d084e9081a47e40528a2480ef4ac40f1810b07be4d548a08397106e135c0a3801b00420e0400c81ab18021d6c3c881731dda096c048805700ee0de46df920b075d01de097810b07be051c00d81ab106e135c95881e322820e5c0108c010eb61e440b9825b012602b400c817502a2053477687590fb60edc3c387b326aa39241c0948700f20d7c03b937f0ff6144441087ad043e0d1c0a080eb0b7e0e341b78344825f4ac40f1883709ae051c00d8019035645041cb802118021d6c3c88eed0eb21f6c1db87b31052042c1ef94c926fe0624a43807900ee16b4097418980a6145415385dd031205bc04c84bb0549093e32284ac828f046c1c78053097a051c15081e9004208fc41b914109ae0e5c12780f302ce01b4128c0191dda433c600424f847e1ee48a0423f80a61afa0a3c053097a54d41c78053290e01e44ce84bd0a6a2e4c41b810b22820f7c26b9181072e046c0b3806d00420edc60088290f661d6c3ac87910fb605cc0a3825b05e2024427c8057070e467494892db08e502060408302846b07cc116c20d0491045e2148116841b00643d887b30f223bda0fbc1b103ed081e1278ac1212d07de98393e8805700ac0fb893d0e2a24020fbc6fb0e1223fa09cc0b503ee0e9481f904d02723fa20fbd099215604e45f141f188c6509422e41df8b1e4cba046c34d06a202343fa418f850e0a4c1b940a7814e24bc499852b1255029e053818e83bb21e443d858510fd076e8d080448393095c0e4870d0e021c6c57c41c983921c2438a8b3083932bd437d8af6811b15dc04641c58392445c0e241c9925a22fc2c38932838b22b446d858711b9025e0d784db103e53e404b41c38cd616e20d2c4970ce64334a9a4197896e129423841599d02) (ReplayFast.packedGroup 6 0x7a4122406185d20182065c4e3019502c60d580b0826306ac11a412f83d208da096c17d002502ce00780b2820319a4080412b830a004a046c293011904a61d0819a81ab507c06a41278dc202b208ec69f002504360298538821700b42984109810e4ed202bc057002503fe112865a8183003c0604023804e008a07ec00f0cfd03e6325801281e706dc73840ed9cfa004a075c00f0bc90396890801281c707ec00940db844a4022069c00f0ac9033e00784b88187003c21d40b5801e1052056c00f07f1029600783f48143003c1ea409f801e0eea04ec00f06e90266007827a812f003c0954093801e1642048c00f0881022e00783ec810f06c4009407f852a04a43eb913880d3043c361813080c300ec0828459118222b417b83010415016600780e4806f133c60440158cee1d02009c38f00a6093c0098399001e0f1c00d80af002e129c76b8053096a00dc1e783dd07ae0da425780bb062a10bc0b6802d232a00542584037806e004c00783c70036005c0b684ae806f0dfc02984b500260e6421e800f078e006c057802d003e0c1c25780bb093e00542588037030617dc0de80c30142226c45186f50e761ca40d083d3112e22a4a1c88a706820c5404b840a806f003c1e3801b015e004c1cc8053096a00b405d80150962129c76b920f278213c403c91f901ea0ecc2bd843720fe0b8c18a8061006d00562d580650c0e1bd42844013801e0f1c00d80af25b610a4009831501d200542588053096a01641bf84cb00d208e4014802d095e02ec18386070d1a175c03c887b121e069c04b803b0976060c45e892103de0ffc028891680d301641bd839706fe0054258800f078e004c18a804901d2119400d80af002e008497f9215060e1d6c3ac91c90ac2157401c87db030612bc05d888100de05949a1825f114a0fac31e4059801e0f1c00d80af00260c5400b83cf1fde1db43af876f0f2e02ec2578ed7094e184c1718053096a005425880e923ca08e4014802d060e181c0eb85d70d0e4ed41bb887b1256060c0d4803b08d5005602c8015001e0f1c009831501d2006c05780bb1dae129c9a2837f26a64b6c2bd812902920b8c01384b50aee0c542148061006e117403c84bb08fe1a3488e813a80c300ec087807903de18044574059802a4b6c2bd82e31dae129c00783c700260c54024801b104601149a9801d072e48543ad8841024e060a00aced7094e4d1435592db0aee15ec009800f044e08a402180690792010400a8161024e0fc45454013804a048c96d800f078e006c0578053020a50eca1693bf096a456ca8b858f03a21a6ca65805900c20d4c18e8581050e01a45fb80cf099602e4340847b19a6182446b90f2801f003c03f823900260b1c00d80530a32091c04382ad011603cc41b914104de135c1cb81ab003201dc3e2408b80fe003c0299508810f01fc00780530a32521ca7f807f001e0b1c11c807906be006c19d801304662684079883722820f7c0858e4904de13a42b0831b035647e4075895521aa0294a39407f8026205c01a88310025007e2ea86830a5a17540b5805a8027003c119801302164ac408d81e300a620dc8a083df1c92135c1cb88d5003e0e3c16382f1097a06c401485ef1b7e1f440b383b710521ecc2c582430d42084ca398823085223b404e8395012613242e1401f8026014c1ef88d522820e5c41b84d72562078c08d810b001e08cc00f8dbf0fa217dc03f81cb010e147413785ef0052074c8dc87610f6e1d44899854102fe024428383bd03820e5203fc013001e08cc08592b1106e0f7c46a801f1b7e1f442fb9141072e135c0f1811b0032022c11c84af016a00043ad87911dda05d403f82e28117022c009800f0466042c9588053106e0f7c46a801f1b7e1f442fb9141072e135c72481e302360edc3d9913301224f1c04c824906ba027c02d84a10d860ebc0e0802910ba051428286570665027e00983df11aa4504007823305b60eba04cc3df11aa17542f7805b07b21332048d2b103c601e48e9835f2886016a045c01302360064007823302164ac441b83df11aa007c6df87d10bee45041cb84d703c6099417d91b70eb61e447768175054e01fe0a59487039e441a00fc01300a60f7c46a92b1106e479c724811b0216003c119860700fe0c1c2e4897b071a36fc3e885f70396258c17e80eb0122007a03fc0530c0e004c8a08397256220dc8f38e490236042c03f80870362022c28e8121067e39f4086896302aa03ac048d48700f1022e1ef88d51c9220dc958810b001e08cc90793c10d9e07fc278818b030201e404f91f906be51cc59490ff2201021e1ef88d5106e042c00782330306483c9e084f123a636fc0e091f9257501fe0298607002645041cb92b1106e479c26b81e30236058c00c81af164601fca7e801f25b63bb402d878f07de1bd40ac90e10f661bb406b913314d61b6c258407f835e058c0f1800f290e01e403f8239096a12c40e785d7047501fe0d783b706be1ecc0f281e10b95007e0b1801300a60f7c46a9141072e20dc26b92b103c6046c085800f0466084428a8299055a0b8c73e802905b60edc0e082ab105e07aa009c053001e046c0098109290e4ebc2fb801f071e08e418384b505c6060c29c84db03da12bc1cb80778f2e02d4285401f802604249d785f7007a078ca43811b001e08cc00f84bd0a32))) (q (q (ReplayFast.packedGroup 6 0x2ec44680c10012044427f81dc8013058c37a82e904124ebc45d83290d7a0cb40a285690389001605e808b0126001400480d31a5a0292004c09f0036004c2f78087023a1d843db824906be01e49e080a4800b006c009809701fa06ac002802301a6027c34383ab00ed001600d801303560064048800f004a027400280d3102e02641dd802123ca0e843ad875f01621e443ce800d22de136426e817128ae0734027804d0192085406382cd05460502002c0930036004c2f784db077204c4056835f077a01e2001c01b01d600ac00d802d0006030c00b8005010e0a9c92f91c9006a086c15683cf241e377c8f282ab0eb612ec01c80751fde0404a8a836a800b004c00182990bba006c0618017005a00ac0798005054e458c92f806b072e0ab408a8078800b004c00182990bba18b41bc802d00561bd400780f30a4e019430380bb006a228c45e920f25b612ec0c3891100763fec01b80a6800700b4015801b0026003c07980050006011c004860701da1724005807904121342005c01b00260d7c096821a8013006c00b801322c6497c8e4803504360e5c14483cf278246dc6ef80790eb61d7c1da835f01ea00e48b792db097605047f7807f02260d14025942c8007006c00280170352021c00485c909f6497c8e4803504360a241e793c11bbe479403c83b50eb61d7c07a842900721e748b7800325ea3fbc03981cd04620d12004c01b0352001400985dd00aa0e5c00492150eb61d8401c879d0f6e085ca3f800b029601e410493af031a039c07040098026002486990e10f5e018a02ac0130bba006c04380050dea0df41bd916309ae0f3c03280550f62018ea3f8079278200d202ac0130bba209c09783b90b16039ca4e848c800b006c00980b50bba011c04380d322c6497c01a821b072e02649e0802100f251fc3d887b30f3a216410b800523b1011e10c85dd04861ec43d9879d10b247d410b402d8056006c00980f3005a011c02a80c3011e02d202ac01b01e600ac01680470032003c0318083005e0004010839700aa0ab2041c01300c60a642ee80f3005600b400d800f0ec21edc124835f00f201ac0de8607010501ae00780350216086c361810f055a377c5fb82aa80c7006c079802b005a011c00c8013029e023c031875b0f221e7434387c502e2172426b826106fa01e41d6803504360a24361810f1bbe2fdc06b40638036003c017800100420e5c144805582160432023c01b0026055409080970bba086400b82430f621ecc3ce885923e6085a016c01b002606ac7c881550242025c2ee80170772054c016821b04de377c8f281910ec212ec3db806928fe01e2015c01b002603cc02380550be6018c05e802b016601ac0d58155024204e43d887b30f3a21641dc821702a6002490a8f91005a086c1d0826e80d7006c00985f30166005c0b787b10f661e7442c802f000200241cb837d09ae04c40aa90d3024100ae031801300aa17cc0798047003600ac2508f91037a228c51790d1011a0d3ca22402b80c601540798047001e02ec0158371042222c2015c00f003602ec00985f300560dfc1bd84d7223a04c447d88bd121e025c01d832110f601ac46e402b801e006c05d85270b56004c2f980bf116223ec01d886f005610f406e837d11ee158c2a7856711fa23e444b863b1022131c0d582d28057003c05d84c5011203040158133004a09f205fc00f0176004c2f980bf117a271c49a86a3023e04dc08384c52a7e125209bc283051a0dca08fc28b17ce11a2083c00f01761cbc9a281971241037600984d709d204c420e811f0c82054a05fc0130be6006c12080dd06fa135c27481b50aae04c405f811f0076271c0188641020d037612085630ace02fc01d89c70062041c06e872f026b0a2c14b837281bb003c05d813701b9041e00780bb098a0964060802501bb065c49289230dee249a05fc00f003602ec0098a91111e131404481ab154a054a031c05501e6011c00780bd00c612848b184fb239202ec2b380bf04124ebc4588323032902fe03c837114de1a9447f40bd81d6006a052c3b90159018e00985f3001e018c1048a8f117a19d405e4063802617cc00780bb034d015607980470036004c15280a5015e018c02a86090736177410c81350076082403c837108ed015600d80a5015e164c2a3800f017e021c17791c91a5a02ec26280550112122c49288b90412168205fc5930a8e004c06e82490f66216400083970ab602fa06ec593014a151c00980e30bde0bbc8b18d2d070a00941cb848b01e20cd2031c0a5002605fc0d5814f011e0e6c031822b004205e43ad87610f3a21043db9457039a0124124821305920cd4a1080e280c7004c0bf81ab0b26003c03140478036004c007836709c60a940528593015e05649d7817f0356023c1cd80470456018e28b84a105de06f42f78082808f004c00d814f035602940578017001e00840bc875b0ebe1e443ce884122de515c0e680470092084c1648335284205c4031810701ba044c0d24159821e02fa0a8cbbb283903ce00981510026078c0518c2b0a2a17a4067803d03ce046c140801700b203cc9e08103094600d41ac8a270eda1d7c8f2811d0da214620a8c1f503e607a403c8155029b4f043634149830e152c0de4147945e1c545344145917a22c411e888e82870dc415f87c1088645aa09cc5dd0432) (ReplayFast.packedGroup 6 0x2292003c6f5002e00840028053002e010c00986f5004e130424b811b0002017c00381ff005646eca3480810a9a3e42013c017008600fc37a802b000245b42bd8f35090a076c2a685d2802f001437a802d004e0c5c00984c1092e026c0298001231e4f8c0728609156607e400b4027805a001437a8035004e1bac0008f3522da2dac1c193330cf22502016c005006a00b40138000805b1bd401591bb28d21534250402b800a00d2014c6f5001a0dc2010c2bf223100760ab81fd23bd001e0038474802f051c52a400d841e080c000400b815e00b2003c27d062e463a002c11b0012014c00780bb002600049e38079000a09fc003800b002e00340d5806d010a025a00bc0530016001c0028001278e01e400780fb037a12f40b3806706f615841bf400d80f2014c449886705fe0c2c17a8897114e22541b883cb03aa1bd496d805a801700ec003c05300024f1c00280570236002400780bb002600f4003810b037a3e44447400981d601641c34007820a039c0298001278e001402b800f00f2046c05d8013000e045c8b6821b00b200341af955313960dc41fe87d70976050c01d8336800f00140298001001e02ec00392db0012002c10d856f0a760dba005c10501ce014c00093c700ae01e4009811b00b200341af95530016008c1b8400b81f2002c30487390e7600ec038400d80b202843f982c700da059c024802107420932005c0790026016c37a836106e223ea004c00500a6000408d800f0176004c0de8f91075e007c1bd844f22da086c30380591145001e01d811b00a600042bd821b00b215fc9e3800500ae003c13f8079017601841bd837f034615741d7400580a600049e3800f0176483c8c091ef03fe2034082821b09f6157c133857f000a03bc1d7810108aa1012002c05300024f1c8c0810503fe099c0ab802900a2001441181df03b1001692f81508007014c000c0030002004c00282a102ce053c08d808f0b2e001c16380a1070e04a46ef87f3004a11ca003c01302ce023c2cb80a11726145c178800b070d00160008005000603cc08d82a10026165c10c85dd0142086c003812b05e1001e02c80130142458c27d925f23920e5c16383cf0042011c90381a90ad61d6a002c001000a483c9e0853517260284150838708ce01e469687f305e20b2ca46877910b2042408d400580060004a9a4003897a000607980010a2a000c002851d029e006c06780170026003c051810b0a3209748f2812909ee1d6c1ac879d004a06ca002c01b019e02bc00b801324be47240518519079e47946ef875b09ee00e43ce8fef06b2009409185cb006a3cdca164003803600040678515002603cc29680030b96178c10c812b0145000e00780bb003603cc0008003037a14b404380cf015e16f46158221111e03dc074821109460d6421792950d8215dc346837e8007006c2968087019e02bc009800301460eac084875f22de001403c835f01ea00b42448141003e3fdc2514005819e4f0467484a301e20d62001c01b0a5a021c06780af0026003c26684a102d60d9c01682810412036445e8a8f0cea4dd2000c01b002603cc01580bd0002030c00182a70bde021c0168079029a004c00d80c3054e021c2f7802d00f205540de84db0036021c061800f01760bac110889f075603dc074889905ba0dac1bb950a800703cc0158003017a149c011800900390006079802b000602f400280070002003400ec025003602f4009800f01760074060802f044206ac374402f812a180c40b86e5005e071c2e883b1033a05840208043091e02ac0cf402f8aaa152c1be401d8c06205c3729169111a010c09d837a801b000c01580f3017a00140038001004a006c009800f1f2206f400684bb00d2084405d888e801b006c0de80131f22003c06080bb0441000600d86f50026016c071802304823e440de802d00f20004081800d0033003c05d84bf04022272006c42f2a161b0c22f83cf0d821244119853f02f614ea000c0130036038c7c8802d00f206f40078001021e02ec43380e9067e0e342da800b8d0e433c08440018002006a003c01b01e600ac0018005002e02f437a800b00b6038c0118241001a001c04382f300320dfc281801d278233a4246822307190076009807906be0ee4402848d08ce0e3200cc01b079e0da41c686c10dbd001e071801b002600b403c93c119d200060038397000200643ad40078182038c00d801700260dec1e780190eb61e143d8802f04860074003821300de01143b381130f264334066812709320cf2016c01706be09243d887b300722164000802f072e001c1bd83cf129d00663bb83b9024d003600d8013001e0a74145829b05da08cc05c81bf010e00841d1888f00661b62005c01b001e00940058527010e003414e828b053616fc05c81bf01d20882006c00f0036149c00985ef010e003435586e5004a00643178431076602ec016803706f64d4c0bb80c126ca121c24784910226143c1d583a3048d00de30f83af06ee0fc406a941d117a0524451402d8862006c1be837f072e4d141e080010182121c24782b50ebd0066007801b0a4e004c2f78087001a1aac5458855079e4d141be80c1072e01ec02486fe801b0a44141828f048202e40df88a28017002417685c507721234907855b08124ecc1f883ae80130094009800f22c613ec92f91c90c06)) (q (ReplayFast.packedGroup 4 0x8b2010c005000e004c1af8079000650d40108023090602b419c807d0929008e0298017000e004c1af8079000650d406880070036008402982230ce10086002800100a604f4002800700260d7c03c801b001a014c001800f0046008405684a3091a02bc0438035017647bc0de86d7111d008e002800301fe00d2010c053002e0014003801306be01e400d800d0006003c0578035017647bc1128f91037a2244117888e803b008c01a4007800a08fa000c00500021bd400380530da5005e1dc80ce800f0ba400280010dea066431f80892229000600b86f506e20ba40cc86f5002e04d40c78371000e0aec33a8137037200740004017800e1bd400b84a10ace0cba00bc6f50042005c00386f5027e19241be40178dea005c010c0050989005e00386f510c204fa003c11b001e008400b8007001202ec45388a50e1e225a010c003000a1bd42628017000a003c0098035017606ac8f7806d03a6054c1b382de802f001400b86f506e200a40298001007a0c4c8c78034802f046c00286f5098a1bd488c82bd0566001c00b80870012010c01089251192236449181690dee1c2c45c892700622482010c34f00861bd401089390e2e1c0449a80b71279008638886fb0e1a24cc466893b11be00c40b488be802f1bd488c82bd000e0024453889d0e1a) (q (ReplayFast.packedGroup 3 0x3e440058249012e034c26d820c80030004006807900a6000c003801b0012004c26680cf005600948f7944106b2147402b85d5040900360028035000a00840008007000650d40608009001a00f4991800f16d608941f080db22da51ac008815b02be02a418f8431008a4bc431a811308f212140a087850eee046400a8334801f0014003801b015e02b40298016801300140628001000a046c00e80650026003c00480bb097e000c8f781bd1f22006444e80df070d007600280350002016c00e8603024900760008005091600740018053000201948f7800500421234251815309b6004c0d686d7003e02b41c4801b015e) (ReplayFast.packedGroup 1 0x28035000a0084009800d00f200040fa800900a6000c007800700364c448f7916d0be2017406585d50c06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32329 : (runProg 6 (evenMask 217) (s32329,get4 s32329 0) p32329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h70 h71 h72 h98 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u6 := (R u70 Z247 70)
  have u7 := (R u71 Z300 71)
  have u68 := (R u72 (R u71 (R u70 Z380 70) 71) 72)
  have u80 := (R u72 (R u71 (R u70 Z381 70) 71) 72)
  have u88 := (R u72 (R u71 (R u70 Z382 70) 71) 72)
  have u104 := (R u72 (R u71 (R u70 Z383 70) 71) 72)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s32329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3743,(R Z7713 u108 108),(R u1 Z3 1)⟩,⟨Z1128,Z5338,Z1128,Z1128⟩,⟨Z2226,Z6514,Z2226,Z2226⟩,⟨Z2887,(R Z7346 u108 108),Z2887,Z2887⟩⟩,⟨⟨Z492,Z4921,(R Z7819 u108 108),Z492⟩,⟨(R u27 Z1377 27),Z5439,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2420,(R (R Z6780 u68 68) u80 80),Z2420,Z2420⟩,⟨(R Z3101 u108 108),(R Z7441 u80 80),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z704,Z5011,Z704,Z704⟩,⟨Z1513,Z5770,Z1513,Z1513⟩,⟨(R u98 Z2586 98),(R (R Z6861 u68 68) u104 104),(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3270,Z7535,Z3270,Z3270⟩⟩,⟨⟨Z916,Z5140,Z916,Z916⟩,⟨Z1765,(R Z6262 u104 104),Z1765,Z1765⟩,⟨Z2748,Z7243,Z2748,Z2748⟩,⟨Z3463,Z7627,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3792,Z7730,(R u1 Z92 1)⟩,⟨(R u71 Z1186 71),Z5359,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨Z2243,(R Z6608 u104 104),Z2243,Z2243⟩,⟨(R u121 Z2934 121),(R Z7375 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4947,Z7837,(R u91 Z548 91)⟩,⟨Z1394,Z5490,Z1394,Z1394⟩,⟨Z2443,(R (R Z6798 u68 68) u104 104),Z2443,Z2443⟩,⟨Z3158,(R (R Z7466 u80 80) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u71 Z764 71),Z5038,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1537,Z5852,Z1537,Z1537⟩,⟨Z2642,(R Z6878 u68 68),Z2642,Z2642⟩,⟨Z3292,Z7552,Z3292,Z3292⟩⟩,⟨⟨(R u91 Z973 91),Z5184,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1827,(R Z6340 u80 80),Z1827,Z1827⟩,⟨(R Z2800 u102 102),(R Z7271 u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3522,(R Z7655 u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z332 71) 72),Z3859,Z7784,(R u72 (R u71 Z332 71) 72)⟩,⟨Z1223,Z5382,Z1223,Z1223⟩,⟨Z2342,Z6660,Z2342,Z2342⟩,⟨(R u57 Z2952 57),(R (R Z7403 u80 80) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4964,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u91 Z1428 91),Z5600,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6818 u68 68) u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3199,(R Z7484 u80 80),Z3199,Z3199⟩⟩,⟨⟨(R Z798 u8 8),Z5061,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1560 27),(R (R Z5984 u68 68) u88 88),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2670,(R Z7199 u80 80),Z2670,Z2670⟩,⟨Z3313,(R (R Z7571 u88 88) u108 108),Z3313,Z3313⟩⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z5244,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u121 Z2093 121),Z6391,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2841,(R Z7294 u80 80),Z2841,Z2841⟩,⟨Z3570,(R (R Z7671 u88 88) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z459,Z3884,(R Z7803 u104 104),Z459⟩,⟨Z1324,Z5405,Z1324,Z1324⟩,⟨(R Z2380 u102 102),(R Z6758 u68 68),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7422 u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4989,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1495,Z5713,Z1495,Z1495⟩,⟨(R Z2564 u34 34),(R Z6836 u68 68),(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3236,(R Z7507 u88 88),Z3236,Z3236⟩⟩,⟨⟨Z878,Z5083,Z878,Z878⟩,⟨Z1621,(R Z6186 u88 88),Z1621,Z1621⟩,⟨Z2689,Z7221,Z2689,Z2689⟩,⟨Z3357,(R (R Z7605 u104 104) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z1094 u69 69),Z5316,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z2162,(R Z6472 u88 88),Z2162,Z2162⟩,⟨Z2865,Z7317,Z2865,Z2865⟩,⟨Z3647,(R Z7697 u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3753,(R Z7717 u108 108),(R u1 Z10 1)⟩,⟨(R u70 Z1138 70),Z5342,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2230,Z6530,Z2230,Z2230⟩,⟨(R (R Z2909 u88 88) u104 104),Z7351,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z504,Z4929,(R Z7823 u108 108),Z504⟩,⟨(R u91 Z1381 91),Z5447,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2430 u103 103),(R (R (R Z6785 u68 68) u80 80) u104 104),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u57 Z3106 57),(R (R Z7454 u80 80) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u70 Z714 70),Z5018,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1518,Z5793,Z1518,Z1518⟩,⟨Z2600,(R (R Z6866 u68 68) u108 108),Z2600,Z2600⟩,⟨Z3274,(R (R Z7539 u104 104) u108 108),Z3274,Z3274⟩⟩,⟨⟨Z924,Z5146,Z924,Z924⟩,⟨Z1800,(R Z6296 u80 80),Z1800,Z1800⟩,⟨Z2771,(R Z7257 u104 104),Z2771,Z2771⟩,⟨Z3472,(R Z7634 u88 88),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3813,(R Z7770 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1194 71),Z5363,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u101 Z2304 101),(R Z6616 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2939 121),Z7384,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4951,Z7841,(R u91 Z557 91)⟩,⟨(R u27 Z1398 27),Z5525,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2447,(R Z6802 u68 68),Z2447,Z2447⟩,⟨Z3178,(R (R Z7471 u80 80) u108 108),Z3178,Z3178⟩⟩,⟨⟨(R u71 Z770 71),Z5042,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1542,Z5863,Z1542,Z1542⟩,⟨Z2648,(R Z6882 u68 68),Z2648,Z2648⟩,⟨Z3298,Z7556,Z3298,Z3298⟩⟩,⟨⟨Z989,Z5195,Z989,Z989⟩,⟨Z1837,Z6360,Z1837,Z1837⟩,⟨(R Z2805 u102 102),(R Z7276 u108 108),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3534,(R Z7659 u88 88),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3863,Z7788,(R u1 Z411 1)⟩,⟨(R Z1227 u8 8),Z5388,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2356,Z6676,Z2356,Z2356⟩,⟨(R u121 Z2974 121),(R Z7407 u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z630,Z4972,Z630,Z630⟩,⟨Z1447,Z5610,Z1447,Z1447⟩,⟨(R u121 Z2516 121),(R (R Z6823 u68 68) u88 88),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3203,(R Z7488 u80 80),Z3203,Z3203⟩⟩,⟨⟨(R Z803 u8 8),Z5067,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1571 27),(R (R Z6000 u68 68) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2676,Z7204,Z2676,Z2676⟩,⟨Z3317,Z7579,Z3317,Z3317⟩⟩,⟨⟨(R (R Z1065 u5 5) u53 53),Z5255,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u121 Z2106 121),(R Z6420 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2850,(R (R Z7299 u80 80) u104 104),Z2850,Z2850⟩,⟨Z3579,(R Z7675 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z475,Z4907,(R Z7807 u104 104),Z475⟩,⟨Z1331,Z5413,Z1331,Z1331⟩,⟨Z2389,(R (R Z6764 u68 68) u80 80),Z2389,Z2389⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7427 u80 80) u88 88) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z672,Z4997,Z672,Z672⟩,⟨Z1500,Z5735,Z1500,Z1500⟩,⟨(R u98 Z2570 98),(R (R Z6849 u68 68) u108 108),(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3247,(R Z7511 u88 88),Z3247,Z3247⟩⟩,⟨⟨Z894,Z5087,Z894,Z894⟩,⟨Z1629,(R Z6204 u104 104),Z1629,Z1629⟩,⟨Z2693,(R (R Z7230 u88 88) u104 104),Z2693,Z2693⟩,⟨Z3413,(R Z7609 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z1099,Z5322,Z1099,Z1099⟩,⟨Z2175,(R Z6484 u88 88),Z2175,Z2175⟩,⟨Z2869,Z7326,Z2869,Z2869⟩,⟨Z3690,Z7701,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,Z7721,(R u65 Z26 65)⟩,⟨(R Z1143 u88 88),Z5349,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2234,Z6580,Z2234,Z2234⟩,⟨(R u57 Z2923 57),Z7365,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z510 u66 66),Z4938,(R Z7828 u108 108),(R Z510 u66 66)⟩,⟨(R u91 Z1385 91),Z5462,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2435,(R (R Z6789 u68 68) u80 80),Z2435,Z2435⟩,⟨(R u121 Z3136 121),(R Z7458 u80 80),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z720 u80 80),Z5026,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1528,Z5820,Z1528,Z1528⟩,⟨Z2616,(R Z6870 u68 68),Z2616,Z2616⟩,⟨Z3278,(R Z7543 u104 104),Z3278,Z3278⟩⟩,⟨⟨(R Z933 u66 66),Z5172,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z6316 u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2783,Z7262,Z2783,Z2783⟩,⟨Z3489,(R Z7638 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3823,(R Z7774 u104 104),(R Z163 u8 8)⟩,⟨Z1205,Z5370,Z1205,Z1205⟩,⟨(R u101 Z2313 101),(R Z6624 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2943 121),Z7388,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z578,Z4955,Z7846,Z578⟩,⟨(R u27 Z1404 27),Z5567,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2451,(R Z6809 u68 68),Z2451,Z2451⟩,⟨Z3187,(R Z7475 u80 80),Z3187,Z3187⟩⟩,⟨⟨Z781,Z5048,Z781,Z781⟩,⟨Z1548,Z5872,Z1548,Z1548⟩,⟨Z2654,(R Z7180 u104 104),Z2654,Z2654⟩,⟨Z3304,Z7560,Z3304,Z3304⟩⟩,⟨⟨Z1008,Z5204,Z1008,Z1008⟩,⟨(R u101 Z1901 101),(R Z6374 u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2827 u39 39) u53 53),Z7281,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩,⟨Z3546,(R (R Z7663 u88 88) u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z429,Z3873,Z7794,Z429⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5397,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2365,(R Z6748 u68 68),Z2365,Z2365⟩,⟨(R u121 Z2978 121),(R (R Z7411 u80 80) u88 88),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4980,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1469,Z5636,Z1469,Z1469⟩,⟨(R u121 Z2529 121),(R (R Z6827 u68 68) u88 88),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3207,Z7495,Z3207,Z3207⟩⟩,⟨⟨(R u1 Z840 1),Z5075,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1586 91),(R Z6012 u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2680,Z7209,Z2680,Z2680⟩,⟨Z3326,Z7585,Z3326,Z3326⟩⟩,⟨⟨Z1072,Z5293,Z1072,Z1072⟩,⟨Z2130,(R Z6452 u88 88),Z2130,Z2130⟩,⟨(R Z2857 u103 103),(R Z7303 u80 80),(R Z2857 u103 103),(R Z2857 u103 103)⟩,⟨Z3599,(R Z7679 u88 88),Z3599,Z3599⟩⟩⟩,⟨⟨⟨Z482,Z4911,(R Z7811 u104 104),Z482⟩,⟨Z1350,Z5417,Z1350,Z1350⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z6770 u68 68),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3074,(R (R Z7431 u80 80) u88 88),Z3074,Z3074⟩⟩,⟨⟨Z678,Z5003,Z678,Z678⟩,⟨Z1504,Z5748,Z1504,Z1504⟩,⟨(R u98 Z2577 98),(R Z6853 u68 68),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3260,Z7516,Z3260,Z3260⟩⟩,⟨⟨Z904,Z5117,Z904,Z904⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6234 u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u101 Z2732 101),(R Z7234 u88 88),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3433,(R Z7615 u108 108),Z3433,Z3433⟩⟩,⟨⟨Z1106,Z5326,Z1106,Z1106⟩,⟨Z2207,(R Z6501 u104 104),Z2207,Z2207⟩,⟨Z2873,(R (R Z7335 u88 88) u104 104),Z2873,Z2873⟩,⟨Z3696,(R (R Z7705 u104 104) u108 108),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3783,Z7726,(R u1 Z38 1)⟩,⟨Z1152,Z5353,Z1152,Z1152⟩,⟨Z2239,Z6596,Z2239,Z2239⟩,⟨(R u121 Z2930 121),(R Z7371 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4942,Z7833,(R u27 Z531 27)⟩,⟨(R u91 Z1390 91),Z5474,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2439,(R Z6793 u68 68),Z2439,Z2439⟩,⟨(R u121 Z3143 121),(R (R Z7462 u80 80) u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z728,Z5033,Z728,Z728⟩,⟨Z1533,Z5848,Z1533,Z1533⟩,⟨Z2630,(R Z6874 u68 68),Z2630,Z2630⟩,⟨Z3282,(R Z7548 u108 108),Z3282,Z3282⟩⟩,⟨⟨(R u27 Z945 27),Z5176,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1823,(R Z6328 u80 80),Z1823,Z1823⟩,⟨Z2790,(R Z7267 u104 104),Z2790,Z2790⟩,⟨Z3512,(R Z7642 u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3835,(R Z7779 u108 108),(R Z167 u8 8)⟩,⟨Z1212,Z5375,Z1212,Z1212⟩,⟨(R u101 Z2322 101),(R Z6631 u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2947 57),Z7395,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4959,Z7850,(R (R Z612 u68 68) u80 80)⟩,⟨(R u91 Z1424 91),Z5593,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2455,(R Z6813 u68 68),Z2455,Z2455⟩,⟨Z3195,(R Z7479 u80 80),Z3195,Z3195⟩⟩,⟨⟨Z789,Z5054,Z789,Z789⟩,⟨Z1552,(R (R Z5972 u68 68) u80 80),Z1552,Z1552⟩,⟨Z2660,(R (R Z7190 u80 80) u88 88),Z2660,Z2660⟩,⟨Z3308,Z7564,Z3308,Z3308⟩⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z5235,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u38 (R u37 Z1913 37) 38),Z6384,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2834,Z7287,Z2834,Z2834⟩,⟨Z3563,(R (R Z7667 u88 88) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z443 65),Z3880,(R (R Z7799 u104 104) u108 108),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5401,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2374,(R (R Z6752 u68 68) u88 88),Z2374,Z2374⟩,⟨(R u121 Z2982 121),(R (R Z7416 u80 80) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z660,Z4984,Z660,Z660⟩,⟨Z1482,Z5691,Z1482,Z1482⟩,⟨Z2548,(R (R Z6832 u68 68) u108 108),Z2548,Z2548⟩,⟨Z3211,(R Z7503 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z866 65),Z5079,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1597 91),(R Z6020 u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2685,Z7213,Z2685,Z2685⟩,⟨Z3351,Z7600,Z3351,Z3351⟩⟩,⟨⟨(R Z1089 u69 69),Z5300,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨Z2150,(R (R Z6464 u88 88) u104 104),Z2150,Z2150⟩,⟨Z2861,Z7311,Z2861,Z2861⟩,⟨Z3620,(R Z7684 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z486,Z4915,(R Z7815 u104 104),Z486⟩,⟨Z1355,Z5432,Z1355,Z1355⟩,⟨Z2412,(R Z6775 u68 68),Z2412,Z2412⟩,⟨Z3093,(R (R Z7436 u80 80) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z687,Z5007,Z687,Z687⟩,⟨Z1509,Z5752,Z1509,Z1509⟩,⟨(R u98 Z2581 98),(R (R Z6857 u68 68) u104 104),(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨Z3266,(R Z7531 u104 104),Z3266,Z3266⟩⟩,⟨⟨Z909,Z5133,Z909,Z909⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z6246 u88 88),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u101 Z2740 101),Z7239,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3445,Z7620,Z3445,Z3445⟩⟩,⟨⟨Z1117,Z5333,Z1117,Z1117⟩,⟨(R Z2219 u108 108),(R Z6506 u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2877,(R Z7340 u88 88),Z2877,Z2877⟩,⟨Z3726,(R Z7709 u104 104),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3746,(R Z7714 u108 108),(R u1 Z5 1)⟩,⟨(R u70 Z1129 70),Z5339,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z2227,Z6516,Z2227,Z2227⟩,⟨Z2890,Z7347,Z2890,Z2890⟩⟩,⟨⟨Z495,Z4924,(R Z7820 u108 108),Z495⟩,⟨(R u91 Z1378 91),Z5441,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2421,(R (R (R Z6781 u68 68) u80 80) u88 88),Z2421,Z2421⟩,⟨(R Z3102 u108 108),(R Z7442 u80 80),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u70 Z705 70),Z5013,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1514,Z5771,Z1514,Z1514⟩,⟨(R u98 Z2587 98),(R (R Z6862 u68 68) u104 104),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3271,Z7536,Z3271,Z3271⟩⟩,⟨⟨Z918,Z5141,Z918,Z918⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z6264 u104 104),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2753,Z7245,Z2753,Z2753⟩,⟨Z3469,Z7629,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3795,Z7731,(R u1 Z103 1)⟩,⟨(R u71 Z1188 71),Z5360,(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨Z2245,(R Z6610 u104 104),Z2245,Z2245⟩,⟨(R u121 Z2935 121),(R Z7376 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4948,Z7838,(R u91 Z550 91)⟩,⟨(R u27 Z1395 27),Z5491,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2444,(R (R Z6799 u68 68) u108 108),Z2444,Z2444⟩,⟨Z3172,(R (R Z7467 u80 80) u104 104),Z3172,Z3172⟩⟩,⟨⟨(R u71 Z765 71),Z5039,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1538,Z5853,Z1538,Z1538⟩,⟨Z2644,(R Z6879 u68 68),Z2644,Z2644⟩,⟨Z3293,Z7553,Z3293,Z3293⟩⟩,⟨⟨(R u91 Z977 91),Z5190,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1828,(R Z6344 u80 80),Z1828,Z1828⟩,⟨(R Z2802 u102 102),(R Z7272 u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3524,(R Z7656 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z334 71) 72),Z3860,Z7785,(R u72 (R u71 Z334 71) 72)⟩,⟨(R Z1224 u8 8),Z5383,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2345,Z6662,Z2345,Z2345⟩,⟨(R u57 Z2953 57),(R (R Z7404 u80 80) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z618,Z4965,Z618,Z618⟩,⟨(R u91 Z1429 91),Z5601,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R Z6820 u68 68) u88 88),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3200,(R Z7485 u80 80),Z3200,Z3200⟩⟩,⟨⟨(R Z799 u8 8),Z5062,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1565 27),(R Z5986 u68 68),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2673,(R Z7200 u80 80),Z2673,Z2673⟩,⟨Z3314,(R Z7572 u88 88),Z3314,Z3314⟩⟩,⟨⟨Z1042,Z5247,Z1042,Z1042⟩,⟨(R u121 Z2096 121),Z6392,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2843,(R (R Z7295 u80 80) u88 88),Z2843,Z2843⟩,⟨Z3572,(R (R Z7672 u88 88) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z465,Z3886,(R Z7804 u104 104),Z465⟩,⟨Z1326,Z5408,Z1326,Z1326⟩,⟨(R Z2381 u102 102),(R Z6760 u68 68),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7423 u80 80) u88 88),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4990,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1496,Z5725,Z1496,Z1496⟩,⟨(R Z2565 u34 34),(R Z6837 u68 68),(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3237,(R Z7508 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z883,Z5084,Z883,Z883⟩,⟨Z1622,Z6190,Z1622,Z1622⟩,⟨Z2690,Z7224,Z2690,Z2690⟩,⟨Z3359,(R Z7606 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z1095,Z5317,Z1095,Z1095⟩,⟨(R u98 Z2163 98),(R Z6474 u88 88),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2866,Z7318,Z2866,Z2866⟩,⟨Z3649,(R Z7698 u108 108),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,Z7718,(R u1 Z15 1)⟩,⟨Z1139,Z5345,Z1139,Z1139⟩,⟨Z2231,Z6532,Z2231,Z2231⟩,⟨(R (R Z2910 u88 88) u104 104),Z7352,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R Z506 u66 66),Z4930,(R Z7824 u108 108),(R Z506 u66 66)⟩,⟨(R u91 Z1382 91),Z5452,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2432 u103 103),(R (R (R Z6786 u68 68) u80 80) u108 108),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u57 Z3112 57),(R Z7455 u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u70 Z715 70),Z5021,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1519,Z5798,Z1519,Z1519⟩,⟨Z2604,(R (R Z6867 u68 68) u108 108),Z2604,Z2604⟩,⟨Z3275,(R Z7540 u104 104),Z3275,Z3275⟩⟩,⟨⟨Z927,Z5153,Z927,Z927⟩,⟨Z1801,(R (R Z6302 u80 80) u88 88),Z1801,Z1801⟩,⟨(R Z2775 u53 53),Z7259,(R Z2775 u53 53),(R Z2775 u53 53)⟩,⟨Z3473,(R (R Z7635 u88 88) u104 104),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,(R Z7771 u104 104),(R u65 Z129 65)⟩,⟨(R Z1196 u88 88),Z5364,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u101 Z2307 101),(R Z6618 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2940 121),Z7385,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4952,Z7843,(R u91 Z558 91)⟩,⟨(R u27 Z1400 27),Z5527,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2448,(R Z6803 u68 68),Z2448,Z2448⟩,⟨Z3180,(R (R Z7472 u80 80) u108 108),Z3180,Z3180⟩⟩,⟨⟨(R Z773 u80 80),Z5043,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1544,Z5869,Z1544,Z1544⟩,⟨Z2649,(R Z6883 u68 68),Z2649,Z2649⟩,⟨Z3299,Z7557,Z3299,Z3299⟩⟩,⟨⟨Z1001,Z5196,Z1001,Z1001⟩,⟨Z1838,Z6368,Z1838,Z1838⟩,⟨Z2806,Z7278,Z2806,Z2806⟩,⟨Z3540,(R (R (R Z7660 u88 88) u104 104) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z415 1),Z3864,Z7789,(R u1 Z415 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5390,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2358,Z6680,Z2358,Z2358⟩,⟨(R u121 Z2975 121),(R Z7408 u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4975,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1455,Z5612,Z1455,Z1455⟩,⟨(R u121 Z2519 121),(R (R Z6824 u68 68) u88 88),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3204,(R Z7489 u88 88),Z3204,Z3204⟩⟩,⟨⟨Z830,Z5070,Z830,Z830⟩,⟨(R u91 Z1580 91),(R (R Z6002 u68 68) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2677,Z7206,Z2677,Z2677⟩,⟨Z3319,(R Z7580 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R (R Z1066 u5 5) u53 53),Z5256,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u121 Z2109 121),Z6426,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2853 u103 103),(R (R Z7300 u80 80) u108 108),(R Z2853 u103 103),(R Z2853 u103 103)⟩,⟨Z3589,(R Z7676 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z478,Z4908,(R Z7808 u104 104),Z478⟩,⟨Z1344,Z5414,Z1344,Z1344⟩,⟨Z2392,(R Z6765 u68 68),Z2392,Z2392⟩,⟨Z3052,(R (R Z7428 u80 80) u88 88),Z3052,Z3052⟩⟩,⟨⟨Z674,Z4998,Z674,Z674⟩,⟨Z1501,Z5736,Z1501,Z1501⟩,⟨Z2571,(R Z6850 u68 68),Z2571,Z2571⟩,⟨Z3257,Z7513,Z3257,Z3257⟩⟩,⟨⟨Z896,Z5103,Z896,Z896⟩,⟨Z1645,Z6210,Z1645,Z1645⟩,⟨Z2695,(R (R Z7231 u88 88) u108 108),Z2695,Z2695⟩,⟨Z3415,(R Z7610 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z1100,Z5323,Z1100,Z1100⟩,⟨Z2179,(R Z6490 u88 88),Z2179,Z2179⟩,⟨Z2870,Z7329,Z2870,Z2870⟩,⟨Z3691,Z7702,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3775,Z7722,(R u65 Z31 65)⟩,⟨Z1148,Z5350,Z1148,Z1148⟩,⟨Z2235,Z6584,Z2235,Z2235⟩,⟨(R u57 Z2924 57),Z7366,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z511 u66 66),Z4939,(R Z7829 u108 108),(R Z511 u66 66)⟩,⟨(R u91 Z1387 91),Z5468,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2436,(R (R Z6790 u68 68) u80 80),Z2436,Z2436⟩,⟨(R u121 Z3137 121),(R Z7459 u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z724,Z5029,Z724,Z724⟩,⟨Z1529,Z5840,Z1529,Z1529⟩,⟨Z2621,(R Z6871 u68 68),Z2621,Z2621⟩,⟨Z3279,(R Z7544 u104 104),Z3279,Z3279⟩⟩,⟨⟨(R Z934 u66 66),Z5173,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6318 u80 80) u104 104),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2784,Z7263,Z2784,Z2784⟩,⟨Z3491,(R Z7639 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3824,(R Z7775 u104 104),(R Z164 u8 8)⟩,⟨Z1206,Z5371,Z1206,Z1206⟩,⟨(R u101 Z2316 101),(R Z6626 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2944 121),Z7389,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z580,Z4956,Z7847,Z580⟩,⟨(R u91 Z1421 91),Z5568,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2452,(R (R Z6810 u68 68) u104 104),Z2452,Z2452⟩,⟨Z3188,(R Z7476 u80 80),Z3188,Z3188⟩⟩,⟨⟨Z783,Z5051,Z783,Z783⟩,⟨Z1549,(R Z5962 u68 68),Z1549,Z1549⟩,⟨Z2656,Z7182,Z2656,Z2656⟩,⟨Z3305,Z7561,Z3305,Z3305⟩⟩,⟨⟨Z1011,Z5205,Z1011,Z1011⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R Z6376 u108 108),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨(R (R Z2829 u39 39) u53 53),Z7282,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩,⟨Z3547,(R (R Z7664 u88 88) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),Z3874,Z7795,(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5398,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2367,(R (R Z6749 u68 68) u80 80),Z2367,Z2367⟩,⟨(R u121 Z2979 121),(R Z7412 u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z645,Z4981,Z645,Z645⟩,⟨Z1470,Z5656,Z1470,Z1470⟩,⟨(R u121 Z2532 121),(R (R Z6828 u68 68) u88 88),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3208,Z7497,Z3208,Z3208⟩⟩,⟨⟨(R u1 Z842 1),Z5076,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u91 Z1590 91),(R Z6014 u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2681,Z7210,Z2681,Z2681⟩,⟨Z3337,(R Z7597 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z1073,Z5295,Z1073,Z1073⟩,⟨Z2133,(R Z6458 u88 88),Z2133,Z2133⟩,⟨(R Z2858 u103 103),(R Z7304 u80 80),(R Z2858 u103 103),(R Z2858 u103 103)⟩,⟨Z3603,(R Z7681 u88 88),Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z483,Z4912,(R Z7812 u104 104),Z483⟩,⟨Z1351,Z5424,Z1351,Z1351⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z6771 u68 68) u104 104),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3075,(R (R Z7432 u80 80) u88 88),Z3075,Z3075⟩⟩,⟨⟨Z681,Z5004,Z681,Z681⟩,⟨Z1505,Z5749,Z1505,Z1505⟩,⟨Z2578,(R Z6854 u68 68),Z2578,Z2578⟩,⟨Z3262,Z7518,Z3262,Z3262⟩⟩,⟨⟨Z905,Z5120,Z905,Z905⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6236 u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u101 Z2734 101),(R Z7235 u88 88),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3437,(R Z7617 u108 108),Z3437,Z3437⟩⟩,⟨⟨Z1108,Z5327,Z1108,Z1108⟩,⟨Z2209,(R Z6502 u104 104),Z2209,Z2209⟩,⟨Z2874,(R (R Z7336 u88 88) u108 108),Z2874,Z2874⟩,⟨Z3713,(R Z7706 u104 104),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3784,Z7727,(R u1 Z43 1)⟩,⟨Z1170,Z5356,Z1170,Z1170⟩,⟨Z2240,(R (R Z6602 u104 104) u108 108),Z2240,Z2240⟩,⟨(R u121 Z2931 121),(R Z7372 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4943,Z7834,(R u91 Z541 91)⟩,⟨(R u91 Z1391 91),Z5478,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2440,(R (R Z6794 u68 68) u88 88),Z2440,Z2440⟩,⟨(R u121 Z3144 121),(R (R Z7463 u80 80) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z747,Z5034,Z747,Z747⟩,⟨Z1534,Z5849,Z1534,Z1534⟩,⟨Z2632,(R Z6875 u68 68),Z2632,Z2632⟩,⟨Z3283,(R Z7549 u108 108),Z3283,Z3283⟩⟩,⟨⟨(R u27 Z954 27),Z5177,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1824,(R Z6336 u80 80),Z1824,Z1824⟩,⟨Z2792,(R Z7268 u104 104),Z2792,Z2792⟩,⟨Z3517,(R (R Z7652 u88 88) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z287 70) 72),Z3839,(R Z7780 u108 108),(R u72 (R u70 Z287 70) 72)⟩,⟨Z1216,Z5377,Z1216,Z1216⟩,⟨Z2325,(R Z6632 u108 108),Z2325,Z2325⟩,⟨(R u57 Z2948 57),(R (R Z7399 u80 80) u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4960,Z7851,(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u91 Z1425 91),Z5595,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2464,(R Z6814 u68 68),Z2464,Z2464⟩,⟨Z3196,(R Z7480 u80 80),Z3196,Z3196⟩⟩,⟨⟨Z790,Z5055,Z790,Z790⟩,⟨(R u27 Z1554 27),(R Z5974 u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2662,(R Z7191 u80 80),Z2662,Z2662⟩,⟨Z3310,Z7565,Z3310,Z3310⟩⟩,⟨⟨(R Z1037 u88 88),Z5236,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z2036 u8 8) u39 39),Z6386,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨Z2836,Z7290,Z2836,Z2836⟩,⟨Z3564,(R (R Z7668 u88 88) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z447 65),Z3881,(R (R Z7800 u104 104) u108 108),(R u65 Z447 65)⟩,⟨Z1307,Z5402,Z1307,Z1307⟩,⟨(R Z2376 u102 102),(R Z6753 u68 68),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7417 u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z663,Z4985,Z663,Z663⟩,⟨Z1483,Z5699,Z1483,Z1483⟩,⟨Z2554,(R Z6833 u68 68),Z2554,Z2554⟩,⟨Z3219,(R (R Z7504 u88 88) u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z868 65),Z5080,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u91 Z1598 91),(R Z6028 u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2686,Z7214,Z2686,Z2686⟩,⟨Z3352,Z7601,Z3352,Z3352⟩⟩,⟨⟨(R Z1091 u69 69),Z5313,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨(R u98 Z2152 98),(R (R Z6466 u88 88) u108 108),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2862,(R Z7312 u104 104),Z2862,Z2862⟩,⟨Z3642,(R Z7685 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z488,Z4917,(R Z7816 u104 104),Z488⟩,⟨Z1356,Z5433,Z1356,Z1356⟩,⟨Z2414,(R Z6776 u68 68),Z2414,Z2414⟩,⟨Z3096,(R (R Z7437 u80 80) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z690,Z5008,Z690,Z690⟩,⟨Z1510,Z5761,Z1510,Z1510⟩,⟨(R u98 Z2583 98),(R (R Z6858 u68 68) u104 104),(R u98 Z2583 98),(R u98 Z2583 98)⟩,⟨Z3267,(R Z7532 u108 108),Z3267,Z3267⟩⟩,⟨⟨Z910,Z5135,Z910,Z910⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R Z6248 u88 88),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102)⟩,⟨(R u101 Z2742 101),(R Z7240 u104 104),(R u101 Z2742 101),(R u101 Z2742 101)⟩,⟨Z3446,Z7621,Z3446,Z3446⟩⟩,⟨⟨(R Z1120 u6 6),Z5334,(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨(R Z2220 u108 108),(R Z6508 u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2878,(R Z7341 u88 88),Z2878,Z2878⟩,⟨Z3727,(R Z7710 u104 104),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3750,(R Z7715 u108 108),(R u1 Z6 1)⟩,⟨Z1130,Z5340,Z1130,Z1130⟩,⟨Z2228,Z6522,Z2228,Z2228⟩,⟨Z2896,Z7349,Z2896,Z2896⟩⟩,⟨⟨Z498,Z4925,(R Z7821 u108 108),Z498⟩,⟨(R u91 Z1379 91),Z5443,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2424,(R (R Z6782 u68 68) u80 80),Z2424,Z2424⟩,⟨(R Z3103 u108 108),(R Z7443 u80 80),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u70 Z706 70),Z5014,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1515,Z5784,Z1515,Z1515⟩,⟨Z2589,(R (R Z6863 u68 68) u108 108),Z2589,Z2589⟩,⟨Z3272,Z7537,Z3272,Z3272⟩⟩,⟨⟨Z920,Z5144,Z920,Z920⟩,⟨(R (R Z1788 u33 33) u39 39),Z6282,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2764,Z7246,Z2764,Z2764⟩,⟨Z3470,Z7631,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3799,Z7732,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1190 71),Z5361,(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨Z2248,(R Z6612 u104 104),Z2248,Z2248⟩,⟨(R u121 Z2937 121),(R Z7377 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4949,Z7839,(R u91 Z554 91)⟩,⟨(R u27 Z1396 27),Z5492,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2445,(R Z6800 u68 68),Z2445,Z2445⟩,⟨Z3173,(R (R Z7468 u80 80) u108 108),Z3173,Z3173⟩⟩,⟨⟨Z766,Z5040,Z766,Z766⟩,⟨Z1540,Z5854,Z1540,Z1540⟩,⟨Z2645,(R Z6880 u68 68),Z2645,Z2645⟩,⟨Z3294,Z7554,Z3294,Z3294⟩⟩,⟨⟨(R u91 Z979 91),Z5191,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1835,Z6350,Z1835,Z1835⟩,⟨(R Z2803 u102 102),(R Z7274 u108 108),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3525,(R Z7657 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3861,Z7786,(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R Z1225 u8 8),Z5386,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2348,Z6664,Z2348,Z2348⟩,⟨(R u57 Z2955 57),(R Z7405 u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z621,Z4967,Z621,Z621⟩,⟨(R u91 Z1430 91),Z5606,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z6821 u68 68) u88 88) u104 104),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3201,(R Z7486 u80 80),Z3201,Z3201⟩⟩,⟨⟨(R Z801 u8 8),Z5065,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1566 27),(R Z5996 u68 68),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2674,Z7202,Z2674,Z2674⟩,⟨Z3315,(R Z7574 u88 88),Z3315,Z3315⟩⟩,⟨⟨Z1047,Z5251,Z1047,Z1047⟩,⟨(R u121 Z2100 121),Z6416,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2845,(R Z7296 u80 80),Z2845,Z2845⟩,⟨Z3574,(R Z7673 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z471,Z4904,(R Z7805 u104 104),Z471⟩,⟨Z1329,Z5409,Z1329,Z1329⟩,⟨Z2382,(R Z6761 u68 68),Z2382,Z2382⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7425 u80 80) u88 88),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4991,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1498,Z5732,Z1498,Z1498⟩,⟨(R Z2567 u34 34),(R Z6838 u68 68),(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3245,(R Z7509 u88 88),Z3245,Z3245⟩⟩,⟨⟨Z885,Z5085,Z885,Z885⟩,⟨Z1623,(R Z6202 u104 104),Z1623,Z1623⟩,⟨Z2691,(R Z7227 u88 88),Z2691,Z2691⟩,⟨Z3403,(R Z7607 u104 104),Z3403,Z3403⟩⟩,⟨⟨Z1096,Z5320,Z1096,Z1096⟩,⟨(R Z2166 u108 108),(R Z6476 u88 88),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2867,Z7319,Z2867,Z2867⟩,⟨Z3651,Z7699,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3756,Z7719,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u70 Z1140 70),Z5346,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2232,(R Z6570 u104 104),Z2232,Z2232⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7362 u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R Z507 u66 66),Z4931,(R Z7826 u108 108),(R Z507 u66 66)⟩,⟨(R u91 Z1383 91),Z5457,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2433 u103 103),(R (R Z6787 u68 68) u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u57 Z3118 57),(R Z7456 u80 80),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z716,Z5022,Z716,Z716⟩,⟨Z1521,Z5799,Z1521,Z1521⟩,⟨Z2606,(R (R Z6868 u68 68) u108 108),Z2606,Z2606⟩,⟨Z3276,(R Z7541 u104 104),Z3276,Z3276⟩⟩,⟨⟨(R Z930 u66 66),Z5165,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1811,(R (R Z6304 u80 80) u88 88),Z1811,Z1811⟩,⟨Z2780,Z7260,Z2780,Z2780⟩,⟨Z3475,(R (R Z7636 u88 88) u108 108),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R Z7772 u104 104),(R u65 Z130 65)⟩,⟨Z1202,Z5366,Z1202,Z1202⟩,⟨(R u101 Z2310 101),(R Z6620 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2941 121),Z7386,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z565,Z4953,Z7844,Z565⟩,⟨(R u27 Z1401 27),Z5529,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2449,(R Z6805 u68 68),Z2449,Z2449⟩,⟨Z3181,(R (R Z7473 u80 80) u108 108),Z3181,Z3181⟩⟩,⟨⟨Z778,Z5044,Z778,Z778⟩,⟨Z1545,Z5870,Z1545,Z1545⟩,⟨Z2651,(R Z7173 u80 80),Z2651,Z2651⟩,⟨Z3300,Z7558,Z3300,Z3300⟩⟩,⟨⟨Z1002,Z5197,Z1002,Z1002⟩,⟨(R u98 Z1847 98),(R Z6370 u104 104),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2813,Z7279,Z2813,Z2813⟩,⟨Z3543,(R (R Z7661 u88 88) u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z417 1),Z3866,Z7791,(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5393,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2361,Z6692,Z2361,Z2361⟩,⟨(R u121 Z2976 121),(R Z7409 u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4976,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1461,Z5613,Z1461,Z1461⟩,⟨(R u121 Z2523 121),(R (R Z6825 u68 68) u88 88),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3205,Z7492,Z3205,Z3205⟩⟩,⟨⟨(R u1 Z833 1),Z5072,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1584 91),(R Z6006 u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2678,(R Z7207 u104 104),Z2678,Z2678⟩,⟨Z3321,(R Z7581 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R (R Z1067 u5 5) u53 53),Z5261,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R Z2112 u97 97),Z6428,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R Z2855 u103 103),(R Z7301 u80 80),(R Z2855 u103 103),(R Z2855 u103 103)⟩,⟨Z3596,(R Z7677 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z480,Z4909,(R Z7809 u104 104),Z480⟩,⟨Z1345,Z5415,Z1345,Z1345⟩,⟨Z2401,(R (R Z6767 u68 68) u88 88),Z2401,Z2401⟩,⟨Z3069,(R (R Z7429 u80 80) u88 88),Z3069,Z3069⟩⟩,⟨⟨Z675,Z4999,Z675,Z675⟩,⟨Z1502,Z5737,Z1502,Z1502⟩,⟨(R u98 Z2573 98),(R Z6851 u68 68),(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3258,(R Z7514 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z898,Z5115,Z898,Z898⟩,⟨(R (R Z1653 u80 80) u88 88),Z6222,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2697,(R Z7232 u88 88),Z2697,Z2697⟩,⟨Z3417,(R Z7611 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z1102,Z5324,Z1102,Z1102⟩,⟨Z2188,(R Z6492 u88 88),Z2188,Z2188⟩,⟨Z2871,(R Z7332 u88 88),Z2871,Z2871⟩,⟨Z3692,Z7703,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z3776,Z7723,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z1149,Z5351,Z1149,Z1149⟩,⟨Z2236,Z6588,Z2236,Z2236⟩,⟨(R u57 Z2925 57),Z7367,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4940,(R Z7830 u108 108),(R u27 Z518 27)⟩,⟨(R u91 Z1388 91),Z5469,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2437,(R (R Z6791 u68 68) u80 80),Z2437,Z2437⟩,⟨(R u121 Z3138 121),(R Z7460 u80 80),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z725,Z5030,Z725,Z725⟩,⟨Z1530,Z5844,Z1530,Z1530⟩,⟨Z2623,(R Z6872 u68 68),Z2623,Z2623⟩,⟨Z3280,(R Z7545 u104 104),Z3280,Z3280⟩⟩,⟨⟨(R Z935 u66 66),Z5174,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6320 u80 80) u104 104),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2786,(R (R Z7265 u104 104) u108 108),Z2786,Z2786⟩,⟨Z3493,(R Z7640 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z165,Z3825,(R Z7776 u108 108),Z165⟩,⟨Z1208,Z5372,Z1208,Z1208⟩,⟨(R u101 Z2317 101),(R Z6628 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2945 121),Z7392,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z583,Z4957,Z7848,Z583⟩,⟨(R u91 Z1422 91),Z5587,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2453,(R (R Z6811 u68 68) u108 108),Z2453,Z2453⟩,⟨Z3193,(R Z7477 u80 80),Z3193,Z3193⟩⟩,⟨⟨Z784,Z5052,Z784,Z784⟩,⟨Z1550,(R Z5964 u68 68),Z1550,Z1550⟩,⟨Z2657,Z7185,Z2657,Z2657⟩,⟨Z3306,Z7562,Z3306,Z3306⟩⟩,⟨⟨Z1019,Z5211,Z1019,Z1019⟩,⟨(R u38 (R u37 Z1907 37) 38),Z6378,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R (R Z2830 u39 39) u53 53),Z7283,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩,⟨Z3548,(R (R Z7665 u88 88) u104 104),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),Z3875,(R (R Z7797 u104 104) u108 108),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5399,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2368,(R Z6750 u68 68),Z2368,Z2368⟩,⟨(R u121 Z2980 121),(R Z7414 u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z647,Z4982,Z647,Z647⟩,⟨Z1475,Z5659,Z1475,Z1475⟩,⟨(R Z2537 u97 97),(R Z6830 u68 68),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3209,Z7500,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z859 65),Z5077,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1591 91),(R Z6016 u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2683,Z7211,Z2683,Z2683⟩,⟨Z3339,(R Z7598 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z1077,Z5296,Z1077,Z1077⟩,⟨Z2140,(R Z6460 u88 88),Z2140,Z2140⟩,⟨Z2859,(R Z7305 u80 80),Z2859,Z2859⟩,⟨Z3613,(R Z7682 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z484,Z4913,(R Z7813 u104 104),Z484⟩,⟨Z1352,Z5427,Z1352,Z1352⟩,⟨Z2409,(R Z6773 u68 68),Z2409,Z2409⟩,⟨Z3076,(R (R Z7433 u80 80) u88 88),Z3076,Z3076⟩⟩,⟨⟨Z683,Z5005,Z683,Z683⟩,⟨Z1506,Z5750,Z1506,Z1506⟩,⟨(R u98 Z2579 98),(R Z6855 u68 68),(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3264,Z7519,Z3264,Z3264⟩⟩,⟨⟨Z906,Z5127,Z906,Z906⟩,⟨(R (R Z1658 u80 80) u88 88),Z6240,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u101 Z2736 101),(R Z7236 u88 88),(R u101 Z2736 101),(R u101 Z2736 101)⟩,⟨Z3441,Z7618,Z3441,Z3441⟩⟩,⟨⟨Z1110,Z5328,Z1110,Z1110⟩,⟨Z2214,(R Z6503 u104 104),Z2214,Z2214⟩,⟨Z2875,(R Z7337 u88 88),Z2875,Z2875⟩,⟨Z3716,(R Z7707 u104 104),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3786,Z7728,Z88⟩,⟨(R Z1173 u7 7),Z5357,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2241,(R (R Z6604 u104 104) u108 108),Z2241,Z2241⟩,⟨(R u121 Z2932 121),(R Z7373 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4945,Z7835,(R u91 Z544 91)⟩,⟨(R u91 Z1392 91),Z5485,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2441,(R Z6795 u68 68),Z2441,Z2441⟩,⟨(R u121 Z3149 121),(R (R Z7464 u80 80) u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z750 u7 7),Z5036,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1535,Z5850,Z1535,Z1535⟩,⟨Z2639,(R Z6876 u68 68),Z2639,Z2639⟩,⟨Z3284,(R Z7550 u108 108),Z3284,Z3284⟩⟩,⟨⟨(R u91 Z967 91),Z5178,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1825,(R Z6338 u80 80),Z1825,Z1825⟩,⟨Z2794,(R Z7269 u104 104),Z2794,Z2794⟩,⟨Z3519,(R (R Z7653 u88 88) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102),Z3854,Z7782,(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102)⟩,⟨Z1219,Z5378,Z1219,Z1219⟩,⟨Z2329,(R Z6640 u108 108),Z2329,Z2329⟩,⟨(R u57 Z2949 57),(R Z7400 u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4962,Z7852,(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1426 91),Z5596,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6815 u68 68),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3197,(R Z7482 u80 80),Z3197,Z3197⟩⟩,⟨⟨Z793,Z5056,Z793,Z793⟩,⟨(R u27 Z1558 27),(R Z5976 u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2665,(R (R Z7194 u80 80) u104 104),Z2665,Z2665⟩,⟨Z3311,(R Z7569 u88 88),Z3311,Z3311⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z5240,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u57 Z2067 57),Z6388,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2837,Z7292,Z2837,Z2837⟩,⟨Z3568,(R (R Z7669 u88 88) u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z450 65),Z3882,(R (R Z7801 u104 104) u108 108),(R u65 Z450 65)⟩,⟨Z1318,Z5403,Z1318,Z1318⟩,⟨(R Z2377 u102 102),(R Z6755 u68 68),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7419 u80 80),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4987,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1493,Z5705,Z1493,Z1493⟩,⟨Z2559,(R Z6834 u68 68),Z2559,Z2559⟩,⟨Z3233,(R (R Z7505 u88 88) u108 108),Z3233,Z3233⟩⟩,⟨⟨(R u65 Z872 65),Z5081,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1606,(R Z6174 u80 80),Z1606,Z1606⟩,⟨Z2687,(R Z7215 u88 88),Z2687,Z2687⟩,⟨Z3353,Z7602,Z3353,Z3353⟩⟩,⟨⟨(R Z1092 u69 69),Z5314,(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨(R u98 Z2160 98),(R (R Z6468 u88 88) u108 108),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2863,Z7314,Z2863,Z2863⟩,⟨Z3644,(R Z7686 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z489,Z4918,(R Z7817 u104 104),Z489⟩,⟨Z1357,Z5436,Z1357,Z1357⟩,⟨Z2415,(R Z6778 u68 68),Z2415,Z2415⟩,⟨(R Z3099 u108 108),(R Z7439 u80 80),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u70 Z702 70),Z5009,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1511,Z5764,Z1511,Z1511⟩,⟨(R u98 Z2584 98),(R (R Z6859 u68 68) u104 104),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3268,Z7533,Z3268,Z3268⟩⟩,⟨⟨Z913,Z5136,Z913,Z913⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),Z6250,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102)⟩,⟨(R u101 Z2745 101),(R Z7241 u108 108),(R u101 Z2745 101),(R u101 Z2745 101)⟩,⟨Z3447,Z7623,Z3447,Z3447⟩⟩,⟨⟨Z1126,Z5335,Z1126,Z1126⟩,⟨(R Z2221 u108 108),Z6510,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2879,(R Z7342 u88 88),Z2879,Z2879⟩,⟨Z3729,(R Z7711 u104 104),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3752,(R Z7716 u108 108),(R u1 Z9 1)⟩,⟨(R u70 Z1131 70),Z5341,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2229,Z6524,Z2229,Z2229⟩,⟨(R (R Z2908 u88 88) u104 104),Z7350,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z501,Z4926,(R Z7822 u108 108),Z501⟩,⟨(R u91 Z1380 91),Z5444,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2429 u103 103),(R (R Z6784 u68 68) u80 80),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3105,(R (R Z7453 u80 80) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z707,Z5017,Z707,Z707⟩,⟨Z1516,Z5789,Z1516,Z1516⟩,⟨Z2594,(R (R Z6865 u68 68) u108 108),Z2594,Z2594⟩,⟨Z3273,Z7538,Z3273,Z3273⟩⟩,⟨⟨Z922,Z5145,Z922,Z922⟩,⟨Z1799,(R Z6294 u80 80),Z1799,Z1799⟩,⟨Z2766,Z7247,Z2766,Z2766⟩,⟨Z3471,Z7632,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3811,(R (R Z7769 u104 104) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1193 71),Z5362,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2249,(R Z6614 u104 104),Z2249,Z2249⟩,⟨(R u121 Z2938 121),(R Z7380 u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4950,Z7840,(R u91 Z555 91)⟩,⟨(R u27 Z1397 27),Z5509,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2446,(R Z6801 u68 68),Z2446,Z2446⟩,⟨Z3174,(R (R Z7469 u80 80) u108 108),Z3174,Z3174⟩⟩,⟨⟨(R u71 Z768 71),Z5041,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1541,Z5857,Z1541,Z1541⟩,⟨Z2647,(R Z6881 u68 68),Z2647,Z2647⟩,⟨Z3297,Z7555,Z3297,Z3297⟩⟩,⟨⟨(R u91 Z980 91),Z5192,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1836,Z6358,Z1836,Z1836⟩,⟨(R Z2804 u102 102),(R Z7275 u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3531,(R Z7658 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z406,Z3862,Z7787,Z406⟩,⟨(R Z1226 u8 8),Z5387,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2352 u45 45),Z6668,(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨(R u121 Z2973 121),(R Z7406 u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z624,Z4971,Z624,Z624⟩,⟨Z1446,Z5607,Z1446,Z1446⟩,⟨(R u57 Z2490 57),(R (R (R Z6822 u68 68) u88 88) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3202,(R Z7487 u80 80),Z3202,Z3202⟩⟩,⟨⟨(R Z802 u8 8),Z5066,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1570 27),(R (R Z5998 u68 68) u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2675,(R Z7203 u88 88),Z2675,Z2675⟩,⟨Z3316,(R Z7575 u88 88),Z3316,Z3316⟩⟩,⟨⟨Z1053,Z5253,Z1053,Z1053⟩,⟨(R u121 Z2102 121),(R Z6418 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2847,(R Z7298 u80 80),Z2847,Z2847⟩,⟨Z3575,(R Z7674 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z472,Z4905,(R Z7806 u104 104),Z472⟩,⟨Z1330,Z5412,Z1330,Z1330⟩,⟨Z2388,(R Z6762 u68 68),Z2388,Z2388⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7426 u80 80) u88 88) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z671,Z4995,Z671,Z671⟩,⟨Z1499,Z5734,Z1499,Z1499⟩,⟨Z2568,(R (R Z6848 u68 68) u104 104),Z2568,Z2568⟩,⟨Z3246,(R Z7510 u88 88),Z3246,Z3246⟩⟩,⟨⟨Z888,Z5086,Z888,Z888⟩,⟨Z1626,(R Z6203 u104 104),Z1626,Z1626⟩,⟨Z2692,(R Z7229 u88 88),Z2692,Z2692⟩,⟨Z3412,(R Z7608 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z1097,Z5321,Z1097,Z1097⟩,⟨Z2170,(R Z6482 u88 88),Z2170,Z2170⟩,⟨Z2868,(R Z7324 u104 104),Z2868,Z2868⟩,⟨Z3689,Z7700,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3757,Z7720,(R u65 Z25 65)⟩,⟨(R u70 Z1141 70),Z5348,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2233,(R Z6572 u104 104),Z2233,Z2233⟩,⟨(R u57 Z2916 57),Z7364,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z509 u66 66),Z4937,(R Z7827 u108 108),(R Z509 u66 66)⟩,⟨(R u91 Z1384 91),Z5460,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2434 u103 103),(R (R Z6788 u68 68) u80 80),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u121 Z3132 121),(R Z7457 u80 80),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u70 Z717 70),Z5025,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1524,Z5817,Z1524,Z1524⟩,⟨Z2613,(R Z6869 u68 68),Z2613,Z2613⟩,⟨Z3277,(R Z7542 u104 104),Z3277,Z3277⟩⟩,⟨⟨(R Z932 u66 66),Z5171,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6306 u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2781,Z7261,Z2781,Z2781⟩,⟨Z3488,(R Z7637 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3821,(R Z7773 u104 104),(R Z162 u8 8)⟩,⟨Z1203,Z5369,Z1203,Z1203⟩,⟨(R u101 Z2311 101),(R Z6622 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2942 121),Z7387,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z576,Z4954,Z7845,Z576⟩,⟨(R u27 Z1403 27),Z5535,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2450,(R Z6807 u68 68),Z2450,Z2450⟩,⟨Z3186,(R Z7474 u80 80),Z3186,Z3186⟩⟩,⟨⟨Z780,Z5047,Z780,Z780⟩,⟨Z1546,Z5871,Z1546,Z1546⟩,⟨Z2652,(R Z7176 u88 88),Z2652,Z2652⟩,⟨Z3301,Z7559,Z3301,Z3301⟩⟩,⟨⟨Z1005,Z5201,Z1005,Z1005⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z6372 u104 104),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2824,Z7280,Z2824,Z2824⟩,⟨Z3545,(R (R Z7662 u88 88) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z424 1),Z3868,Z7792,(R u1 Z424 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5394,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2362,Z6708,Z2362,Z2362⟩,⟨(R u121 Z2977 121),(R Z7410 u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4979,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1467,Z5634,Z1467,Z1467⟩,⟨(R u121 Z2525 121),(R (R Z6826 u68 68) u88 88),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3206,(R Z7493 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u1 Z836 1),Z5074,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1585 91),(R Z6008 u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2679,(R Z7208 u108 108),Z2679,Z2679⟩,⟨Z3325,Z7582,Z3325,Z3325⟩⟩,⟨⟨Z1070,Z5292,Z1070,Z1070⟩,⟨Z2117,(R Z6450 u88 88),Z2117,Z2117⟩,⟨(R Z2856 u103 103),(R Z7302 u80 80),(R Z2856 u103 103),(R Z2856 u103 103)⟩,⟨Z3598,(R Z7678 u88 88),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z481,Z4910,(R Z7810 u104 104),Z481⟩,⟨Z1347,Z5416,Z1347,Z1347⟩,⟨(R (R Z2403 u39 39) u45 45),(R Z6768 u68 68),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3073,(R (R Z7430 u80 80) u88 88),Z3073,Z3073⟩⟩,⟨⟨Z677,Z5000,Z677,Z677⟩,⟨Z1503,Z5747,Z1503,Z1503⟩,⟨Z2574,(R Z6852 u68 68),Z2574,Z2574⟩,⟨Z3259,(R Z7515 u108 108),Z3259,Z3259⟩⟩,⟨⟨Z901,Z5116,Z901,Z901⟩,⟨(R Z1654 u88 88),Z6224,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u101 Z2729 101),(R Z7233 u88 88),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3418,(R Z7612 u108 108),Z3418,Z3418⟩⟩,⟨⟨Z1104,Z5325,Z1104,Z1104⟩,⟨Z2193,Z6500,Z2193,Z2193⟩,⟨Z2872,(R Z7334 u88 88),Z2872,Z2872⟩,⟨Z3694,Z7704,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3780,Z7724,(R u1 Z37 1)⟩,⟨Z1150,Z5352,Z1150,Z1150⟩,⟨Z2237,Z6592,Z2237,Z2237⟩,⟨(R u57 Z2929 57),(R (R Z7370 u104 104) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z528 27),Z4941,(R Z7831 u108 108),(R u27 Z528 27)⟩,⟨(R u91 Z1389 91),Z5473,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2438,(R (R Z6792 u68 68) u80 80),Z2438,Z2438⟩,⟨(R u121 Z3142 121),(R (R (R Z7461 u80 80) u104 104) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z727,Z5032,Z727,Z727⟩,⟨Z1531,Z5847,Z1531,Z1531⟩,⟨Z2626,(R Z6873 u68 68),Z2626,Z2626⟩,⟨Z3281,(R Z7546 u108 108),Z3281,Z3281⟩⟩,⟨⟨(R u27 Z941 27),Z5175,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1818,(R Z6326 u80 80),Z1818,Z1818⟩,⟨Z2788,(R Z7266 u104 104),Z2788,Z2788⟩,⟨Z3495,(R Z7641 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3830,(R Z7777 u108 108),(R Z166 u8 8)⟩,⟨Z1210,Z5374,Z1210,Z1210⟩,⟨(R u101 Z2320 101),(R Z6629 u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2946,Z7394,Z2946,Z2946⟩⟩,⟨⟨Z588,Z4958,Z7849,Z588⟩,⟨(R u91 Z1423 91),Z5591,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2454,(R Z6812 u68 68),Z2454,Z2454⟩,⟨Z3194,(R Z7478 u80 80),Z3194,Z3194⟩⟩,⟨⟨Z787,Z5053,Z787,Z787⟩,⟨Z1551,(R (R Z5970 u68 68) u80 80),Z1551,Z1551⟩,⟨Z2658,(R Z7188 u80 80),Z2658,Z2658⟩,⟨Z3307,Z7563,Z3307,Z3307⟩⟩,⟨⟨Z1030,Z5215,Z1030,Z1030⟩,⟨(R u38 (R u37 Z1908 37) 38),Z6380,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2833,Z7284,Z2833,Z2833⟩,⟨Z3550,(R (R Z7666 u88 88) u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),Z3879,(R (R Z7798 u104 104) u108 108),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5400,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2371,(R Z6751 u68 68),Z2371,Z2371⟩,⟨(R u121 Z2981 121),(R (R Z7415 u80 80) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z654,Z4983,Z654,Z654⟩,⟨Z1481,Z5661,Z1481,Z1481⟩,⟨Z2541,(R (R Z6831 u68 68) u104 104),Z2541,Z2541⟩,⟨Z3210,(R Z7501 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z862 65),Z5078,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u91 Z1592 91),(R Z6018 u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2684,Z7212,Z2684,Z2684⟩,⟨Z3341,Z7599,Z3341,Z3341⟩⟩,⟨⟨Z1079,Z5297,Z1079,Z1079⟩,⟨(R u98 Z2148 98),(R (R Z6462 u88 88) u104 104),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2860,(R Z7308 u88 88),Z2860,Z2860⟩,⟨Z3619,(R Z7683 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z485,Z4914,(R Z7814 u104 104),Z485⟩,⟨Z1354,Z5431,Z1354,Z1354⟩,⟨Z2411,(R Z6774 u68 68),Z2411,Z2411⟩,⟨Z3091,(R Z7435 u80 80),Z3091,Z3091⟩⟩,⟨⟨Z684,Z5006,Z684,Z684⟩,⟨Z1507,Z5751,Z1507,Z1507⟩,⟨Z2580,(R (R (R Z6856 u68 68) u104 104) u108 108),Z2580,Z2580⟩,⟨Z3265,Z7521,Z3265,Z3265⟩⟩,⟨⟨Z908,Z5131,Z908,Z908⟩,⟨(R u98 Z1752 98),Z6242,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u101 Z2738 101),(R Z7237 u88 88),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3443,Z7619,Z3443,Z3443⟩⟩,⟨⟨Z1113,Z5329,Z1113,Z1113⟩,⟨(R Z2217 u108 108),(R Z6504 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2876,(R Z7339 u88 88),Z2876,Z2876⟩,⟨Z3724,(R Z7708 u104 104),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3789,Z7729,(R u1 Z91 1)⟩,⟨(R Z1174 u7 7),Z5358,(R Z1174 u7 7),(R Z1174 u7 7)⟩,⟨Z2242,(R Z6606 u104 104),Z2242,Z2242⟩,⟨(R u121 Z2933 121),(R Z7374 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4946,Z7836,(R u91 Z546 91)⟩,⟨(R u91 Z1393 91),Z5488,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2442,(R Z6797 u68 68),Z2442,Z2442⟩,⟨(R u121 Z3150 121),(R (R Z7465 u80 80) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u71 Z761 71),Z5037,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1536,Z5851,Z1536,Z1536⟩,⟨Z2641,(R Z6877 u68 68),Z2641,Z2641⟩,⟨Z3291,(R Z7551 u108 108),Z3291,Z3291⟩⟩,⟨⟨(R u91 Z971 91),Z5180,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1826,(R Z6339 u80 80),Z1826,Z1826⟩,⟨Z2797,(R Z7270 u104 104),Z2797,Z2797⟩,⟨Z3521,(R Z7654 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z331 71) 72),Z3858,Z7783,(R u72 (R u71 Z331 71) 72)⟩,⟨(R Z1222 u8 8),Z5380,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2341,(R Z6644 u108 108),Z2341,Z2341⟩,⟨(R u57 Z2950 57),(R Z7402 u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4963,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u91 Z1427 91),Z5599,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R Z6816 u68 68),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3198,(R Z7483 u80 80),Z3198,Z3198⟩⟩,⟨⟨Z796,Z5057,Z796,Z796⟩,⟨(R u27 Z1559 27),(R (R Z5982 u68 68) u88 88),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2667,(R Z7196 u80 80),Z2667,Z2667⟩,⟨Z3312,(R (R Z7570 u88 88) u104 104),Z3312,Z3312⟩⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z5241,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u57 Z2080 57),Z6390,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2839,(R Z7293 u80 80),Z2839,Z2839⟩,⟨Z3569,(R (R Z7670 u88 88) u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z455,Z3883,(R (R Z7802 u104 104) u108 108),Z455⟩,⟨Z1321,Z5404,Z1321,Z1321⟩,⟨(R Z2379 u102 102),(R (R Z6756 u68 68) u104 104),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7420 u80 80),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4988,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1494,Z5710,Z1494,Z1494⟩,⟨(R Z2562 u34 34),(R Z6835 u68 68),(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3234,(R Z7506 u88 88),Z3234,Z3234⟩⟩,⟨⟨(R u65 Z875 65),Z5082,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1620,(R Z6176 u80 80),Z1620,Z1620⟩,⟨Z2688,(R Z7219 u104 104),Z2688,Z2688⟩,⟨Z3355,Z7603,Z3355,Z3355⟩⟩,⟨⟨(R Z1093 u69 69),Z5315,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨(R u98 Z2161 98),(R Z6470 u88 88),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2864,Z7316,Z2864,Z2864⟩,⟨Z3645,(R Z7687 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z491,Z4919,(R Z7818 u108 108),Z491⟩,⟨Z1358,Z5438,Z1358,Z1358⟩,⟨Z2418,(R (R Z6779 u68 68) u80 80),Z2418,Z2418⟩,⟨Z3100,(R Z7440 u80 80),Z3100,Z3100⟩⟩,⟨⟨Z703,Z5010,Z703,Z703⟩,⟨Z1512,Z5765,Z1512,Z1512⟩,⟨Z2585,(R (R Z6860 u68 68) u104 104),Z2585,Z2585⟩,⟨Z3269,Z7534,Z3269,Z3269⟩⟩,⟨⟨Z914,Z5139,Z914,Z914⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),Z6260,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102)⟩,⟨(R u101 Z2746 101),Z7242,(R u101 Z2746 101),(R u101 Z2746 101)⟩,⟨Z3449,Z7624,Z3449,Z3449⟩⟩,⟨⟨(R u70 Z1127 70),Z5337,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2224,Z6512,Z2224,Z2224⟩,⟨Z2886,(R Z7345 u104 104),Z2886,Z2886⟩,⟨Z3732,(R Z7712 u108 108),Z3732,Z3732⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32329 ok32329)
